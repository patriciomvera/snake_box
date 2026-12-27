import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s31144 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 918834388602028086) (lf 286727) (lf 286727)) (node (lf 1035927981128999046) (lf 1144052852273938478) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 990904631520952460) (lf 1135026961187029076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 1044917583902130198) (lf 2007269) (lf 2007269))) (node (node (lf 10403045515) (lf 138547525812308) (lf 10403045515) (lf 10403045515)) (node (lf 3557187619) (lf 7527109351664846848054) (lf 3557187619) (lf 3557187619)) (node (lf 119311374549144) (lf 9372081023002843512934) (lf 119311374549144) (lf 119311374549144)) (node (lf 115457101795695841518534718) (lf 107763951239216) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12147957909) (lf 1144014371514466358) (lf 12147957909) (lf 12147957909)) (node (lf 12416639129) (lf 9298077849736501100602) (lf 12416639129) (lf 12416639129)) (node (lf 9076870067985174806694) (lf 1022425978204897318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 17181671518) (lf 3391803) (lf 3391803))) (node (node (lf 10403094669) (lf 1135006070465789998) (lf 10403094669) (lf 10403094669)) (node (lf 125907840344261) (lf 8043744298613848326220) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523751535) (lf 7231790286609372577804) (lf 8523751535) (lf 8523751535)) (lf 3539313))) (node (node (node (lf 1335443) (lf 102263507550266) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 8855274923874838855732) (lf 12416524453) (lf 12416524453)) (node (lf 130855776895118) (lf 981902372954128470) (lf 130855776895118) (lf 130855776895118)) (node (lf 17114783975) (lf 828750298675085344) (lf 17114783975) (lf 17114783975))) (node (node (lf 1679501) (lf 125353386082400) (lf 1679501) (lf 1679501)) (node (lf 3825639445) (lf 8486421108292781178934) (lf 3825639445) (lf 3825639445)) (node (lf 139103053766861) (lf 1022424877485293588) (lf 139103053766861) (lf 139103053766861)) (node (lf 3449251) (lf 1153025970560024632) (lf 3449251) (lf 3449251))) (node (node (lf 6715326495144419672198) (lf 1035940075085283404) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1024059) (lf 1080966172667183162) (lf 1024059) (lf 1024059)) (node (lf 15638241449) (lf 1022421581366280248) (lf 15638241449) (lf 15638241449)) (lf 3490125)) (node (node (lf 105014166282391) (lf 1035930175722176558) (lf 105014166282391) (lf 105014166282391)) (node (lf 118211393151171) (lf 1135019264605683788) (lf 118211393151171) (lf 118211393151171)) (node (lf 1974385) (lf 6124994650483552600078) (lf 1974385) (lf 1974385)) (lf 3359103))) (node (node (node (lf 581639) (lf 1144016568389681157) (lf 581639) (lf 581639)) (node (lf 11879669901) (lf 8412643138097551884340) (lf 11879669901) (lf 11879669901)) (node (lf 48933972254741) (lf 9372026971011221946454) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443449529) (lf 990896382632509476) (lf 16443449529) (lf 16443449529))) (node (node (lf 2214731789) (lf 1135039056553410672) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796967) (lf 8412679167994082541622) (lf 31339772796967) (lf 31339772796967)) (node (lf 193520556818520) (lf 1022408385213284378) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260687) (lf 17181425726) (lf 3260687) (lf 3260687))) (node (node (lf 10268893333) (lf 138549069316180) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866551) (lf 1026922976333529146) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056429) (lf 140752723623998) (lf 2056429) (lf 2056429)) (lf 3473755)) (node (node (lf 88521290481808) (lf 1080977167783411758) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270279) (lf 8043744299713359953998) (lf 14564270279) (lf 14564270279)) (node (lf 1153054011597586608) (lf 7969714097152671875092) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 139648581034110))) (node (node (node (lf 1253521) (lf 1080977169192976462) (lf 1253521) (lf 1253521)) (node (lf 91276186993368266130636814) (lf 8855419039062914973748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804250415303) (lf 1080989262411497568) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 891803991993270310) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 819754098831573044) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 8855464076158700388406) (lf 135802102669463) (lf 135802102669463)) (node (lf 107598678076771388835266596) (lf 124809335013408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 17181491270) (lf 3178789) (lf 3178789))) (node (node (lf 12550660251) (lf 138549069316192) (lf 12550660251) (lf 12550660251)) (node (lf 466977) (lf 7896134317226884448332) (lf 466977) (lf 466977)) (node (lf 7584194637) (lf 2056412) (lf 7584194637) (lf 7584194637)) (lf 3424615)) (node (node (lf 12148088997) (lf 1035947767908483118) (lf 12148088997) (lf 12148088997)) (node (lf 13893198019) (lf 9298185947122674466894) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 140747421237268) (lf 2023603) (lf 2023603)) (lf 837768495663366196)))) (node (node (node (node (lf 286739) (lf 1035927978913873974) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 8043600170231632674868) (lf 3288670247) (lf 3288670247)) (node (lf 1062970472097415308) (lf 131948912312404) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443547829) (lf 1153025968546758682) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624369291) (lf 1026938371845161046) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 837769592691966006) (lf 12550840499) (lf 12550840499)) (node (lf 12765696389844702937114) (lf 1022418279878557708) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099734106302) (lf 14765391920) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256632912558071889926) (lf 981886983952089146) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 62129454227497) (lf 1044959919260631078) (lf 62129454227497) (lf 62129454227497)) (lf 3277117)) (node (node (lf 14832378005) (lf 927841584031383598) (lf 14832378005) (lf 14832378005)) (node (lf 1026932878448541828) (lf 8855401037858544992332) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927759) (lf 96766418878476) (lf 7449927759) (lf 7449927759)) (lf 3473779))) (node (node (node (lf 106501) (lf 981886982274367546) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 918833285667848244) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 9298140915524447191126) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1153025968949411872) (lf 16577781943) (lf 16577781943))) (node (node (lf 87420906365067) (lf 138547525812320) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 927841585239539766) (lf 101716973740181) (lf 101716973740181)) (node (lf 138553297944780) (lf 1022405086409916438) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 12348801080) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551422750854) (lf 963883580558852174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 963872581281824826) (lf 1564735) (lf 1564735)) (node (lf 909421) (lf 16845832248) (lf 909421) (lf 909421)) (lf 3457359)) (node (node (lf 105014031999119) (lf 927853678659469358) (lf 105014031999119) (lf 105014031999119)) (node (lf 7896134315035445444742) (lf 9371972922318135263308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657386792662138928) (lf 1153018271159943182) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3473791))) (node (node (node (lf 1630343) (lf 927853682484691020) (lf 1630343) (lf 1630343)) (node (lf 15906250893) (lf 98962489638964) (lf 15906250893) (lf 15906250893)) (node (lf 12544308434414017740820) (lf 1135026961187078234) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 15638143161) (lf 140748494979108) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805715087) (lf 1144052852273938439) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 981884780768084022) (lf 34638307581975) (lf 34638307581975)) (node (lf 827491) (lf 15234973722) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 140750239809598) (lf 3277077) (lf 3277077))) (node (node (lf 10805780629) (lf 1080981568917209174) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044470) (lf 1144016568389992506) (lf 139650796044470) (lf 139650796044470)) (node (lf 2056431) (lf 1044959921273897028) (lf 2056431) (lf 2056431)) (lf 3375457)) (node (node (lf 12013838499) (lf 119852807913518) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 8855401038958056620110) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 96766955749396) (lf 974931) (lf 974931)) (lf 113258757996590))) (node (node (node (lf 1646745) (lf 117656804573268) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 1035926877187604532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108004270019068054) (lf 1135033558256894048) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1711436586065756268) (lf 972868785286086694) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013723795) (lf 98966650388532) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9371981917422762115126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003056068993060733092) (lf 1022418281489170468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162407) (lf 14765719640) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 1144039660281905252) (lf 12550627467) (lf 12550627467)) (node (lf 97322144410151951708749891) (lf 8486430127586663841868) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175177957) (lf 15571116136) (lf 16175177957) (lf 16175177957)) (lf 3309929)) (node (node (lf 1368103) (lf 126450683084846) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 9298239990318203011150) (lf 14698504331) (lf 14698504331)) (node (lf 1859795) (lf 990888685111476246) (lf 1859795) (lf 1859795)) (lf 98965106884660)))) (node (node (node (node (lf 1335429) (lf 1144014369836744758) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 7527109350565335220276) (lf 3825606697) (lf 3825606697)) (node (lf 12322920488879339946054) (lf 1135032458745249876) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523800631) (lf 990883188224344096) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797105876965343236) (lf 1135024762902249558) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 9297996782744185028662) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439131) (lf 1022408384407977998) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249067261) (lf 972874282844225584) (lf 17249067261) (lf 17249067261))) (node (node (lf 10256777044238822162438) (lf 1080966175754420282) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124557991190806554) (lf 8855364999165921312826) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638257893) (lf 11811971120) (lf 15638257893) (lf 15638257893)) (lf 3547567)) (node (node (lf 120957017735316) (lf 1144014369366392878) (lf 120957017735316) (lf 120957017735316)) (node (lf 56630687948871) (lf 8412697194487219961932) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 882782499087351820) (lf 7449731119) (lf 7449731119)) (lf 3187075))) (node (node (node (lf 1155205) (lf 1035930177802911802) (lf 1155205) (lf 1155205)) (node (lf 3154468875) (lf 8412634130898297126964) (lf 3154468875) (lf 3154468875)) (node (lf 6107586579) (lf 1135024762163822678) (lf 6107586579) (lf 6107586579)) (node (lf 17249001657) (lf 10738188320) (lf 17249001657) (lf 17249001657))) (node (node (lf 7600770206283894702214) (lf 1144039658738401380) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702591025301) (lf 981884780365381686) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332690001999) (lf 1022421579084578838) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 140749837156408) (lf 3293449) (lf 3293449))) (node (node (lf 3825410071) (lf 1080977170870698062) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 9298122885732774887482) (lf 4228309039) (lf 4228309039)) (node (lf 909411) (lf 140752723574840) (lf 909411) (lf 909411)) (lf 3473749)) (node (node (lf 855771900802154638) (lf 112156629106734) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486466157489704943750) (lf 9298239989218691383372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303419347177) (lf 107761669537806) (lf 141303419347177) (lf 141303419347177)) (lf 113260301967438))) (node (node (node (lf 1106053) (lf 1080976069815566412) (lf 1106053) (lf 1106053)) (node (lf 129754184630412) (lf 1144013269855010868) (lf 129754184630412) (lf 129754184630412)) (node (lf 52232775720983) (lf 9298185953719744233562) (lf 52232775720983) (lf 52232775720983)) (node (lf 1108019664322756792) (lf 792724800190939174) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 11879587985) (lf 102265185058862) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 9298140897932261146678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892579) (lf 1022413883174158368) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 13154107460) (lf 3227927) (lf 3227927))) (node (node (lf 14563942553) (lf 1026940572411920474) (lf 14563942553) (lf 14563942553)) (node (lf 1144019321196298398) (lf 9371972912422530613306) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859755) (lf 124809335324742) (lf 1859755) (lf 1859755)) (lf 3514795)) (node (node (lf 1351717) (lf 139646433132590) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 8412697195586731589710) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 990893083023835156) (lf 2023669) (lf 2023669)) (lf 138546786975749))) (node (node (node (lf 1006739467) (lf 6443139079) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 9298185932829023305780) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 8855473108646722584676) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975724) (lf 101166881374256) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7748434236364146507923) (lf 1135006072748081204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7600977394952135344186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214782563847118798886) (lf 1022435873675477028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 1802334) (lf 3408175) (lf 3408175))) (node (node (lf 120407194820755) (lf 1135039058096914544) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 963882476215369804) (lf 13624729795) (lf 13624729795)) (node (lf 16980484325) (lf 2097403) (lf 16980484325) (lf 16980484325)) (lf 3506539)) (node (node (lf 88859811120682653817520134) (lf 1080989262411497518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 117654187327572) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007157) (lf 1153025968278323222) (lf 2007157) (lf 2007157)) (lf 1035926879402246196)))) (node (node (node (node (lf 1597575) (lf 918836583665713159) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 8043618184630142189620) (lf 11879653543) (lf 11879653543)) (node (lf 113813078204559) (lf 1144040757645852756) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089207) (lf 792721501656055840) (lf 2089207) (lf 2089207))) (node (node (lf 1155211) (lf 1035947770123173978) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 7896125297933001785398) (lf 1482805) (lf 1482805)) (node (lf 1126020867820241050) (lf 1022407285298987028) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304291885296) (lf 104465953177656) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 100615985488019) (lf 963882481047224396) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126004372998013082) (lf 981886979388637242) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638257865) (lf 1044959919931719728) (lf 15638257865) (lf 15638257865)) (lf 3375437)) (node (node (lf 88521357615255) (lf 963872580610506798) (lf 88521357615255) (lf 88521357615255)) (node (lf 118210990497987) (lf 9371927886321861476428) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114718439) (lf 17181016076) (lf 17114718439) (lf 17114718439)) (lf 3416479))) (node (node (node (lf 1105927) (lf 1135009369000722437) (lf 1105927) (lf 1105927)) (node (lf 1400971) (lf 9371864822732938641460) (lf 1400971) (lf 1400971)) (node (lf 14698569923) (lf 8855473100950141190230) (lf 14698569923) (lf 14698569923)) (node (lf 17248985305) (lf 140748226543648) (lf 17248985305) (lf 17248985305))) (node (node (lf 1187857) (lf 1144040758250029158) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1080963973643927606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451415) (lf 1022435872735952918) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 108864402407486) (lf 3260685) (lf 3260685))) (node (node (lf 5972893717) (lf 10603987028) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 8486484160886587736122) (lf 69823216705591) (lf 69823216705591)) (node (lf 614443) (lf 1022435875420307518) (lf 614443) (lf 614443)) (lf 3211609)) (node (node (lf 6509830161) (lf 963883575726948398) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 113256140800078) (lf 5973286981) (lf 5973286981)) (node (lf 9445818464107210014896) (lf 140752253468686) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 126454441500774))) (node (node (node (lf 1646727) (lf 981897977524863054) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 9371909858729212428340) (lf 26941189349391) (lf 26941189349391)) (node (lf 103367511432038939215151126) (lf 9371981937213971415130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 8560118003799113007142) (lf 1040507) (lf 1040507))) (node (node (lf 1812111379) (lf 125354929586222) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1080963973644025910) (lf 105015777091751) (lf 105015777091751)) (node (lf 57731139018789) (lf 10738229280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 1153049061109858372) (lf 3244315) (lf 3244315))) (node (node (lf 1270046982567772170) (lf 1144034162723766362) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228325425) (lf 9298239979323086733370) (lf 4228325425) (lf 4228325425)) (node (lf 9224444023323630321834) (lf 15235481688) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381)) (node (node (lf 11342749859) (lf 1135024762163740718) (lf 11342749859) (lf 11342749859)) (node (lf 13893214411) (lf 1026933971449806926) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 14765162516) (lf 2007219) (lf 2007219)) (lf 139646903238702))) (node (node (node (lf 9597722763) (lf 131950321729620) (lf 9597722763) (lf 9597722763)) (node (lf 131953274978448) (lf 9371981916323250487348) (lf 131953274978448) (lf 131953274978448)) (node (lf 12691760790363645214744) (lf 9372026978707803340900) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902529118) (lf 1153022671488221232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981044251920580612) (lf 100066162114614) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974313) (lf 918836585008037946) (lf 101717107974313) (lf 101717107974313)) (node (lf 131407143297191) (lf 1022413883576811558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408183) (lf 120960775340120) (lf 3408183) (lf 3408183))) (node (node (lf 8043618172539877081226) (lf 918833285130780718) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 1035940071327039564) (lf 1613893) (lf 1613893)) (node (lf 2072813) (lf 17181671523) (lf 2072813) (lf 2072813)) (lf 3441009)) (node (node (lf 127005875298467) (lf 1135033558256893998) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 1144031961552699476) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852564565) (lf 17181098006) (lf 7852564565) (lf 7852564565)) (lf 1144013270325116980))))) (node (node (node (node (node (lf 155659) (lf 927841587856785462) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 7527091336166825705524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062962225558880396) (lf 1144034160575987796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 140747555454998) (lf 2007221) (lf 2007221))) (node (node (lf 11476787339) (lf 139647037456468) (lf 11476787339) (lf 11476787339)) (node (lf 3557187603) (lf 837769591886659638) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 9372081028500401651824) (lf 1794139) (lf 1794139)) (node (lf 141304358953151) (lf 990899681972748336) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 810731505810817156) (lf 918836589168787514) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 9371864826031473524794) (lf 12416622761) (lf 12416622761)) (node (lf 1908841) (lf 15235072038) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 140753058463838) (lf 3473723) (lf 3473723))) (node (node (lf 14832328853) (lf 1144013269854748718) (lf 14832328853) (lf 14832328853)) (node (lf 918844288368394372) (lf 963882476886474828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584211023) (lf 666609716973174796) (lf 7584211023) (lf 7584211023)) (lf 3359091))) (node (node (node (lf 1597587) (lf 102263641767994) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 9297996781644673400884) (lf 15637749925) (lf 15637749925)) (node (lf 130855776862350) (lf 8412697199984778100822) (lf 130855776862350) (lf 130855776862350)) (node (lf 17114783959) (lf 1153022670414479392) (lf 17114783959) (lf 17114783959))) (node (node (lf 1171471) (lf 126452897726560) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8855355989767643299894) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853197) (lf 15234924564) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 990899682509619256) (lf 3514795) (lf 3514795))) (node (node (lf 7895918115861830975622) (lf 1080976071359070284) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389091381) (lf 1135009369000935482) (lf 8389091381) (lf 8389091381)) (node (lf 16175145161) (lf 1022424879901212728) (lf 16175145161) (lf 16175145161)) (lf 3359055)) (node (node (lf 105014166282383) (lf 1080966172666970158) (lf 105014166282383) (lf 105014166282383)) (node (lf 127007486173379) (lf 1144026463994642508) (lf 127007486173379) (lf 127007486173379)) (node (lf 1657386792662171752) (lf 87970459942926) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3383707))) (node (node (node (lf 1171591) (lf 1144016568860000314) (lf 1171591) (lf 1171591)) (node (lf 11476967565) (lf 9298086853637220974644) (lf 11476967565) (lf 11476967565)) (node (lf 12544308436063486623812) (lf 9372081014206750490710) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248887001) (lf 855774095462613028) (lf 17248887001) (lf 17248887001))) (node (node (lf 3288473613) (lf 1144046255673950320) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 8486466144289054965814) (lf 34638441930775) (lf 34638441930775)) (node (lf 1585320401457315872) (lf 1022413882771505178) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178773) (lf 972881979425620030) (lf 3178773) (lf 3178773))) (node (node (lf 10805780631) (lf 139648580960340) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866527) (lf 1035930175722487866) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941707) (lf 15235317828) (lf 1941707) (lf 1941707)) (lf 3490139)) (node (node (lf 2617548835) (lf 1135020364117164078) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 963883576398102606) (lf 15638012103) (lf 15638012103)) (node (lf 974965) (lf 990879888884105236) (lf 974965) (lf 974965)) (lf 98964972404782))) (node (node (node (lf 1384593) (lf 1080977169327194190) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 9298140896832749518900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 1135032458745249888) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 14765309990) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 837768497341087796) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 9298185933928534933558) (lf 105015642841239) (lf 105015642841239)) (node (lf 128108474179749) (lf 1044959918857977888) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 990910678565584966) (lf 3195173) (lf 3195173))) (node (node (lf 14698143899) (lf 139648580960352) (lf 14698143899) (lf 14698143899)) (node (lf 401441) (lf 8043708269816829296716) (lf 401441) (lf 401441)) (node (lf 8389501029) (lf 811102) (lf 8389501029) (lf 8389501029)) (lf 3457383)) (node (node (lf 15369314469) (lf 1080983764853276718) (lf 15369314469) (lf 15369314469)) (node (lf 14698537163) (lf 9371972923417646891086) (lf 14698537163) (lf 14698537163)) (node (lf 2056419) (lf 7969714098252183502870) (lf 2056419) (lf 2056419)) (lf 837768495797583924)))) (node (node (node (node (lf 548899) (lf 1080963975053443126) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 819754094670823476) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 138546787385428) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 10335535130) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 1035945571099918422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 8412553067204515938358) (lf 12148170915) (lf 12148170915)) (node (lf 12765696388194831515674) (lf 1022421578413490188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153061709118619838) (lf 11811930160) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10256777027746147745798) (lf 102265185370170) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228341787) (lf 927843784262795322) (lf 4228341787) (lf 4228341787)) (node (lf 13282160193960348811304) (lf 140752723427366) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309885)) (node (node (lf 14832377997) (lf 981884780365135918) (lf 14832377997) (lf 14832377997)) (node (lf 1026932878649892996) (lf 9298122895628379537484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927727) (lf 1153018271025725452) (lf 7449927727) (lf 7449927727)) (lf 3506547))) (node (node (node (lf 172037) (lf 981886982408585274) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 7896125296833490157620) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9371927891819419615318) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 990899680899006496) (lf 16577650871) (lf 16577650871))) (node (node (lf 113810124972175) (lf 139647037456480) (lf 113810124972175) (lf 113810124972175)) (node (lf 99517816152213) (lf 8412643139197063512118) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 1022407285433204758) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 17181376568) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 981897979068366926) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 8412679170193105797178) (lf 4228341815) (lf 4228341815)) (node (lf 893027) (lf 1022435875017654328) (lf 893027) (lf 893027)) (lf 3490127)) (node (node (lf 720663361889681550) (lf 112155823800366) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486430125394151096454) (lf 8855473095452583051340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792527921200) (lf 101164599672846) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3506559))) (node (node (node (lf 204817) (lf 963882479503720524) (lf 204817) (lf 204817)) (node (lf 15906152589) (lf 1026919677798547508) (lf 15906152589) (lf 15906152589)) (node (lf 12544308436063486509076) (lf 1144034160576036954) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153056760913527000) (lf 6789194543922755797030) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 11879456911) (lf 1144052852877934716) (lf 11879456911) (lf 11879456911)) (node (lf 65424633159703) (lf 8412697182392592056374) (lf 65424633159703) (lf 65424633159703)) (node (lf 843875) (lf 16845586458) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 108864805060676) (lf 3293461) (lf 3293461))) (node (node (lf 12416393365) (lf 1135024764445753430) (lf 12416393365) (lf 12416393365)) (node (lf 1144019321196298398) (lf 8486529196882861523002) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1958091) (lf 140752723673156) (lf 1958091) (lf 1958091)) (lf 3408225)) (node (node (lf 11476983971) (lf 6443139118) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296258756) (lf 9298122896727891165262) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811091) (lf 990888684977258516) (lf 811091) (lf 811091)) (lf 117656804573230))) (node (node (node (lf 1646761) (lf 119855827861588) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 1080962874132398132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076770979996205891734) (lf 1135039055815114848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719069) (lf 120957419896870) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 981883685417205812) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9298239977124063477814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003074083391570215076) (lf 1022424878559035428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 14496284760) (lf 3227943) (lf 3227943))) (node (node (lf 14698111115) (lf 1080990365010231398) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 8855365009061525962828) (lf 13356277955) (lf 13356277955)) (node (lf 16980517101) (lf 16846225512) (lf 16980517101) (lf 16980517101)) (lf 3359083)) (node (node (lf 30239724199971) (lf 131948912312366) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 9372026966613175435342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 1153018271696814102) (lf 1859763) (lf 1859763)) (lf 981883683739484212)))) (node (node (node (node (lf 1138823) (lf 1144014369970962486) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 7600896326860307644468) (lf 7046832169) (lf 7046832169)) (node (lf 12322920480632667160590) (lf 1144039658134208596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986798679) (lf 6789194540624220913696) (lf 7986798679) (lf 7986798679))) (node (node (lf 1207006482449645572) (lf 1144031962157006934) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12282388627) (lf 9371783759039157452854) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 15234875406) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304359002353) (lf 120958090985520) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100615985504407) (lf 1135009371282964538) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911276699) (lf 9298086856935755857978) (lf 105015911276699) (lf 105015911276699)) (node (lf 16175145191) (lf 15235153968) (lf 16175145191) (lf 16175145191)) (lf 3457347)) (node (node (lf 120957017735308) (lf 918836583665713198) (lf 120957017735308) (lf 120957017735308)) (node (lf 98530627489893313900199942) (lf 8486484170782192386124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194343) (lf 1153029266142167052) (lf 16175194343) (lf 16175194343)) (lf 3219847))) (node (node (node (lf 1220741) (lf 1035930177937129530) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 8486421107193269551156) (lf 3959775243) (lf 3959775243)) (node (lf 14698602707) (lf 1144031961552781398) (lf 14698602707) (lf 14698602707)) (node (lf 16577798361) (lf 17181179936) (lf 16577798361) (lf 16577798361))) (node (node (lf 927820697673220230) (lf 1080990363466727526) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 828761849185206420) (lf 100062001266742) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825498701911) (lf 1022425977131155478) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 107764890763326) (lf 3178765) (lf 3178765))) (node (node (lf 5972893719) (lf 1135020366399242318) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 909387) (lf 1022424880303865918) (lf 909387) (lf 909387)) (lf 3490133)) (node (node (lf 855771350710796430) (lf 1080976068271767598) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4899528773) (lf 9372026965513663807564) (lf 4899528773) (lf 4899528773)) (node (lf 141303419347121) (lf 14765113358) (lf 141303419347121) (lf 141303419347121)) (lf 117658348478550))) (node (node (node (lf 1187975) (lf 1144026464598868044) (lf 1187975) (lf 1187975)) (node (lf 129753781928076) (lf 8043744285419708792884) (lf 129753781928076) (lf 129753781928076)) (node (lf 48934106488855) (lf 9371972930014716657754) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153056760108089528) (lf 8560081975002093977638) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 792721505079378060) (lf 112160789856302) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015777091763) (lf 9371927874227233570870) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859779) (lf 1022418281220735008) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 127556503011396) (lf 3277079) (lf 3277079))) (node (node (lf 14564139161) (lf 1035947771666677850) (lf 14564139161) (lf 14564139161)) (node (lf 516153) (lf 8855473085556978401338) (lf 516153) (lf 516153)) (node (lf 2056395) (lf 124807858077766) (lf 2056395) (lf 2056395)) (lf 3375461)) (node (node (lf 55528894275619) (lf 981902372551442478) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107553867) (lf 8855419053356566134862) (lf 6107553867) (lf 6107553867)) (node (lf 2056437) (lf 104463537258516) (lf 2056437) (lf 2056437)) (lf 138547391594542))) (node (node (node (lf 1812045835) (lf 9060483156) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 9371972909123995729972) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348821) (lf 9298194966416557129828) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606910172) (lf 990893084902883376) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1220629) (lf 1144013272002838580) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 918836584202731578) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563297027211302) (lf 124809335046180) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 2097372) (lf 3440943) (lf 3440943))) (node (node (lf 102815008776331) (lf 1144046257351671920) (lf 102815008776331) (lf 102815008776331)) (node (lf 14161600707) (lf 981896874993287244) (lf 14161600707) (lf 14161600707)) (node (lf 15906676941) (lf 124809335472216) (lf 15906676941) (lf 15906676941)) (lf 3285391)) (node (node (lf 100616656707747) (lf 1135032458745249838) (lf 100616656707747) (lf 100616656707747)) (node (lf 1495254455082893324) (lf 1026938369496236116) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8389566565) (lf 990900779739562006) (lf 8389566565) (lf 8389566565)) (lf 1080962875541815348)))) (node (node (node (node (lf 1204363) (lf 918836587625283642) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 837768493180338228) (lf 12416524455) (lf 12416524455)) (node (lf 130855776895174) (lf 1135039055815114836) (lf 130855776895174) (lf 130855776895174)) (node (lf 2023655) (lf 1153018272367902752) (lf 2023655) (lf 2023655))) (node (node (lf 13758472331) (lf 1080983766396960858) (lf 13758472331) (lf 13758472331)) (node (lf 3825639475) (lf 8043699250522946633782) (lf 3825639475) (lf 3825639475)) (node (lf 1126020867820175514) (lf 1022413882368851988) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3187075) (lf 7969849224932702535736) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532435) (lf 981896879556739148) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126002723126591642) (lf 102261024522298) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638257833) (lf 140749300326448) (lf 15638257833) (lf 15638257833)) (lf 3391821)) (node (node (lf 88521357615247) (lf 981886979388424238) (lf 88521357615247) (lf 88521357615247)) (node (lf 118211393167559) (lf 1026932871938179148) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 972854491634925580) (lf 16040911055) (lf 16040911055)) (lf 3441021))) (node (node (node (lf 122887) (lf 1135009369605242938) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 927840484922605620) (lf 12550758563) (lf 12550758563)) (node (lf 14698569875) (lf 9298194958719975735382) (lf 14698569875) (lf 14698569875)) (node (lf 17248985273) (lf 101166076067876) (lf 17248985273) (lf 17248985273))) (node (node (lf 1140973581) (lf 1135039055815114757) (lf 1140973581) (lf 1140973581)) (node (lf 1098977826827436180) (lf 1135007169977679926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364451407) (lf 124809334931478) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 118760007204926) (lf 3162383) (lf 3162383))) (node (node (lf 3825475609) (lf 125354929586260) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705583) (lf 8855419042361449857082) (lf 69823216705583) (lf 69823216705583)) (node (lf 109412288176133264657432618) (lf 138003474792510) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067)) (node (node (lf 1297089471455625232) (lf 981897974504865838) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028805) (lf 1080977167783460942) (lf 7047028805) (lf 7047028805)) (node (lf 1085498367919587504) (lf 140747018584078) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 131951999623280))) (node (node (node (lf 1187973) (lf 113258758144078) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 981883681256456244) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038389123694614) (lf 9298239996915272777818) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 104464745218086) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 126454441230382) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 1135007169977778230) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076773038304280644) (lf 15235022880) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 14765572166) (lf 3277083) (lf 3277083))) (node (node (lf 1270064574753816586) (lf 125354929586272) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228325409) (lf 9372026955618059157562) (lf 4228325409) (lf 4228325409)) (node (lf 1941613) (lf 16846094424) (lf 1941613) (lf 1941613)) (lf 3506533)) (node (node (lf 12148056227) (lf 1144031961552699438) (lf 12148056227) (lf 12148056227)) (node (lf 13758980291) (lf 1080977167783559246) (lf 13758980291) (lf 13758980291)) (node (lf 2056439) (lf 9932881940) (lf 2056439) (lf 2056439)) (lf 139647037456430))) (node (node (node (lf 10403029131) (lf 131948912214023) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 9298239976024551850036) (lf 1466419) (lf 1466419)) (node (lf 12691792317210304249880) (lf 9372081021903331885156) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529086) (lf 990896383437815856) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981059645284720644) (lf 1026920781202620470) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107974297) (lf 8412634134196832010298) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076870068535266394310) (lf 1022418281623388198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 1044953867785846872) (lf 3424567) (lf 3424567))) (node (node (lf 10805797013) (lf 981883680853491758) (lf 10805797013) (lf 10805797013)) (node (lf 55531042086981) (lf 1080976068271833164) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941709) (lf 17181728988) (lf 1941709) (lf 1941709)) (lf 3457393)) (node (node (lf 819747502366670982) (lf 1144040757645852718) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306960629957) (lf 119853210615892) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852564533) (lf 990910675344359446) (lf 7852564533) (lf 7852564533)) (lf 1144013270459334708))))) (node (node (node (node (node (lf 286731) (lf 100064618512438) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 7600878312461798129716) (lf 1384489) (lf 1384489)) (node (lf 1062970472097464460) (lf 125351037239380) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549861) (lf 1153018271965249562) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 981902375571374166) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 7896044233139708969014) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844703002698) (lf 1022398488668962828) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358887615) (lf 108863462883376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1237015) (lf 927843788423544890) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 927843783457488954) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243941) (lf 16845684774) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)) (node (node (lf 14832328845) (lf 837769590141796398) (lf 14832328845) (lf 14832328845)) (node (lf 8412634141899923931268) (lf 8412679180088710447180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584210991) (lf 675616916227932172) (lf 7584210991) (lf 7584210991)) (lf 3391859))) (node (node (node (lf 1597603) (lf 963872583764852794) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 9371783757939645825076) (lf 12416589993) (lf 12416589993)) (node (lf 1071970524325265550) (lf 8486484176279750525014) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783927) (lf 104464342564896) (lf 17114783927) (lf 17114783927))) (node (node (lf 9961448974183116652550) (lf 131950321729632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557072917) (lf 9298077847537477845046) (lf 3557072917) (lf 3557072917)) (node (lf 16980353243) (lf 1022435872601735188) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 891813887597920312) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 1135019266887614540) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1024053) (lf 1144016568389894202) (lf 1024053) (lf 1024053)) (node (lf 16175145129) (lf 12348842040) (lf 16175145129) (lf 16175145129)) (lf 3408207)) (node (node (lf 105014032031895) (lf 1135009369000722478) (lf 105014032031895) (lf 105014032031895)) (node (lf 127008023044291) (lf 8855464088253328293964) (lf 127008023044291) (lf 127008023044291)) (node (lf 13577312605488510992432) (lf 7305658328797149446158) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408255))) (node (node (node (lf 1237127) (lf 1144016568389681159) (lf 1237127) (lf 1237127)) (node (lf 11879620749) (lf 9371873829932193398836) (lf 11879620749) (lf 11879620749)) (node (lf 12544182333624451366932) (lf 1026940568519573594) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17248886969) (lf 17181212708) (lf 17248886969) (lf 17248886969))) (node (node (lf 3288604689) (lf 1144046255808168048) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 9298122883533751631926) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520556818464) (lf 1022421579353014298) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195157) (lf 120959030509630) (lf 3195157) (lf 3195157))) (node (node (lf 12416393367) (lf 981902377114878038) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833759) (lf 1080966172667281466) (lf 140200551833759) (lf 140200551833759)) (node (lf 1941675) (lf 16845930564) (lf 1941675) (lf 1941675)) (lf 3539291)) (node (node (lf 11208532131) (lf 1144027563506122798) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 8412679181188222074958) (lf 14564270277) (lf 14564270277)) (node (lf 958547) (lf 90169885884436) (lf 958547) (lf 958547)) (lf 102263507337262))) (node (node (node (lf 1646737) (lf 1135020364855738446) (lf 1646737) (lf 1646737)) (node (lf 91277957880799342247591950) (lf 9371927873127721943092) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1108004270019068102) (lf 1144039658134208608) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056379) (lf 11140841510) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 918833290633904180) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9371972910223507357750) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003074085041039229124) (lf 140752723378208) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260709) (lf 120959567380550) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 1080989265498603620) (lf 12550627475) (lf 12550627475)) (node (lf 3825606689) (lf 927853679867445324) (lf 3825606689) (lf 3825606689)) (node (lf 7315693645) (lf 1859678) (lf 7315693645) (lf 7315693645)) (lf 3539303)) (node (node (lf 15369412773) (lf 1135026961187029038) (lf 15369412773) (lf 15369412773)) (node (lf 13893197963) (lf 8855473096552094679118) (lf 13893197963) (lf 13893197963)) (node (lf 2056403) (lf 747680007824130070) (lf 2056403) (lf 2056403)) (lf 918833288956182580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135007170581987382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 9297978767246163886132) (lf 7046766631) (lf 7046766631)) (node (lf 43435743043599) (lf 139646433230932) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800679) (lf 17181130778) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155085) (lf 1080981567239487574) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 8486340043499488362550) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825607806998102042) (lf 15234859020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061709118554302) (lf 127555160834096) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 84023517546404981246148614) (lf 1026922980225876026) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840795) (lf 8412643141396086767674) (lf 3959840795) (lf 3959840795)) (node (lf 13282160193960214593576) (lf 1022418282294476848) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473729)) (node (node (lf 14832279693) (lf 1080963973643681838) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 101164465455116) (lf 8523735119) (lf 8523735119)) (lf 3252619))) (node (node (node (lf 303109) (lf 102263507648570) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 8043699249423435006004) (lf 3154468899) (lf 3154468899)) (node (lf 6107619411) (lf 1026938369496318038) (lf 6107619411) (lf 6107619411)) (node (lf 17249001705) (lf 1153029267484344352) (lf 17249001705) (lf 17249001705))) (node (node (lf 113810124955787) (lf 1135032459349426276) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973625493) (lf 9298086854736732602422) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034767) (lf 1022408384944848918) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 120958627856440) (lf 3227913) (lf 3227913))) (node (node (lf 1677910037) (lf 113260301647950) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 8486466146488078221370) (lf 4228341807) (lf 4228341807)) (node (lf 893003) (lf 124809335210040) (lf 893003) (lf 893003)) (lf 3375445)) (node (node (lf 855771900802187414) (lf 963882476215304238) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8486466154191170060422) (lf 9298194953222417596492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419363561) (lf 104463134605326) (lf 141303419363561) (lf 141303419363561)) (lf 3539327))) (node (node (node (lf 335889) (lf 981896878013235276) (lf 335889) (lf 335889)) (node (lf 96768433094796) (lf 1080962874132299828) (lf 96768433094796) (lf 96768433094796)) (node (lf 1761367) (lf 8486529214475047567450) (lf 1761367) (lf 1761367)) (node (lf 1153056760913526968) (lf 7010555472807673069606) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805715085) (lf 98966650126382) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 8486484158687564480566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 811075) (lf 1022435873004388378) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 118760409858116) (lf 3162391) (lf 3162391))) (node (node (lf 14563877013) (lf 1144031963700510806) (lf 14563877013) (lf 14563877013)) (node (lf 139650796044446) (lf 8855464078357723643962) (lf 139650796044446) (lf 139650796044446)) (node (lf 1958059) (lf 15235334214) (lf 1958059) (lf 1958059)) (lf 3473761)) (node (node (lf 12013854883) (lf 131948912214062) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9371909873022863589454) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 101165002326036) (lf 679987) (lf 679987)) (lf 9060483118))) (node (node (node (lf 7379454317793767374980) (lf 6443139077) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1135006070466150452) (lf 1450033) (lf 1450033)) (node (lf 1108004270018969750) (lf 1144046255204073568) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224653533) (lf 140752253665318) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013756563) (lf 98966650486836) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9372026953419035902006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731273252903) (lf 15235055652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 127557845188696) (lf 3260711) (lf 3260711))) (node (node (lf 14698373275) (lf 1135033560538775654) (lf 14698373275) (lf 14698373275)) (node (lf 13624713411) (lf 9298086866831360507980) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 2097251) (lf 16175177933) (lf 16175177933)) (lf 3391851)) (node (node (lf 56628540203047) (lf 138546787385390) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 828744801116946454) (lf 1728691) (lf 1728691)) (lf 1026919680013271092)))) (node (node (node (node (lf 1204359) (lf 918836583665713157) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 837768492375031860) (lf 7046897705) (lf 7046897705)) (node (lf 12322920488879339945998) (lf 1080990361923141716) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 96767761055776) (lf 7986798647) (lf 7986798647))) (node (node (lf 1207006482650996740) (lf 119855827910746) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12550824099) (lf 7600977392753112088630) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 16845488142) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067249) (lf 140752253747248) (lf 17249067249) (lf 17249067249))) (node (node (lf 118208171548823) (lf 1144016570537721914) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004372998078634) (lf 9371873833230728282170) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 132506789404873) (lf 16845766704) (lf 132506789404873) (lf 132506789404873)) (lf 3162439)) (node (node (lf 120956615032972) (lf 927843783054671918) (lf 120956615032972) (lf 120956615032972)) (node (lf 98531217785703672605851654) (lf 8855419052257054507084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114734831) (lf 14765096972) (lf 17114734831) (lf 17114734831)) (lf 3375485))) (node (node (node (lf 1351813) (lf 1080966174076698682) (lf 1351813) (lf 1351813)) (node (lf 1400995) (lf 8855355988668131672116) (lf 1400995) (lf 1400995)) (node (lf 14430134467) (lf 9298185951520720978006) (lf 14430134467) (lf 14430134467)) (node (lf 16577667257) (lf 120957017243680) (lf 16577667257) (lf 16577667257))) (node (node (lf 927828394321764486) (lf 1135033558861054054) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476296319140) (lf 1026920777310175286) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701903) (lf 15234940950) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 990899682912272446) (lf 3195149) (lf 3195149))) (node (node (lf 2214797333) (lf 1144027565653999694) (lf 2214797333) (lf 2214797333)) (node (lf 8523341871) (lf 981886979791339578) (lf 8523341871) (lf 8523341871)) (node (lf 909355) (lf 15235268670) (lf 909355) (lf 909355)) (lf 3424599)) (node (node (lf 1318945) (lf 1135019264605519918) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 9372081008709192351820) (lf 5973286983) (lf 5973286983)) (node (lf 141303419314353) (lf 9530228750) (lf 141303419314353) (lf 141303419314353)) (lf 119857371734106))) (node (node (node (lf 1253511) (lf 113258758045774) (lf 1253511) (lf 1253511)) (node (lf 129754184581260) (lf 963869282746941492) (lf 129754184581260) (lf 129754184581260)) (node (lf 52232641372183) (lf 8855473103149164445786) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153055660596461752) (lf 7010591501604692099110) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1204243) (lf 119857371365422) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1026920777310273590) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859747) (lf 1022421579755667488) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 972885277960503364) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 1080983767940464730) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 9298194943326812946490) (lf 516145) (lf 516145)) (node (lf 2056363) (lf 1044959921408114758) (lf 2056363) (lf 2056363)) (lf 3391845)) (node (node (lf 10773132748219717271556) (lf 117654187327534) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107521091) (lf 9298140911126400680014) (lf 6107521091) (lf 6107521091)) (node (lf 2007267) (lf 855765299369590804) (lf 2007267) (lf 2007267)) (lf 138546786975751))) (node (node (node (lf 1812062219) (lf 126452897726548) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 8855473082258443518004) (lf 16174686377) (lf 16174686377)) (node (lf 53332287332425) (lf 9371981942711529554020) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054703836) (lf 828759094768107568) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 46732801122323) (lf 837769596852715574) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 7896125300132025040954) (lf 1515577) (lf 1515577)) (node (lf 131407277777095) (lf 1044959919126413348) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 15570108510) (lf 3457327) (lf 3457327))) (node (node (lf 120407194820747) (lf 1144052854421438588) (lf 120407194820747) (lf 120407194820747)) (node (lf 14161633475) (lf 112156629172300) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 124809066037336) (lf 1941733) (lf 1941733)) (lf 3375473)) (node (node (lf 127004935774371) (lf 1144039658134208558) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 1080981565829988436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389566549) (lf 14765178902) (lf 8389566549) (lf 8389566549)) (lf 1135006071070359604)))) (node (node (node (node (lf 1335435) (lf 927843786745823290) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 8412553066105004310580) (lf 15637749927) (lf 15637749927)) (node (lf 113813011087502) (lf 1144046255204073556) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023639) (lf 101165807632416) (lf 2023639) (lf 2023639))) (node (node (lf 1187981) (lf 1135026961925505114) (lf 1187981) (lf 1187981)) (node (lf 3557187605) (lf 918834385984782390) (lf 3557187605) (lf 3557187605)) (node (lf 9224362949183415074970) (lf 1022418280415428628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 990896383974686776) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 112160790020172) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227823600260169882) (lf 1026922976333430842) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145189) (lf 140752723509296) (lf 16175145189) (lf 16175145189)) (lf 3440973)) (node (node (lf 105014166282395) (lf 102261024309294) (lf 105014166282395) (lf 105014166282395)) (node (lf 127007486189767) (lf 1035940071327137868) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114718415) (lf 140746884366348) (lf 17114718415) (lf 17114718415)) (lf 3473789))) (node (node (node (lf 188423) (lf 1135009369000722439) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 8043708256622689763380) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 9371981935014948159574) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443580633) (lf 990893084097576996) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214731791) (lf 1135039056419192944) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296204436) (lf 1144014369366638646) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364418639) (lf 124804636852246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 14765506622) (lf 3211535) (lf 3211535))) (node (node (lf 5972959257) (lf 126454441230420) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 9298140900131284402234) (lf 69823216672815) (lf 69823216672815)) (node (lf 1958125) (lf 124807321206846) (lf 1958125) (lf 1958125)) (lf 3391835)) (node (node (lf 10805829785) (lf 113256140750894) (lf 10805829785) (lf 10805829785)) (node (lf 7047159881) (lf 1135020364117213262) (lf 7047159881) (lf 7047159881)) (node (lf 1153054011731837104) (lf 5903633724897170210836) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 131951999639664))) (node (node (node (lf 1384581) (lf 1026933973798649934) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 8412697181293080428596) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748167) (lf 9372026973210245202010) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007675) (lf 855775194974240806) (lf 1007675) (lf 1007675))) (node (node (lf 3422773267) (lf 138549069316142) (lf 3422773267) (lf 3422773267)) (node (lf 135802505339063) (lf 1144014369366736950) (lf 135802505339063) (lf 135802505339063)) (node (lf 107598678076773038304280612) (lf 16845635616) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 13288325190) (lf 3244321) (lf 3244321))) (node (node (lf 10671579283) (lf 126454441230432) (lf 10671579283) (lf 10671579283)) (node (lf 4228259873) (lf 9372080998813587701818) (lf 4228259873) (lf 4228259873)) (node (lf 7584194661) (lf 1802339) (lf 7584194661) (lf 7584194661)) (lf 3359079)) (node (node (lf 15369281699) (lf 119853210615854) (lf 15369281699) (lf 15369281699)) (node (lf 14698520779) (lf 1135020364117311566) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 17181081620) (lf 2023651) (lf 2023651)) (lf 819754097153851444))) (node (node (node (lf 11476770955) (lf 131950455947348) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 9372026952319524274228) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 9298240003512342544486) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 855780692532379696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99516071190675) (lf 1080963976731164726) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 8486421110491804434490) (lf 12416639157) (lf 12416639157)) (node (lf 9076870068535266394278) (lf 1022421580158320678) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 140751984640088) (lf 3473719) (lf 3473719))) (node (node (lf 10805797005) (lf 98962489376814) (lf 10805797005) (lf 10805797005)) (node (lf 112713432342723) (lf 1135019264605585484) (lf 112713432342723) (lf 112713432342723)) (node (lf 1957999) (lf 140753059471464) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 1035920284480454790) (lf 1135039055815114798) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 1035947767908483156) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 120956346155030) (lf 7852433461) (lf 7852433461)) (lf 837769595174993974))))) (node (node (node (node (node (lf 548875) (lf 981884783385329718) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 819754093865517108) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 126450683084884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549813) (lf 855768597904474138) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476885643) (lf 117656804655190) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 8043618185729653817398) (lf 12282405043) (lf 12282405043)) (node (lf 12765696389844703002650) (lf 1022407284762116108) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153061709118619886) (lf 118759067680816) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 47832447000599) (lf 963872585442574394) (lf 47832447000599) (lf 47832447000599)) (node (lf 833265998702641304) (lf 7896134307331279798330) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 62129454227529) (lf 124809335062566) (lf 62129454227529) (lf 62129454227529)) (lf 3244349)) (node (node (lf 10805747853) (lf 918834384642424878) (lf 10805747853) (lf 10805747853)) (node (lf 1026930679425286276) (lf 8486466156383682871372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735143) (lf 87970325725196) (lf 8523735143) (lf 8523735143)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 963872583899070522) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 7600977391653600460852) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 8855419057754612645974) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 990896382364074016) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961593089371192508422) (lf 131950455947360) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740197) (lf 9371864823832450269238) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353229) (lf 1044959918052671508) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 14765457464) (lf 3383707) (lf 3383707))) (node (node (lf 7896026205551489900678) (lf 1144026466142371916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 173731159162932) (lf 8043744288718243676218) (lf 173731159162932) (lf 173731159162932)) (node (lf 8855486620552901755048) (lf 15235219512) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975)) (node (node (lf 105014032031887) (lf 1144016568389681198) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023109831) (lf 9298185946023162839116) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657386792662171696) (lf 96766553096206) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3441023))) (node (node (node (lf 1368199) (lf 1144016568994218042) (lf 1368199) (lf 1368199)) (node (lf 15906250917) (lf 981883680853753908) (lf 15906250917) (lf 15906250917)) (node (lf 12544308436063486623764) (lf 1080983764853325914) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248755897) (lf 972867685774458916) (lf 17248755897) (lf 17248755897))) (node (node (lf 9731956877) (lf 1144052852743716988) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 9371909859828724056118) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556769312) (lf 1022424877887946778) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227925) (lf 140752253861950) (lf 3227925) (lf 3227925))) (node (node (lf 14563877015) (lf 117658348159062) (lf 14563877015) (lf 14563877015)) (node (lf 105015844192414) (lf 1135009369001033786) (lf 105015844192414) (lf 105015844192414)) (node (lf 1958115) (lf 972885279906660420) (lf 1958115) (lf 1958115)) (lf 3318163)) (node (node (lf 11476967587) (lf 117653516222510) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 8486466157483194499150) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 990882087907393556) (lf 974947) (lf 974947)) (lf 102263641554990))) (node (node (node (lf 1384601) (lf 1144027564110495822) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 1026919677798645812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972895731106496662) (lf 1080990361923141728) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 17181229094) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 927840489888661556) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 9298194941127789690934) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003074085041039229092) (lf 1022408385884373028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 140750776680518) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 1135032461027147876) (lf 14698111123) (lf 14698111123)) (node (lf 1441185969377509408) (lf 8412643151291691417676) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8389501005) (lf 2056286) (lf 8389501005) (lf 8389501005)) (lf 3178857)) (node (node (lf 8412526037914533249156) (lf 1144034160575987758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504387) (lf 9298194954321929224270) (lf 14698504387) (lf 14698504387)) (node (lf 2056371) (lf 96767089967126) (lf 2056371) (lf 2056371)) (lf 918833289090400308)))) (node (node (node (node (lf 1138821) (lf 1135007170716205110) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 9371765743541136310324) (lf 3825541157) (lf 3825541157)) (node (lf 52232104501263) (lf 1080989262411497556) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800663) (lf 140752253567002) (lf 8523800663) (lf 8523800663))) (node (node (lf 1206973497100812292) (lf 1080981567373705302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550856883) (lf 8855274924974350483510) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 16845471756) (lf 121510733439179) (lf 121510733439179)) (node (lf 1148555360443678910) (lf 17181311024) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10256777044238889312262) (lf 1035930179480633402) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3959775259) (lf 8486430117691059191866) (lf 3959775259) (lf 3959775259)) (node (lf 132506789404901) (lf 1022424879364341808) (lf 132506789404901) (lf 132506789404901)) (lf 3522881)) (node (node (lf 87971266199692) (lf 1135007169977434158) (lf 87971266199692) (lf 87971266199692)) (node (lf 56630687899719) (lf 981896875395989580) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735087) (lf 104463000387596) (lf 8523735087) (lf 8523735087)) (lf 3449251))) (node (node (node (lf 565253) (lf 102263641866298) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 918833286473154612) (lf 3959808043) (lf 3959808043)) (node (lf 6107586627) (lf 1080981565830070358) (lf 6107586627) (lf 6107586627)) (node (lf 17249001689) (lf 14765260832) (lf 17249001689) (lf 17249001689))) (node (node (lf 711647915559436422) (lf 1144039658604183652) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 9371873831031705026614) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701915) (lf 1022418280549646358) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 140752253812792) (lf 3260681) (lf 3260681))) (node (node (lf 2214797335) (lf 1035941174596911182) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 8855401027962940342330) (lf 8523341883) (lf 8523341883)) (node (lf 892971) (lf 1044959920468590648) (lf 892971) (lf 892971)) (lf 3424597)) (node (node (lf 855771900802187406) (lf 981896874993221678) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8486466157489772093574) (lf 9371981929517390020684) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 141303419363505) (lf 855762000834707470) (lf 141303419363505) (lf 141303419363505)) (lf 98966650789940))) (node (node (node (lf 79791760605869320014184452) (lf 112159246516300) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 129754184630436) (lf 1135006070466052148) (lf 129754184630436) (lf 129754184630436)) (node (lf 52232775721031) (lf 8855464095949909688410) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153056760913395896) (lf 990888686185218086) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 11879456909) (lf 100066161770542) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 8855419040162426601526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876195) (lf 1022408385615937568) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 14765555780) (lf 3211543) (lf 3211543))) (node (node (lf 12416458905) (lf 119857371414618) (lf 12416458905) (lf 12416458905)) (node (lf 139650796011678) (lf 9298185936127558189114) (lf 139650796011678) (lf 139650796011678)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 138546787287086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 981897974907617358) (lf 5302231115) (lf 5302231115)) (node (lf 111830139851395718072385586) (lf 7969822183543728963604) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 131950321729582))) (node (node (node (lf 1138699) (lf 8926265428) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 1144013269855109172) (lf 7583703087) (lf 7583703087)) (node (lf 1108003719927611542) (lf 1144052852273938528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131228) (lf 140748629196838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161240211) (lf 1080962877219536948) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 9372080996614564446262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563847118798918) (lf 16845668388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359023) (lf 17181638744) (lf 3359023) (lf 3359023))) (node (node (lf 102815008776339) (lf 1144040759793533030) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 9371873843126332932172) (lf 14161584323) (lf 14161584323)) (node (lf 1974509) (lf 2097379) (lf 1974509) (lf 1974509)) (lf 3457387)) (node (node (lf 88858040197222780681601030) (lf 139646433230894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495254455082893380) (lf 981902372551442516) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 9224480056518695862450) (lf 104463671476246) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026919680147488820)))) (node (node (node (node (lf 1335431) (lf 918836587491065914) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 7896044232040197341236) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 1135033558256894036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 990888685782564896) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940491) (lf 1026940570868416602) (lf 9731940491) (lf 9731940491)) (node (lf 12550824083) (lf 918834385179476022) (lf 12550824083) (lf 12550824083)) (node (lf 1126020867820241098) (lf 1022405086275698708) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249050865) (lf 140749300285488) (lf 17249050865) (lf 17249050865))) (node (node (lf 118209782161559) (lf 112160789921868) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126004372998078618) (lf 963872580610719802) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789404841) (lf 1022435874480783408) (lf 132506789404841) (lf 132506789404841)) (lf 3260743)) (node (node (lf 120957017686156) (lf 102260219002926) (lf 120957017686156) (lf 120957017686156)) (node (lf 113812943986883) (lf 9298140910026889052236) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175194319) (lf 9396011020) (lf 16175194319) (lf 16175194319)) (lf 3391869))) (node (node (node (lf 1613957) (lf 1080966174210916410) (lf 1613957) (lf 1613957)) (node (lf 1532075) (lf 9298077846437966217268) (lf 1532075) (lf 1532075)) (node (lf 14430134419) (lf 9371972927815693402198) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 140752253616160) (lf 17248985321) (lf 17248985321))) (node (node (lf 927828394254614662) (lf 1144040758115811430) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098979476296319124) (lf 1035927976699134006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232909938767) (lf 16845553686) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 882809986878046270) (lf 3244301) (lf 3244301))) (node (node (lf 3825410069) (lf 119857371365460) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 8412697184591615311930) (lf 34638576148527) (lf 34638576148527)) (node (lf 811083) (lf 16845881406) (lf 811083) (lf 811083)) (lf 3473751)) (node (node (lf 6509830169) (lf 1144026463994478638) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 981897974504915022) (lf 7047028807) (lf 7047028807)) (node (lf 1153054011731837160) (lf 17181032462) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 10604306528))) (node (node (node (lf 1384583) (lf 963883579015348302) (lf 1384583) (lf 1384583)) (node (lf 34637904994347) (lf 9298122882434240004148) (lf 34637904994347) (lf 34637904994347)) (node (lf 103367511432038939215151174) (lf 9298194960918998990938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 828753597209968678) (lf 1024123) (lf 1024123))) (node (node (lf 1543675923) (lf 10603986990) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1035927976699232310) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 1022424878290599968) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 120959433162820) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707979) (lf 1135026963469008986) (lf 50031738707979) (lf 50031738707979)) (node (lf 516129) (lf 9371981919621785370682) (lf 516129) (lf 516129)) (node (lf 1663147) (lf 14496325720) (lf 1663147) (lf 1663147)) (lf 3424613)) (node (node (lf 10773348921001831055364) (lf 1080981565829988398) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107521035) (lf 9371927887421373104206) (lf 6107521035) (lf 6107521035)) (node (lf 2007251) (lf 1153025968144105492) (lf 2007251) (lf 2007251)) (lf 138547525812270))) (node (node (node (lf 2885902347) (lf 131948912214021) (lf 2885902347) (lf 2885902347)) (node (lf 16174686353) (lf 9298194940028278063156) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 9298240002412830916708) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 8560118009296671146032) (lf 2089087) (lf 2089087))) (node (node (lf 10182836929063844724740) (lf 918834390145531958) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 8043699252721969889338) (lf 3825655861) (lf 3825655861)) (node (lf 128108608413863) (lf 140752723410980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522863) (lf 2097246) (lf 3522863) (lf 3522863))) (node (node (lf 120409073901723) (lf 837768490630152238) (lf 120409073901723) (lf 120409073901723)) (node (lf 8338874188302428700867) (lf 1026932871938080844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980484301) (lf 1044959922616074328) (lf 16980484301) (lf 16980484301)) (lf 3408241)) (node (node (lf 127005875314855) (lf 1080990361923141678) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495254455082844172) (lf 1135024762163740756) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8389566517) (lf 10067099670) (lf 8389566517) (lf 8389566517)) (lf 1135006071204577332)))) (node (node (node (node (lf 1597579) (lf 927843786880041018) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 8486340042399976734772) (lf 11879653541) (lf 11879653541)) (node (lf 1071970524325265550) (lf 1144052852273938516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023607) (lf 990893083829141536) (lf 2023607) (lf 2023607))) (node (node (lf 13758505101) (lf 1144034161180262490) (lf 13758505101) (lf 13758505101)) (node (lf 3825639461) (lf 8412634131997808754742) (lf 3825639461) (lf 3825639461)) (node (lf 1126020317460381850) (lf 1022421578950361108) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3416479) (lf 855785090578890808) (lf 3416479) (lf 3416479))) (node (node (lf 118209782210711) (lf 1026932875830526028) (lf 118209782210711) (lf 118209782210711)) (node (lf 483381) (lf 1035930175722389562) (lf 483381) (lf 483381)) (node (lf 15638241481) (lf 140754334122032) (lf 15638241481) (lf 15638241481)) (lf 3457357)) (node (node (lf 88521357582479) (lf 1026922976333217838) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023060679) (lf 1080976068271931468) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144046262788341966) (lf 666610816484802574) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506557))) (node (node (node (lf 319495) (lf 1135009369739460666) (lf 319495) (lf 319495)) (node (lf 11879669925) (lf 927840485727911988) (lf 11879669925) (lf 11879669925)) (node (lf 48933972369477) (lf 9298239994716249522262) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443580601) (lf 104464611000356) (lf 16443580601) (lf 16443580601))) (node (node (lf 3288473615) (lf 1135039055815114759) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 8043744286519220420662) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 1044959918186889238) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 12751454270) (lf 3244303) (lf 3244303))) (node (node (lf 5973155865) (lf 131951999451220) (lf 5973155865) (lf 5973155865)) (node (lf 105015911309471) (lf 9371927876426256826426) (lf 105015911309471) (lf 105015911309471)) (node (lf 1941731) (lf 1044959920871243838) (lf 1941731) (lf 1941731)) (lf 3440987)) (node (node (lf 10805829777) (lf 1035941170838618158) (lf 10805829777) (lf 10805829777)) (node (lf 13490512069) (lf 1144027563506171982) (lf 13490512069) (lf 13490512069)) (node (lf 1153054011731804336) (lf 7969669061156398088212) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 138549069389948))) (node (node (node (lf 1646725) (lf 1035941173053407310) (lf 1646725) (lf 1646725)) (node (lf 34637770743823) (lf 8486484157588052852788) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311441748119) (lf 9372081016405773746266) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072827) (lf 1153025969352065062) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 139648580960302) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678058756990325784612) (lf 1022435873407041568) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277089) (lf 127556637229126) (lf 3277089) (lf 3277089))) (node (node (lf 10671579275) (lf 131951999451232) (lf 10671579275) (lf 10671579275)) (node (lf 466993) (lf 927853679062138956) (lf 466993) (lf 466993)) (node (lf 8389533805) (lf 1859804) (lf 8389533805) (lf 8389533805)) (lf 3408231)) (node (node (lf 125906229436579) (lf 1026940568519524398) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980235) (lf 1144027563506270286) (lf 13758980235) (lf 13758980235)) (node (lf 2023635) (lf 120956211937300) (lf 2023635) (lf 2023635)) (lf 819754097288069172))) (node (node (node (lf 13624254603) (lf 138547391594580) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 9372080995515052818484) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 9372026979807314968678) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 1153025970023153712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12147925139) (lf 1135007172259708982) (lf 12147925139) (lf 12147925139)) (node (lf 12416639145) (lf 8855355991966666555450) (lf 12416639145) (lf 12416639145)) (node (lf 9076843046387410583718) (lf 1022424878693253158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 127558113624158) (lf 3522871) (lf 3522871))) (node (node (lf 14832378011) (lf 1080962874132037678) (lf 14832378011) (lf 14832378011)) (node (lf 125907840311491) (lf 1144026463994544204) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211047) (lf 78074720927756) (lf 7584211047) (lf 7584211047)) (lf 3506545)) (node (node (lf 8486322021408760414342) (lf 1144046255204073518) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970472097464516) (lf 1080983764853276756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2072821) (lf 140752253534230) (lf 2072821) (lf 2072821)) (lf 837769595309211702))))))
set_option maxRecDepth 524288 in
private def p31144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94250ec3250642287281ac4af18451b8e37186aa8d5f1abc07c87730d9140ce13b806ca063054c036502f9e3217d42968668a05b10cc1b983a8a037198c24d84990a96406a815c1611e5140a614b82951fa1409e32e83390e9d31fe2628c7f0e7519fe32d84af0cfd409606881c08e6b1e3c39a50238ea21caa7f1c5810972183c7f147058e221c12810c6fd0ec71df43b1501f82c606b233fc32f0cfd40761d384faa037177c3475019885a12ac24250178f321d2a7d1c4cb1f45405630685870cf1404e2a785e9093940461c884eea01f14142d2500d8cca3c2c18d8f0d052a0a5c7ea46d58f221b527bdcf7b009d3c2e3328557047608f4785500b8ada16da353c5810d4d40262c086788edf1dbc29d50078b2a1a1a7e9c56f07c63fba7e3c6230d0d3ed633285ed052a0a5c7e9849e8d3f1a7c3cb473d8cb60f442b38fb48d4f196c39e86a71f8d40160b08ff4a00315ec8005003846e400605082508d4f1cec33c86a70b861e543344fff8f461cea7e3c65b0912121c2998fc69ffb196433f4ffb8b1a19fa3d0c5950d191c8e63f87228e9f184433e473d8cae1e843d286a70d3e1e5439e8ffa8d471a8c3a74ffb8912121c29685c50cd104a607381289ff307b472e4f9b8cca0a3c7cd4ff788e611627fac665051e0cfc18b4ff38cca0d0c3474ff18cca05dc78f446d8c56047c179446788da177c233467b8b1e1964308833d0cf53fbe2cb85589fdb0f941f080269fd719643348f851fd3196430685870cf513ce26584f29fcf13442cd83a70c4e14027dbc3d91f6d3f9610e821709cd3f8e78e86788ed71a9c3b5853a8edb14ec131876d0f321bc27f0c4d109aa07f23a1c6a30e853f7e33286749fbb159c7edc4bb0cb23f6433487950d4e1cec3d08f3a9fb312ec1e9858d0cb2170c2e2867918aa12127ebc7990e793f561f48fd387ce009a7e8c3df07b6009a7e7c67918ab315439e4fcd81120dd407780269f9715e41274fc99f4e1e9a7e3c5c90cf13f1626984d5004d3f0e30784bd0cf13f063ce871f8efa1c7a7dfc16f02e6009a7dec5a50f2e1e643bb469b8d361aec0534fbb9e2a1dd27dcc6ef0f461dd27dbc57b1eb93ed63d2869f0e7a1e8435387950cd217142424fb38b023ec632c867a9f5f133c2ba8f5c9f5b18ac08f82ec9f0b3e143d046f78bda11ba352c6a50ded1a8632c86810f4e1a8437d822f050a3e047d5c35f05993ea63798fa78f1e1d827d2c22f04c53c6e78d853a9f470e442794fa18ec61df439b4f9f819e09e27c0c6811f02098a7cec53b0e821df43b74f9b867e0c527ccc0a104a53e5e29785390b4e096420a4f95845e0a141884f938852115a7c8c4330c56047c23746798cb219e27c7c48507e63e2e7c5873a9f1b1e847c5c7a30e313e26117826f04c53e1e39d8f858f461e5237ac77d0de93e0e32c822f067609ac3408f818dea1df43d44f7f81be040a7bec04703f53dee3b986ae9ef30dac1d54f77806a085c0e281e6857b0b6c18342b38566176415e4f75808e08640fd4f73886612627b8c0e501c617ba7b7c28906293db6090862b02453dae14382ec9b9f17842f6846485370a7414d8dce9ed300cc0a5806c89f3134427c85589ecf180c15b4f6580920dc41ec83a89ec7011c11a81fc9ec33d742ac866302f13d7e10c8217049d3d7633282370ab13d6e2cd83d90ab13d6616c83469eaf011c10d806c9eab01241e1806c9ea70c1c7a8c60305753d3e0bd82ba8dc71e4c3714f4b842e3d2a7a6c14f03813d2e02381c503fd1c563c887149e9308dc129818506353d0632f85710c0a19c279ec06109013cd6390853b0d461dc2799c42908e6115a790c17102ea009a788c4330cc63c8424f83e707553c2679b84c098ff1e8c3a44c558d3e1e925f2c3cf07e52eae784849e94eb0e8401349f7823e11a24b5c96b18fe29d43ca87970d4e1a7c391873b0f421d2c60a8f410cb23c445d58f3318aa10ac79d8f3d13ee2f92799c66309463cd2788cf410cb23c4478c8c5502c627dc5f2858d0cfe131420a8329036a028c0d74f1187a20f3c62a8be502c627da53acf1118fa31fc32c8f33182a29d4334856717553c9614482ba94eb02842bd85f50cd2158c638832514ea0794129823706422d4a788c5ff18fe25ac32c85790cbe3d0433a8f110e7a1a7c3d28f249e8f02340e882529e8b197c2bc85ff0ce13d0e23984c09e6b058c32c8f41093612641f184331e693c9e26784e49e2718ac2f749f79e8219644fb8c390c1e3c9a4fbc9f71e5a31524fbcf410cb23c4c2e484850a6627da7a0c4af096a12cc62a8be518723cfe33181631e413c9679289f78cfe0cd44fb4f3d82aa058c2438c549e27196433c85331e253cee32c858d07a619e42e484849e6b30e45f2860f0b1a19e2788c659094a31542578f111e691c3e352870e9e730f143254f379e2a1d2279ac4a5094e31545d583d109093cce2fa8c149e6307840364f2f8cc610cc1f184969e5b198c79047018f321c02795c6590e761cf4353869f0f2a1e9433485290cf13ca611b83189e4f19e4792c58f13ed3c8e147834e9e430f8c78fc433093d3c7629d87a51e371e643b64f198cb610ac2424f1786d60efc30083869e2b1e8c3d04f13890a3c462158c149e1f1a8c3d54f0d893a17b418d4f0b893a3c2621c843b004d3c1e312868e9e0b12c41e783910821) (ReplayFast.packedGroup 6 0x1d52355c7a30d551c5e3d1875c801b1dcc00646ed8ee61bb2372c7730dc91ae63b986b88d831dcc36047118ee61c5a375c78d0dd51b463c686d08d8f1e3436346ff8e221bfa399c7510e651c863a887208ed31df43b743698efa0da23abc77d0ef51cbe3c7872e8e8f1e3c3ab47138e8e1da2385c7470e151b9e3a386e68daf1e4c36b46e98f221ba22e7c78b0b9d1ac63c485ce8d571e0c2e7453b8ee214ea1b4c71306d1013e358804e8d531aac027469d8d52013a006c69d0019431e1bd85650bf20fd4046825303a213827fdc6591ff50c4632e83108cd3195c33446818cb21a02244c65b0911123632d848c890b196c24244878cb6121a245c65b0915137626484dc89bf132426f44e189921382859c049216542962b790a4a0af011482b506b89a241aa842c56d2109400e2bd9002a05b01248164f298cca3ca2815c66520551e8633087a0a00f19848034fc78cc23f1a7b6c0451ed9431610b8f7c9fcb133c7f24f7f80663dfa7bcc0491ef13f2e11b8fca825301140944fc38b1a3f0a78fc6631e3d3dce3318f729edf19947b741fd808e07f20ffc04703fd080e0238202875b01241d643b180920ec21d5c04907550ea602483a8875f01241d7468b8cc21a2a344c6610d111a36330868c8d0f1984343468f8cc21a3a783c6611e0d080602382008937198c24d44998cc6126218ec6650639127e331849e892f198c24b449d8cc612720e7c4d5039d0dde26983768167010c05940b7808602da280c4d10a01048e0228122824b01140924127808a049a05ac043016902be02180ae8163010c05841038066040a090c0450241139e26784e689d3133c27444ff89a213fa27ec4d109f913ee26884fa83cf00d40f34385806e0e121c1c03707050e2601b8388870f00dc1c3438b806e0e2a18ac66506290c5e33283168633199418c431b8cca0c6a275c4cf09d519d632f86748ce7197c33946718cbe19c2337c65f0cdd42c632b90b0a15b195c8564017806a005a830c56920c1404e33190129fc3011c7f04f17806e3c5a861c0af010643060428558a17f013c07b86c50d5542f61d684d306e617ba85dc551047a08ec2f790b9886a10dc01350b58aa242d285bcd391a66327c23dc139005e11ea85ac54f01163f12787c58709e11cae787872aa1670dc41d550b18cb6197459e50978c02133c273864d0442425a857c961095e255a856c65b0cb2317a80ec61d0b2e1344289901ca13f427c855c04908cd42a626484cb18e5429e1e78414a14b09dc84250a38c1a183c61d508d8602423279ccf39096a12cc5e54f3997ba12f461844e58c023ce42724655a13a1952850c58f0b0e27e284fc61d08ce11a41b983aaa13b12d42578bd48cab2f7425d8c488ca7194c2e88654a1370f94056808aa133051c0a2864ea12f192c3268153060d42562cb909387b21082847c47f08cd423617f806c802f015c00b81e6a10f011402382f2a0f3187c180811305d941de2cb9038a0e73c543a950178996162c30a90728f2f405c3cb507383da13c282fc5d708be193a6a0cfa904c518fe268908680a318fc6b8805120ee41e42ee908d211e41cc82f907d1a81423e2ee900706914236832908ca0d30f4c78c41fb8722354a028c63f1ae241e483490770cee0144008805d20fa423483281fb0692421c72f908f21230c843e2508f864220c40f687fca11b0c843f0508b806600d48445069a11641a482f508ba11618648398033006a42241a187ae8fbb00cc01a90890fb9422e01980350ff242263018f24a10f144c30d906aa10b165c2de50838b2616e2840c42d0972121a394c77d0e5141f619a832f0f8941ee25c8678a0f30c9431f447b888211ea83ac45d0bdd4196301907a8ec3155c129463fa0ca144c45a87d30b16140c01b9061115a13246b890750c7e203430a81ed09e21d843c786f320fa1f4c018803504da41e4131507f84fa0bdc16650718a9a16f231fc63f20f641c23dfc031006a094a31fc61f00ba01448328513002207f42ec86030c7e1efc3fa506f879a106a3dfc2eb0f7e0cfc837507b806600d4143907aa0eb0cd483a8619118d1bbe3d186eea0fb00c401a8254a0f70bf415c5059809e416404a50798456094a83bc031006a08dc129507586520cd446390738b2a1a22838c7f5006200d4129823720df0c7c41d506d8b2616da835c59309f941a630c90068e771cec3d187490981419e7c583eea0cb00c401a85b720c715341295061899e180428e84e4a0bf0c8442147598efa1d6234dc03b0d35417619d8d3689df161c27746ad8f1a1ab402746e3809e1b8c0ea505b8eae1e3c3cd46cd8f221b3281dc14f20751e163cc87850b9d1abe357804e88f711ec07c87390d8b1e4c362447b877211ea82cc6b50d552f7e06b810a979b198482c8bc3978612ac25684af17992f0e5e18bdf096e30ca5e1c4b909762f0a82cc6630cc241646258bcf979e12f461050598cc619845e08bd7985612c45eb4bc1896612d45e05057828e048282acc6f189212e46185053866a2692820c32f208141461958aeea09f183430a8aeea09b0b3c3d386fb8f1e1bea825c4a9032d41262fd87878f1e1e1c2e746bb8f221aea823c32f06662a42822c61308ae3e8427750438142100a820c32d14011ad63c986b4a07f047c177503d82a240ee068806ca073148c2db5037813a)) (q (ReplayFast.packedGroup 6 0x704755819d034606847068db71bf201d409886d89353168490086b31f8e152c2a6853d240638dc89090cf22462da44d486230d16034413c8067043207041a28a9503da39b2901c5a11c6603440c58279043e094a900c6b31f8e153429e8e1b1d2a3ef60c582508ef7157c7de46b39d1e06e40db85a10d6609e411283611d551ace06780cb1dee113425f8d991b6e3bcc7778071011e1adc35986d10d76029c256840f1dc2118c6fc877b0db237740c18e0ca3ff01ac13c51fd850e476237bc62b023e1bdc23651fb8a86155c12751f98af20bc6303867485d30bc42f082e8880f15ec20351f78ec61ac2076c0ed0bdd47d60e481e6a3e703dc001808ea3e3180427342d785c20b5c2f751ef810602ca8f6c6cf01f31b1407c51eb8dce1b2a8f2c07123c947a635a86bca3cf15d42ac824309cd46c607b91b10215479605391e50d791b6606d815b02161b4436c51e58d6a0242058c079018e02c28f1c5eb0bba0bba8f0c3e3093d29d685c91c708ca046c53a51df846e43c4144829504a2094c8eec21f03cd3ef67de8668a3b73fb48d651d98c3e0baa8ebc0d11e9947562198468a3a710b42148c00a3a312cc25c8c44a39f14a47d851cd817e02f470a471380ea029a286c5970841013e02787130a19472e6b38451196d472621684291805471e85c8468a38b17842f68468a38708bc1334f95877e3e528e0c1c303a946fe1528cec99eb329c1528cf4a06b30dc81a8c2ca37b17cc7f551bb9ffa3cdc26251b98852111a8dbc0c9016946d62cd81f90a0146ce07b91b18d8a1b3a8d7c26d011a09428d6c59b0ab146ae2c78680a35309f48b24317851e0d0418b51a78aca45f28d2c06104f1468e1b9843c87eb0f441fa51858c3e46128d0c60f0cf9467e0738122a33b17242998484a3370bdc13e82cea3330bf48c551978f561e7c7fe867d0a5246562e186688d1318941a08688a32715e43385191851e17ba8c2c60323093c3e2c78f0ea31f166c31383a709f546362c78ffca3170a1c7b351898146099a8c3c6070ce1461617e864ea3070a1c17e82b4a30318242f7517f8856121a8bec37b09c145ee0f282baa2f30d3c8b1441787a6164420b51779fda1562874c60921d145d63348f850cf9449e2cd9126a22b180488a51738a6e12128b8c6190d1545be30d8500a2bb0a148ae4c398c2a185c61c516d828204828b5c1e509cd45a60f68262a2cf3f2480b5021a0420b328b2c4cb0c2a1e1a8b1c289062d458628184fca2bf1aac3ca4e5f83da397a7fbc4291fed457613e8a20a2b7155c1284bf5885a10ac5fa5159828e049a8abc21b040145562298ee4a2a70a2415b5151828604828a7c1e5229b15d4275514b8bea43547c38f80a29305b4806514787ba44828a2c16d2275450e2bc8674a28310a4221513f8c1e11cc33e8f37098544f611b8314a2770f74251849ca2730a242f751378f4a1a7c33451358ac617cc3345133894e19d2898c2371edd44be0ed824ea25b10ac88b512b829e01b2894c38d08c9445630d9114a24f0e9c20d511d8bea183c239911d098544961b78382a24718842cc8686a24315ec05084049e573cac242852d0a6619a47c28678a23f17f43c351178bea27dc79584850f4a445a88ec74b0e921a7c78a911b8cd214a433c51199e2a121488bc5330cf14456288910ea2271d0c243510f89f613fc29e8fe5221e3df2888c7330f3d443e0e284e6a21b0dac1d450cda1aa43343cf510b8aca11cc2fc842922130dec22183ef0e3e1cc2883c5990c420f041e484faa20b08747be510382960c1a880c1cd1ef943fe7eb8484a1fb17d486a50fb97be107a272c51f09c90e062b983811e4d43e63c287a4a1ef1d0c2e750e38ae2438a87ac081015d43ce0a28120a19717fc86550f1846e0c6a877c225060d43b622b87350e7d02de04080b69fc715947f150eba0b23e02874c1e50569439e3d28fd71f0127de7eb869f13ed43961bd8473085217e422150e38c0a3c9a870c3d90835437e30c8686a1bb0f443b750db89b6436622190d78e661d6a337c4a50cdd43562b38668a1a715dc250866ea193159c86490d19f0e19a2867c59d1f8d433635184c0a19715dc253866ea19310b4861c3d1090942061138526a0bf0f4c242505988864116397873ea077159c7f5502f88ce119421b8120a03310cc24b50118ac63faa7f1c37b09b53e6630c8f978b3a1a1a393c7270e6a115a20ec54b08393e561b583ac9f1f3c6c3af4f838e8612127c0c3d11e313d2601490589e7719647f14f118b223e5a787c6591f013c3632d8f8e8d430cec3504f058cca3d225efc04321852eae265904493ef195c81747a38cc62eaa272c4cf09c91e6630990108f27163c7c1479180923c423c7c6651e191e3625d8f3a8f171624782478989963c3a3c1c62b13ed1df62ef905e8ef700f45ef44ef899613ba3b9c22520751dc632c90808edf196c80c42bd828a0af23aec57b1f311d5619b8f948e9f19643a744db8992136a07bc02b01ed075e01681d683ab00b40ea40938052024a047c029011d02460148090812b00a404a410d807a0432085c03d0215044601e8110821f00f40874109807a0422052c03b0149029e01d80a683e300fc0f841ef807e07ba07dc02b01f503e601580f8872b01041ca439380820e4a33ec6590cf913c626584f08e371e6438d47518f32) (ReplayFast.packedGroup 6 0x17540c2809d0132063412290f10576326c3f38fc501aa03c466182250c8e0af40a2830702321fa466388e3065e23ca663cd3d097e34e23f4ca1b14de0cbc85b47e7899e134c1c487e90fde4ac43f34cc386c2349a64ed2cf19d20a9464e4c9b848a4b3c8df9093193932462a887bf0bba151c2a785e90bd6133c26a85d504a2093c0c28099031a4b5c9628c9b1aa64acc0f380170ca23464966806b00ce3f1424080d501e2046c2318ca3083602c46488cc30542349a661c13501ee1b247bd8cc1817a324a64dc5eb0baa0a6415b86450c8e346465292cd193633046878cc719fe031406c803f217d330665292c5193633e46668cc11986110401f80c5259133e606c836319f2345c01f847b037242fa971c5790baa19d42a88cdb0316094466d80d10af2175433a86710d2e4b8c2a8818b04a6078413c52e59e2a19f2971c55103164b8612992d104a14b7e150813701ed4b7606b8108a5b71d5c3a052cda59a35a296cc2a52381329609e81351949326e1b18c9aa5af15443df85e90bd6133c26884d50baa011c7af81ff1eee3f1415b82df01e14b560638079015d07ee0fd88aaa5a701cc04752d1899e13548ee52cf85420a7c64c52cd8776350a371c1c30dc54b2696486a8a597030464651f38d5a1aa435b86c523e54b2636280faa58f0ff41c452c5805600bc65052c3819609e285fc02b217d4b061568d52992300fc01d8c90a57f01e40594d19a57e34641048d08a57f084c1068cf8a57b336c95dcd59097e359295cc6d3021511ee06c847a9aa7133c26a8d52a56f010401e8cb2a56b02ac21052b3899e135411181e6a1b715941bd90daa5630dec6a14cd799ae110466f52af895610b424352ad84ee16f2955c4cf09a60e1a950c03325414aa626784d1182630742828c18a54f133c268805900ae149a952c19f05d9348e67484d91a4535d60fe82ee82eb12f4496417182ea05c47e241fb8bba151c2a785e909a201140218049114611bc212888703f6216a6a9c22103cd1abe10686ae979f19dc5e18bce997b354c6ba845319794a8e10c81fca543038403d8fc483f712f40fd46938d26401a94fc6050ce94a760b58167004d4a6e2ce8f06a2d718248b55299897212bc5945297964e12cc59a52958aea3c9a949c14708c60492948c36b070d4a3e1f18420a51b165c13c528b843607fa7bfc1411efd4a2610c822709fd4a1e0f38f77044613f211dc29504760c52942c501220a13ea941c57306fe13aa940c57b04a549fe0678402a4fb18c431d85ee86fb15b41be8402a01b05b4251900ca4f7032487a5279808a010c0d9527582ee3ed493a5277847a0c6a93ac177047a0c727dac5ed1f6908f62ab823b047a1e8a939c42d091949c61a08f06a4df0dec26d5117885612ec88b526d8c223ec2935c3dd092d49a601081e6a4cf164c28985b6a4cb1b0436d52638ad6461a930c61f05d9497e307842d1e55170624687430f563f0a2dfc5c10a7a16fa3ccc4cb0f3149760a18122a4b73e1c24552598cd23e1c82f52578e76417a92ac27d0c2e1aaa929ce151c4a0d6470e4fb5893e0fa47da525188661192927c3a70c4e119283dc60f20f5464630f9190a49b15d4128524b879e10427f8cff102ee155c18e4f5b89a23d6a8c8c665232149260bb91e0a48f07f4175524586663ec2921c11f08cd49061478314a0db143c836523fa24a0e0c1b58464a47b1d643a044db89b648ee1f787210eb548e61e3838aa46f0de41f74bab87222eaa91ac6610c4a48ce14385eea4631c843bf522f8b0215842d1522d8c5217ba79dc3d11e7548ae2f082b48ea31d443bb52299e2a3ec2913c28d01fe0ada912c25504a2076c11c8026a447177c32852218c3e0bf47b5521f82c243c290ec14d090144ee0b68433227545ae2ba916aa43717d4334521992d6319a90bc123068a049290ac52500a201b2319c0e901d618f431985eea4270a8c0ea51ad875a0ea47b291aca4230494907c0eb01d217ba8b7c53d0a96100a204d16f0a4d10062048543080148361458291060d482e14a823b063548260ee857509cd481e36681088d5f0304014803d01ae1aba902c5450aae1012211c2ad0205107620e8422a40716643475201866a0cb41988a928f0301ac03285a104f11a6e77b869b0f021aea8d2cdf909011a6e3c0869b0b4238cc25f8eef234a01940359146a34b12040338061228f09e47474e0d80d6019c2404df980ce4692004c109001207ba3c0c6190f02034406686871b33153429e82508f031864343854b0d163e6434d85a10f0205440e0819d0342068c77b8db71b32126c4d4826f1d2a09e403584809b33383403a8df9031606246cc8ddd025a451c25884ad0db1451e05d80a70d7b1af435a808e8f0316843c090cf84f2089411386528f0318643c08686a127089413c4e458946451a5b4c59d212526e629e854b080926a64d484ab096226ea4d4c9d3095a26e234dc9a90d3609b47e387818a9a14f43c0825093531a6c35dc3631c651ace35d80a48d37188c34585a10d66480434d80b904f238cc03381c1034636dc05d8d990f03062c779469b889a188c34586b324022da42d083291f8e15f44d485611c66169c068878104f21c3c0338205043e08641b381c11c8a399c14f819d0346070c0ea8e0d1b6e1b8403a869a96d3168477b8e33095a034413c8067044a))) (q (q (ReplayFast.packedGroup 6 0x4e86575826f131d4e7e4b8826f11b94e762c185a6847b08f47da831aa737126424d85ed0aae0c6a726c1ed1c994e6618e854d0aae1a3c2ef849ea72f25b447f81ed11b94e56265861503da4ba29c9c2a508914e463ab85a6a70f17e41bd9387271b10ac9c6538f8c3a11a2863c7590e3e431a9c6c3d109154e2e3a885a4a7131aac3a95387a47a13829c2c36d0ab14e0e29e854b07fd4e061b68388a6ff0f141c3537d8b0a16929bdc51126f3186c27e44e986da0e0a273c4e709d20efc1b5857307054dde0a68102a6eb01241d28026a6e7152c24f53718a0a320238bc7170ee943ee2a685510aae43ea9b7c3750879415e6e7905708dd4db6920854d1e0d4dae47f833111b94da632d842b0f094d9e3b184f2a6cb0a3c19f831ca6c70ccc93650ffa0f610b425c90ff0f494d863b58774a6bf15bc2de535d845e0a140f6935b859a098c37a86fca4571744915512f846a44ba9acd359065e0cac55e5359964a0ccc54153578b1609bc6a053558156107293bc17724ed4d4e06f81229fab17b41468fd5093d4d4624b929d269f126424d843b07d2009a24bc43907ce125a203c3dd0142101a9a6c02506e64b629a5c1db039d4d261a78349268f05849a2c28921e14d0e15991fb049a060424e53418ade4c4611b824e9a8307b46a093348d131a242a69310a67f10cc3c1533d846e4902807c26f201d4c062c5850526014a06147831aa3bb15ec94091dd04a14cee2b2855d16f54ce60b1849ea04318540f69021266b141480b531f851e43c285bc4cb216d48562919214a3b713448ed4f1d8cb23c7289bc55f226d03e609c80f88563052c15851e7899e479a89fc4b3227d42ee33290baa17b012485e4f0d87a23c32350c58f0d4145062fa9140a603157c980522d9fc248b294bd299252d43ae21590eaa5b3166499a526d8b0249b2686c1371a19460626791809a1f04cc6875213840e4b628f2c0bb23c91336107921286d313341b452f787864c7a95fc3df25ed354e1108d52a33f05048cf4f3d878a3cf28e0c20723810df61ed837c8fcf14fc3f344238296108a8fec2fd23f91e662c48798a0db15a483651b58c5246d23c4c60d0f1113be30684ee8eab19743aa5291877e4a42063c0c7257d4a6e1a2929aa66f0f1495552038c42480a8a7c609229d44361df910ca18b07148624f79877e3de299ac62125093c762658f1d1fd14c461a09240a26f44dc936529f851a4c42437cfd12052059418d455b8ab621bc604855d0ac2157c6028b751816129c94f486fa652302c4379333864a2922437c87310de158c2b38c0525062dd2998c3211815401e30c9006a65f06fc0de806ca50718240f2875d250608e411a8027051a03fc15d532d87ba128c24d532ba5ae13ea994c6971e894c9e62a8680a64b18a428053238a3a45aa818c22520614ba63c286f9059947be1c192e9070d13fe31384fea183032c05991ef21814c8630d84faa63f13dc1d5531d8a86108298dc56f0b754c6606590f4a62f14f42a6824ea62b18742375313829a05440cb40878112021c2ac53118516009a987c59707b215b42ac530d8ace0f441f750078d2a401a89cc66522714c2e145828d1fd94c2625382f0a60f43c47ae930582d205947e24bdf81962f7a981c3cf07dd4c0613785a4a5ff175c2ef864e8efb119c30e877d08c94bf62c282668ae315c494f52fb83ba073a97cc79d0eb2138297bc09b25eb08e404552f38b2613ea978c5930b751b560ad86d50d8547b606b91eca5df067424d52ed87064b5c1b6841a8487092c12152eb875201fc1d640ed81de03b2048c07101760242974c57309cd4b9e1e0806c9ef718d43208f708dbf3dec36f81ba9a4318e4317920e84ab0f24690424d849a151412a424384861562690c1511a4148b60108f7d03fa0a4c91640f988f203e439c52e3878e0e1a970c3c307594b760c68250a52b4a540f35181850e460296bc36b077e0e0a967c3c509014b260398090a58b188c68c52b182a24ab606481c0a3db04b48f692dca4af01c405d80a685cf483c09142e385c60b9c2f747a18d2a1e828dfc3c10751467e06f81a902450b7616e82d30bdd42fe312868a8d1b167434642af855e0a9c2f750b78f0a1d7c2794f3d87fa0e0a6a9c2a703cd0ac608182a9056217ba03fc59b09f901f603e807f0ab134fe0d390f49a7b15bc9564d33828e467a690c031019a01b268cc59d0d1d345e1b783889a1f114c0854d0d81b20a8c07b4cf9804a00841c38069020533a60328063070e333601281e6998f019479e4cb1803a02ba652cf5f03f9326e1b083631a1932461b083571a411f9e2a892e08d5f0bf46a941fba5c615e42ea86710d221a5c2a887bf0cea17ac26784d3094e0e2464887e704a64b4410f81fb03060ab407f90f10d5e4b0c85a87e9808a011c8f146af843e153c2a886af19361fa47e24c9b899e134c1c4888310a64ac445846af836a153c2a886af0fd23f1402280430355322e21592568fd34b0c04546af8696322c1b08d2083f706d42f584d10baa063c15b91990c8a191c1828f4b0fd207ec64d8fc502d2057c3574c9b82ca0574357c34b0d5e322c48a832b1201322e1978c9a8d5f329464f8d3f191634cc69c8cfd19620eec22086ae99370ccc47a41fba57607ea3f4c04501ce3f140af81208fcf133c2698389192215443df85e90bd6) (ReplayFast.packedGroup 6 0xc6c2ec94f70f1d5406021841ca9ff27644fc8391138553f62b293f68edb08bc3b654fb8af219caa18c62128611a2e1a3868a89cf431427354f9885610a46154f35879e3cd2a7bc5430ce953d663a916b14f153ce3a584c08db301d436c54f181420932a77c3790a06438a8d8c12d236153b60b181aaa363035c8d854eb8ac24e72a63c627298d53a65ff84af18113dce2528f72a9cf31ac2578c5aa9cb140c98d4385846a3df21b5c36b0709538e2cb841ea9c3172c86154df8ac2169aa6ec5810b45536e1158250a9b312d426251778b2e45daa6bc4af22e94fd628193f4a9ab13242b294d38cba163c1178768a0330a1432e9018a9a33c54a675019895e10ac80c54cf896a3feaa2ac15528a952fe8738680a8d752fc25d946aa99b15e48c354cb9f623fa42c68be6a99312bc86154c7874e11baa62c4b5098152fe2c684bb0d01523e2c684bd0d0147de2c791f6a8db08fc1238558a3ef16344e140e181c24dda28ac4cb23ee405a1cfc5150c4e164c1cf84faa78f13241bd93c6a49b08dc926414182820492a0fd48f1f8d14ae215852aa39f0054a5f45b98ade16e2295d1cf0a5614c4a368668a687507c9a154c3831a0932a25c3190a9a512aa60c55f0cd152fe02a8102a26715dc899536787420dda887cf2725ae443a610c42b085230828b9c79b0f2a1e1c7ff91728e6f4d9c39b54bda1aa52ee7c28fc2a973058c9e851378b0244daa5bc22f2955406681394770f4e14c43c344a187ba128480c54b582c63c7aa59c21d04013fc60bb8fb51fe1473e32b87850f0e1e943cd91cea9631dc462a907aa8ef196c33c87a728ee1e92a04c629281152be3c3873f090952b62239045090952ae2c883cf0ed51bb61e986eca9533cbc0bf8f2ca4d7128c93554a78ad23c9aa52c5ed277e0f9c24f51cfa39e19a2a51c0c7035d05ae0b583e9093d52862b78250a783132c9e0549f8b0e13caa4ec4b9128d526e19d9470880f128c20354998aba1da2a4bc28f02da43c29dfc291277d3dce0b18f72a92b4e0468b849ea927155c1f383e90f7e009aa48c4a523f1523e2a58f1ea91b188c2f7539b82da12949cd548b82da3cb2a44c03500660aea303c6072465521e311868ea6a705049a95485874e189c2cd9284a9070cd4a384f1d8b0e3c72a40d0e70cf951fe802891ca6571784347517d8b2645f23b6c4cb0b1607b43b64fcf9f9e3e028bec50f26563c9a86bc56521ae45f2a3ec7431f015196a328a1b064a2d1aa3dc577094e19d42ec921ea827504c8785479897641a2a3bc7871fae45caa3ac5970b7551ce25c912ca8e3163c7d8546f8c5241aa0bac175128d51b69148794a8d7315482f426b814609aaa34d3690f49515ea2b8b49066a2672a33c1b1035a0204059546586420c7c536546392c6253c25d892ca8c30f1c955545f8786119aa2ec46908ce10d41d5545b84a607146525459818e06aaa2bc32f065a27baa2ac0a10325514e19288eca8a30f742519018a89f188c34551ff80ca47faa26c625068a1a2a785c16d1e154e661a181772731512e3118ff2a893058c996544787b2100aa22c3d92241510e1448237260e1d740ed886ea8830d14783543f8b064e42a1ec59d24e146ce06b812d236550ee9ba9284a8730d147d6543782c223aaa1ac151038150ce143810105f60adaa18c59909f54df6137937ca85f0f141c54f359e6a4c0aa16c7570e9950ae3988442a84f09bca135429895a1cec7c054278b0a169aa12c34322c5508e1a1902aa84312b4834523187e648c42d3541f849a0634159541d868a047c0d8541b850e43a2a0cc72f0885505e08e843701e140fe315903ea82b1774147833f26ca05cc843816f1f89504e0b0834ea82308dc7cd8958a2c705848b1540f9faa50362a785eea8171874301828921764fe27eac28b1fa950262cd84faa80f4a7c2f74fa988523ea2a02c32d11bd500e08281e905e54ff628193fca8030c9451253ff8c3e180c17e8650a7fb0bd432853fb95a60cc44f352238bae488a9fcc28906354fde1bd9302a7eb0de494a53f3a6923dba9f8c5d90bc219429f7ca6527db4d2489846ed8b221da2280c047009214020f7c1ef0dda1b4a9f5c06b03f94fa636786d702b14f9e1e883f2a7cb05b49a2435b86b639ea9f1c1c505dd4f860e281fca4a3188c92853df82da4e6a9eec97b22d6277a713c35906ca389a2b9c5731e4d46ce8d98108a7b7036407b53d9969645ac50f53d7805600bc22453d58a064db64ca8999231e26821a0c34126d93ea62658fa8a7a70c7c53f53d187c6126a9c5c5f90ac24e2c7f153cf86f60f442b0871f07dd4f361f483e7253e009c0ed82b4a307180c8c153cb8c620ac21adc35b1c2d4816050920520014f262c9931aa78f110c9e2c7330b9d4f0e21985eea78316243b553bf8526009a9dec5830b454eee1c38400a61315dc98450d7a1ae11223a8c7510b453ea6309878689e3098c7d484f0a773041423751618dea1d5c13185a503d245829dbc50322d54d2e145934aa76b166431084fca7670f141c15385a5064e129a5c23526951d862a18760a7630dbc9d75385899e15d48a79385275d4eb601a8031049946068a7916b23020dbc9d653afa29e45ac9d6c3c707054eae2b0855d174d45ee07681788c1318248bd53a986c60d5471353a78302094a9d2c1db04a54e8e0c082ad0499)) (q (ReplayFast.packedGroup 6 0xf94056842487ef1324a4c43f187ee14b41f85539aa721e52aa7c33924d9553630190c51efa086c15a4fa38b123e8a03dc07b004d46f62b191bca787198c9e1554b8c0600d401982b8aa9305849fc4bd797862f5a273c6210b3250c427384fcaa8f12ac2588bd49e6b132479a41d59ebe0802000c00103a9081e01f8206a6e74dcc34755458b264a12a5bc65d296d550e2b1910aa0b7416c7f1554186422c92a9fc21904f154f61c694308f234cfc7c883c10f21450625a84b3160d44461bd90fd22224502a9dc4b51611416e82d90fcaa733c5433d5537871a54d62cb841aa2333ffc88c5533a8422d2e62a8b4a9e1f0cec78755318742106aa97c58d0b1e2652787c22f1e1d54b6199874eaa57163c19a8ffcaa533e147fe55278ac6486a8dcc4732371546619d8ffca36b028c13691c2823b531c1d39127236a04747f655159e321d0c8cb54038c1e520a22dd40308b554460b6849ea61b44d43ce871f06f64c3279ac37b0aca3cd2a87d29129ed4fa621493e8aa1b10ac1bd8448a8e706940c7545189763fea9f4c4730885419e1e8856506f6419a168c2d1071a4ee29ecc10503d21cde39b845a9daf0dec76b53278aba0dec1e89067a0ce3e0280cc611203145ee3079472a25316047fe510b88564962869c5050f311e5e90d87971e8543460aa848ca19b547486a507b885612b492c503787464a127c3c68f02c64dca5abc55f24352d569c68f8721f92d4e1d0846e9697163425d86788ee312e49938770880f0f4c2034b439f763ec259cc3cf22152cb67c0923d234d243e2ce841a836306c44874b1f87820eb2587c26f29d52bf630e86508dd7159c2e485c321a2430a337c73d232e19f43a185c9299115de2b79036810f021c8bd41b183622d0a203c58d21fd0f5e2c090fe836315dc587840707ae06c45968a8d16ae19bc3758b388cdf101c57e856b0d2e17fc33746eb87a21bac87f4afd8aee2c3c20381b1165a2d4c57e87491e2a2d2a57ec577161e101c0d88b2d163e11cc26084b315f92d2e3498afd96ae2a3630c86911f2d287e2588f428aef06c459684b1080e2c7c23984c10e923c547e18b570d223bda1ebc3d70aee2d4c0d88b2d1e2a1a4c5ab9513080d1a4e259860f201115de1eb8f151ffe101c57e81b1165a17fc34b90d316721dbc299907b2a1d0f5e2bb8afc81bb037414083d587aa0f5c006457783622cb458f847308521d24396869308860de42bb8b39095613022bbc407094e15dc1ee83fe8d27101c2fe9309143d101e0d88b2d16aa2d0c3498b570966183c58f84290bea44b42398b39151a1cb43ca844321aa0de42038afc951b2d0c3498b5703622cb430784b31e2a1bac33c49a182c64782395c55f09821e5c334469396aa1a4c8038b528d27157ca8c89a083632d0c5a58b550362544430e869316ae12d43958471219a2ce42508afd079e53143a687490e523c542088679071a18447c88a8ca19b1cac2388b1f03622d2c5aa861d0d262d5ca108fff0e925312395cb1f03622d2c5aa861d0d262d5c25a872b08662ce4a1087430f563fec19a89a08e572c7c0d88b4b16aa18743498b57096a544439590cd16711cae0d88b4b16aa1a4c5ab84b52a22128499f846515fa2a341c683cf0c2210443958678a19b0f4ca1087410e861ca43d586790c222a3408f846b071a10425a5c1b1219a2bf49f48b5716961e547ff8f150f1a514459c4b4b963e486c89a855f16962d4c28e832527b14336a8681b11fba2ce421984b5079e159ca88861d163e486c2fa879d219a1ca4238912908211a4e349951483632c3c0d88f3f1671549613e85fd0f0906c658f81b12a225494a868b43151a19dc19984af10662d541a484a71d89549657e8b1f168606c4546951121ce54365ab93e9a00e5452873c6111e5f12bc7e741b1961e544494d8b5703620ca45a18f2f15fa2c7c79f8b39095e439c7fe4f2f961e4a6c5ab81b116860ca408f82bf2a221134a868f2f167212bc7fe87a51fae2c7c215917f1bfa121406d83d727d20442a86cb0f163e549c94d8b5703622d0c19495111066128c59c4833895e1bde7fe89f70f4906c608f8831106606c437b846d07420a4c148950c8363047c3158831106606c410d81f31f5a17b4149846f0742543601380ad02be06ca0d8c8331062047c0fe82912a4a119c0d8847d2a1906c6315811f05220bb40a98831106606c4055847d00d9549e2538b54aa4b18ac08f82ed106620c41cd950d036202ac846550d8c56047c176814f2a19548e0a8806d07821072922c611248954861cd841caa2b54545a152378a061ddc871871b246d547e2ff8670aa2b26845a9951516aa157ca8cd5192a3b1e74a8dc757284d54662af921b163d545e2e28668aa2b2d4ca89c6910d355446a888b530b0a2682a88c9a10b1e543e8038b56aa1b06fc03646eb8b1e2682371c6190d1d081e10386e280131b443758008a51b01c405240b581962f7c94680b4aa17049c090861d241d5426230841caa0f464c2ec94129f1f3e3c80b50f78cb6437421690f69e171e3c2528f0a8db7040c0c7400d801a1b6c0ac5413a82644f2805c5972015541621684b720bd540e1e887688c0f197c303525f895e497aa47c60f291d469e2fc91a6a93f1834a4f54f78ada511aa0ac55128293f8e2fc8fe2a757157c9d54d538392354a3c7c4a502da) (ReplayFast.packedGroup 6 0x14fc63c837b20862eca66bc6991a9505ceab28172992f335c64b417382e6134404b84d5044a07fc18084cf1afa352c67b8d0b09b231d457281ed13e905ce18084cf1afa352c67b8d1d09b231e413789f482df05bc0b98fc499eb154429f825299c7068c7a647d9812e15442f584d509a61f644c887db0656269c7df831c860319146b7409783f6491c4658ce3012e55c42a3853f19ea191418080cf0b7933d6923809705fa29fc3578cff19ea491c04b82fd14fe232c67192a10aa217ac18d9574a54b00c404c80ff1f89491e6718031012e0c9419082fd242b151c2a785eb0a7e28943fd93069a634f4c5ae43018602191490a4ce38aa2025c29f86af04a5025e04b8c9b012e33fcab88d3119c616d46724d3186c234bc2da8d30812f134426a80972546025c8f187e90bba151c2a785510bd614fc17581a1069a1efc9834097812e40ce29f8551049d34f610e81fc99a3018c03381c0812f17742ea8cd10ca24acc04b85d52865025eab885dd0baa334432786510b6a148c95980350fd217ac15b80ff012d334601a87e92ae2151c29f8d3d0b7633449684d3d806a1fa42ee85470a7e175429185250c8634f42de806d2132478a67fd2a52ae217742ea85032ac219443f485470a7e16ec8f18147248e40cc99b8cfea06700d410f9032aaf70344ab752478bba140cab085d50ca2151c29f95710b764a9402f806b08fa0f149238cff09a2135495191e30fd217742f585d525a2091415b80df26a6467caab90b499ff33b426c8d4299cf339c26c8cfea48f17742f584d109aa491a952c8af25493cc626884d52545025e7e2853f09a6489404b8f30915f133c45888af0a8e153c2f5853f06424c1c5a85561a54a0bf4abd9561064a1fe2abdc3250ff5558695282fd0a8e153c2f5853f260e50061909400a82b151c29f85b6a3c7134426a92a323c54a96ab88503282a29fc46588c719a34ffc17e85d50bba17ac26884d5056e0ad40a692a5043e0914668827703fa037c03682eb08fa467cab09352a54b17ac2ea82b719364a94913818702f642d2a0ad575118e50544ba5371a6e231eaab6c4d509a655b2abcc5850afe27eaabbc5470a9e17ac29f8a7f260e55d618f8b5caae7307c1928a50aae355946b7556f83420702ab6d29d20254a960a880c90bba17ac0e081a3254955ae2558c52aad314149c55561834a42d2668c5510a7e134426a95609937326c669835f19a1559e2a3854f0bd614fc983556583f61a62ab0cca523c555562a784cf0a7e134c2028388aa230c7c53e55018792149aa5cc59b074e4c92a4fc55f1fb54c7629e931c9e2715d428891f09dc34efc78948478a46149403644a1894220ba40dcdb7081e3b823ffc0492a01128623884a1108e555441580490086107440f84ad2a21128602a80590902527c41f881b0ffe128441547ffa93e20fc40d84af0c3a24c42f684a7008e01147808e6b1bfa191c75682ef058a1ffa40dc81b008a11c498a882b095e55843a5874929723f5c78a881f2186405421394c7036155860248043298a558298ac049008a4c52a4fc049008a527c4159399262b10cc98a55558092010c7c381b12aaa207caad88272ac712c41c88edcaab7188c2198930aaab0f8caaa549f8092010ca4f881b2ab612bc2568847103e4d3e2ce934eaab70124021955b2ac3107440f555b88e2544626094b987a60124022874b0e923f5c78a905f0ede1e342138827108e188c237549f8092010c238841d103e12b4a798fd70d3e430c2e290d4a733016402a8480a6f7165c0248043269f0f6420f52938d3e44d282bc50503613e1e2cc86210a013c862cb85430b6d25261e0841a9187125c790934e914b144c990446387824a4c23180230751218643084b30972311a430cc2f095e309a3dec611066641fa279c7bd09e6218446188a492630114024846e918725cc4af84b5291624c2452c4f310c225cc4a484b312bd22362f0905690c31ef42798861118a05dc461823c90c31ef40bb8861114a229c11e486182ee12cc25a888d10c6218411e488d82ee3cb4446888f04791ef62798b5b168a12cc25a8b2f12223cfc58842d18c1a07b433d833d0f521e9c3b186fb05a2527a279cf870f7a0d0c2798b11168a12c4597937b1ee62d629bdcf870f7a0d0c5a284f3162212c45978623086652d441b883507ce501c3b2c325144113ce1f1859d08363e1c3de8343168a3cfc597834509e652e42528b59164211cc2738b4d2222128c57f44e78c02139a37fd37b0aea144486291f089cf144427344f3871a0d0c1a28a8f1e7e2cbc30b89a3065206c47ca858b03da13cc3af87650d3e1bfc83f8a21229e2d3489a8a8d16b11ef648887bd0f7605b411e4f879f0e4e64a88816d2ab55446a88895f09622522a88c9311a320f8c2ef9510a73324447c3d3990c323e1a9ccd3730bbe10cc68c8b2f162212c45a2537382ee4e642f085ed26e545b606f916ca5cf012497346a58b220a14195861703da3e8c3b286a50dfe3eae7d58fa4aabf05b479453c78bf24f1aaaec4b11dd5556e78f854b290d09a62fe91a884c309a429a8260aab309f42fe82f725d1555e17581a505dd55562ce84249f47184c7d154078c06198c2a783e9280d5036331940d093d503e30186630866188ca078f1eaaa71834340555183f24c9288fc42b223d09ae1358424a933)))) (q (q (q (ReplayFast.packedGroup 6 0x336c0a880bb1926012c05c85dd0382068c0cd810f1a6a346466486cf002e036c03986d7065e056202fccff001f32340618d130176324c7988d030086013466d8151196a02e42ee85470bd217ac26885d5001e017c1e483c119ae0354671814b1a6a0bcca0682c90c8e3594237868717862b3206acc8d0186344c7988d03196a02c41bc854f0a7e100c26784d11a4e478c1628adf15420dec55b400f9e62340c0218151196a02c426784d109a60eac007903100da349c8f1821f044e0b146768d6919ae136456f400f801e02ca057c0b106f213646738d23058a32aa03cd43508d1013696581730172330402180791e62340c06a80f1009a02bc0dd40f1848a33b49509213194501360b980b1048a33b402684d91ad23304021803100f23f1405c85e90bd6042c07841bb86ae34d2085c227006217742f484d109a632849708f55029a11a206ac0b102e60914676804d09b235a46608f311a06010c01880791f8a035402580b90bba15442f586e10dca1b240858cb5240e06ec15f82c51a6a349c3228d3f01663e5c18d8348821700c40eb404d82e609146768cc11e62340c021803100f23f1406a804b021634d402686e10dca1b240dd8cb503af32fc45b8ca28377012c1649206809b070c02681d6821705cc6618225048a33b46608f311a06070c021803100f23f1406a804b009a02e42f485eb015e34fc6508cb501e23da40eb8d6507821b846ac86cd08a2042a057c1a9015d04260f7810882e7031468940b19a864cdc6a19461016235a41068d03016208147f040b19ab205cc95d80b082e7350c26784d31932350c68580b1099e134c6a88d0b060235cc67e8173016204f417a81bb0d5a321464686a90d6a4b2469546ad9a92350a0ddc3011ae633f40b980b1027a00ac35686dd037602c2642c02b005a00a46438c8482e734040b992b69aa34b1c9654d49899e134c9634d2b9946060c6644cfd99fa350a643cc872582322265fc045197d3406020803f1a0132ee65d8d509a1735246a14cb9827634aa650c5470a9e106c06340b19a86336c65c8ca10162061caaa40b1806e151c2a784cf252255546bb841b016132f603c80810329328666d8d43197205fc0c5818919424aac03480c9008600dc2ee85470aa213542698d0b0382009c0d1819f21361a3c65e8d64997332e4649416f899e13440b74d498a9e35226bec2291ed135de26a84d3008601e401385e90bd6067c0cd80f09a17010c2f485eb0382052c0cf80f0994332848094cb99a861344685840b1ef232e20a5c14b0381352e20584b528c5052e0ae814a9a17350c6a580a11a15352e6a58d0a9ae717742ea86509a9f050cab7417385be05ca65dcd7308a632ea6a6c4290891352e1f691e5191935268908d0b899e134c1c44cfd899e4a4265ec0170bba17a42688f7908de2f0c5e0cbc1179d32e667e8d64996732f465c844f08a232ca65ccd4f08aa32e203dc04501ce01ea67ec40f1a99333e2ee85e9008a01242354cbf81be3f12656c1fb0951240635a92d280f71354269803100f5136e2b284da916f0a9407b481381764a32408c33313191fee0cf81c08fb300fc10686a8856f17ac2ea82b725a105be11385b50a4d052e0af8fc4812f0ccc4c24017812e005c198801706521f6446f4097812e264404b88111026005c19485510bd6480418e816f1201005e04b8017029607ec577414b812e005c40888130642559c54940178296133c45b8cad002a015400b87fb02063272656c8b703f632b44639576995b0c9468548b9995a32fc2768cb2916f22dc3ed85eb116e154445c831b199e0c844d34ccf83f622dc50048b98baa052c2f582b70a7e22e40c18675140122e60a585eb2a960c8498289a6916f025c26884d5040622dc1a48cfd03da352419081fb190122de2f590f109a2135404b8203029622dc67d8cfd069e06741b08cce916f025c26888b903da22dc9824d49836207b44d343378c2a162c19b935c99ff151c2a7841a99ef10b430b915e99e301a4035830699af335c6a643019ad20ef46ac414b899e052c2698389060233ae2a8875c99af35a42768d029943133c26984a3071132661f683888603025c0fd81d102960de40b984d1060222bc6408aef19fe2802457c5630be64be489a4301899e07ec457417389a21354945414b860217742ea8cd70c96052c960814b19ea06346af414b82e61a5c66b814b0bd6133c2ea8cf7057655cc6788c9919d632841528a7f1a171fe419092149933136464c4cf198f60c945394c9999e2110464c4cf782e61a5c04b84d11e96342c1228cf718322af44e88cff83da340a67bc54f0a7e100c6a18cff012e17ac1bd941319ed342e2a3853f060216ec0b94cff899e22be4578c7a99ef2ed41908b0299af191c0b983012829052e1808d7d0c8e33dc04b814b00d20c1c02f805919ae0c046bb8d4919fe0ab46854cff812e0c1c2a885eb0a7e3d4c952825299ef154429f8221044a093a0a5c3011a9235dc0b98cd709a2025c26a81ff0602342467f85510a7e1efc67b814b1a17329c2208c1f2ace550267fc09709a222e267bc53f0aa21efc2a3806d04ee4c6a66bc3011afa1a5c0b948b9902622e40f687da82e707ec18081730d3235f20b9c17303f600d42688cd719ee0c8445785051172559c0d84cf7899e13449b84cd7899e07ec66b92a90a9e) (ReplayFast.packedGroup 6 0x3f86008927690df00444374fdf80224c2a7e8c01125053f36008929e9f9300448184fc5802240327dfc011253905c600881709f6b00449124f9d80223ed27cbc01123b529d60088a749f1700448e34f57802242e27aac01121753d3e00890b49e6f00447e64f2580224232743c01120791dce00887729c4f00448144db180223fb26bbc0111fa11e8e00887a29ad300447ab4d6580223d52013c011004d01b6008806c8ee3163c3b84d5182f6401c0ce8d4ba3320d3a1f5c595069d022604483ea9a931984a464d438022179c14b8295046e45da6a0c1610686512a69fcfa31f92523a69ad36f087a0dcc20d4d2b899217ec13e87849a4714bc29a95290cd1344e21c84330761343e2c6860f096219e479b8a1e9a1b16640fe4d0b8ace4332446c65b223d081e2f6888c805b00b41034d038bf2550a3b8c60f0ee119be257866e9a0317d48854cff8bea41ea43cc55510f120ee2ae883a8f874cdc3e14cfd8cee352a671c0c919c5339e1ec92b499af17e4a864cc38aca4e1a660c4b3223932fe3018f4e904304b44104cb585120ad2655c34326e5328621a936699330a4ca0b4c938c0650ca463c60322a522f63019138916b180c91348ad8c0648d2452c19b24f521fe32d917290f3151487d48438afe350241dc57f201d20d62a194928ddb196c37648318ad245f21adce2706b520b619893568d43184435048298ac24c0a412c0110792089c81e482181ae03da40ec36f25c5001e09680d708aa001c95c480d83064662405d53921a91f060218049083a1f023fec5ff1fbd1fe62ff86748fe7418446247c18fe61f023fac37b1d9d1fce3db87b1096a3bc23f6c4531dd50ea67c0923d1fc5070e5ab8f850d25042e0e1810a806f004402483a91fda00da15cc60305711fae31d8631241d1c460648f4c8727145c84140a78816352ca3184ad12b1001e3608711014e001c1c947e581ae343a3e9c55d0abe2b8a3e2c221055a49a421147c3829a0f1424086410c6a19247bd82b1084610d48f745c58c3e194227ac62b08c908a600885df0c964bfc114912a856b180c15a444b802217842f6893126ce009a222c2db057a180ca8542bb8c060a3415d43ad833249ea0e3c44b0b8a111202ec24d04a2071c0f3405b802201b481882270c9901462b4851d23e100de1d492eb075a13d42104033a5460bba018c53d20c5004600887c510510046018803310860c840084033a1160142008c7c30062231c0288037229e00443e288bc80231f0c3e9826f0b42016c02e82790f86014483288ad00221f0c019803710fe3a046e48e8f0882190c74340118f86203402e80111efa1f4c01888c7276a22d428281ed1ca5014602d80510fd51f862b0825d04be53aca5587748fbb155c20147cf8c323fca028c03100a21f143fc40518f8600c41928051118d1f163e180518d2a01423e1c05b00ba4eb499482788f7f53f47c594208187030c6d8452b87a63e74a10403180b6017401887e4806b157419a858f201e3eec7f4403180624ca49d6856f04da1efc01a8237107500d6994852b0b1e00c40198011006a017419d831f0fea41941598f7d101a0bd431f861126ba22d2295c0310fa614ac56f88288a5700c43e987c30a561f3c2b587bf046e0c7c3e24031806214ae2d08828806314ac01980350fba180c7928031064220823eec3210ade1efc11b83250fc11eee2c988a480a315bc028452b90f200c63dd80310a560c8419287dd0ff914ae29590650fda1e548488f1520fa3fa42c794831ffa183c1908831104a407440e84b510591fb601b9061064a549c3f647bb8062202c83287f3064620d480287ba806300c4414c05b0fd701743f2c279275900c601883210f8a14ae11b856f0f7d00c6295867b0f4a1a7c87e832500621fac3f24031806e00c41ee88178ada100a3f5c603006600d41908f25102d1ebe0f687bc8a57324c1908333105214ac19287ea8a570ccc30885f50a5609ec13e921f0f5d20a630885f50fc220a413e852a992718442fa860306420ccc84588290a5609eca444c8d84fa1b72643d009190b3e14a604c7f8f521d5ca6e4adf8d2e498a55bc5810b492a167dd9362940f17cc86a48b7866644da3cbc3d121fd1b862e490088dbb132482446ad98fe43722f1c5f50abe442a28ac4730e7513de2af84f689f3188c8ea44f789621e5a266c3911f250eae03880bb0d7a4a321b5c5f921b50c763158603050e4f0a180c55f1fd5081602380450bda177c17941efa4d2040a0ebc21d078613dc29341bb877e0daa0b9c06b073a07f20acc0b3003e0074041808509f24fac1d5414b84324b0a085c4cd23d63432078c6150a2903562b2926e81873b442078eca801f013466d800f0316357a02fc44123d9003e0078c8d018602ec02680b9016217ac2ea8cdb196a324c6898d591e62340c06a8d2723c60b1402f814919460adc15c844119da0a8c503405f9ab232d42ee85470bd215442f581c10346066c6b284690d1e017c69a40d59e62340c6ac8cb50bba151c2f485510bd6053c67181c11a6a0bcc0cd82c91aca11a4347805f863a1144542832f002d003e64680c30176013405c85dd0bd6336c6498d1302a2010c798805f0782003c112903119c63da401a82f31ea5003e2ee85eb0baa017c2f184d1078242f42268c8d001e030c6898f311a0632d469382c5009a)) (q (ReplayFast.packedGroup 6 0x12bc4ad519588e250628becf09225126fe2c285830afe26fa8bbd177095e12cc529517794b612e452a514394de29942558a58a22717e42fe8a72a1ef52744a750d98bf21372822c61721ed25368228f80928b25144ac84ab1299251625984af128933f630e8cfca19312fc7774cfda8be192a5ebc61105992f0e1bc81c6925312d4894417582ea24d44b184b1129905d60ba84b5096624a25e0cbc3178124ae67e84af12552f065e08bd71895426e54581ed133d422e549827d144941ae1e894d49fcb140c9f84fb9911a1cfa73fc4331a91381630182fd0c9937ae1f3908a9b6f01841834da98ac216aa3b3c7671ef91dae2c2876a8ecf086c10e864c8e2b0f441bd923b234d1ba639083ee8a170dec86c91a6872b3f947be41f183f2112a005c4ed0a161d9c38a86e9072a002c0f84d8b96062d442f990c89a6b057c0c74d1f835e06cc0de8124990b32143494d1b84fe1b72688c4b3095e30a261ec50f294d275e25984b91891270662490c31741263611a92fa870f0dbc1c3496f844a0884126493d80120ad41458f7c9243035c96f49078636482c2f5829720c5236e25291428a6314cc29894ae901b036c0ad46bf899e18042f746bd891612bc8894669a00a4c7c306893d02da254c33488db0b1e1af44b6883312b91af62ff913312ba2484336c48b095e51f2334d0050c1a0cd446d4109895e122c33e8ffd0e864672052c57523e1002614382b4800b082400486bf014a000c00281088c0f05349674593867646aa2b5c61109161d0c25786590856121429985370d0254943d245178c021932245c48b095e1eac894879f0a2e164c7fd867d1ffa170c294858f0cd215aa2c9c4af0f5646822b5c9fd138640744ec4517895e1eac7fe87ab0f3e12bc29490a1232a19f2245d3290f5612bc894848b0cee48647fd867d1ffa1d3c307858f131a270408e89d68917161caa9429d89920a9414e938909c107e60dd8d17285e11920abc3d124b64352089c321121500de256803702261664891944124e2055c4828691064224ca0abc599288212ac08e8157151a252a0abc4ab0b32510408e92710642241a089c037095a044c2ce927103624a6c1908a8d12d9044e4979005289a06c4190869117cd00de01b84ab095e30f44b790050362047c31580ef063e29e2077c28705fa0bbc15a8083842e4f8201bd177095a12bc01b893501de17fc25784ad178624d404180ef200a2c5408f831f148a450c406919901fb06240d540858ad61a5c9334083895e12b449a80ef0c52031c04180b3019612b42578bc3126a401458a8867002e0c7c52286070af210dc21a8fb48107031c05184af095a24d40779005162a0cb41178017003e021404180fd17d609bc97e86f30e8e0c7c52293090af2094c5df8b6f275e07448d38be281fb197c2c9856b0ab103be8028093962a0c845f64037a2ee12bc25684ab03f2024c08e8b8d18821584a1387770e364f9c04683d104de16144a680ef07460e74314859b0a02196c01b851701f900de5c68c410ac2509c3bb871b27ce02341e88fd7129a005c32d80b90156044c06884210aa6155c1f2904302ae1a642ff85ef084e122c0aa9365035e06ac59982e502320c7c01b934b14b1055e6db812ba4ae01c435e4113815631042b094270eee09bc2c281131a3636a478d822f04be2ccc19f8e7e82271a642bc82510156155c21040fd84f23a3c7448d110d323c6c33694da812745dc2578017023a12ac0fc8c41129a03bc1d1839d0c52166c28082bf1eca339c1378d3500da09e409581130af63d7459980930d32197c7ad82350472410c01380fd063e2962049c57b07da25342cd85011a3e37ac7ad810f046a08e436780270d6a05747028157012602846c54d358c52145e0fb851b09f907e608e894d03f234d217dc1f70a2e51ba07ec2fb01fa3d9a69ac59b0a264c6a132c2390132057c84d41f983f2099220cc227043241aa132c56f24cd07e600b811d03f203bc1ce86290b3614042da85b320d610840fb80ab00da3d74599831f192629620fcc0ef073a18a42cd85010832144c83581f903ee36c408c815d210606aa077d4090a26047407794090b364c9410e95510c52140420e80ab0836154c6d8922d04ca14640364265988237e413786371d1d03be241841d023a166ca04932503d2140c0518d35083603bc2ab9365166608bc2898c4104de16141328fb90b510476314859b0a0252e40fc811d1eae0f94893411d8c52166c280811ca2ef12bc25589fb0c5245cc2cd850113b6237ca5c83a7023e07e4a4c8f5708dd45ce25684af138918269a28237051218242ba81e5274d457e2b4851d0b75454e32d9502a23f18bc88f514984420c1a89cc33328d544ae17e941aa23f3dc49bb511d894a442e2bc87f8a1f70c7c0d850db88564f5a866c3250642284285dc2c5236542e690982a50dca1b2441050b58c260e442c484b707a610b4393841080230044ab35091802255b2423c011108d4236008940ea1170044a03508380224cba83ec01125cd3b860088ee091870044461507b8022452208ec0110239419600895229e1700447855063802245da824c011287508f6008823ca08700449df4ff180223fc281ec011294940c6008940aa0530044a21501380224f32807c01126e9403600892749fe700449c24fed80224d427eac0111fa9) (ReplayFast.packedGroup 6 0x16ac0c481c10346398c74489e904b636ca249c2c50009001e2d08cc71c1a09e42d080071a1a191c2d540078c86124c323862f0d22001c0c781970952058c699816d198e38342d08cd50dc609e410d824d1b4a0d1a249c6430c8e1a44003818f032e12a424985a1198e383466a8661266e50bc052946d0b55001e2d08cc71c1a33543718111242605446a781c10782068c13c800706be35fa66ac2791b3132466488cd49a1b15ec7068cc70222100c13c8d809a0b356c36f44e9878a13a265bc3c506de47ba161c14705852d0e0e28d0c93d336541d58db286b70d6c75345ab9a0a16aa4eacd37196d26a64d489bd13aa27a485a89dc800f2d0c7458dc91b4e362474280071bcd36fe0d583469b4b46648fa8da39eee0bba6d0c21f23ea3ddc8ec4249848209242ac4d8d8a7e15441284d8786c616aa6c0c54322b50ebe1e083ae8737051c1cd4d7f84de36326b5c4c9099631d2690cdb1083d095e12b85a6943b09bc4c0832112ed01064df93ab0b4e1ddc34f87791f4e0104192831f1a41010602090cd140e28726b4c06b00b241940d18d189acf34dc9294d5b87760edc7654d45a85a169a69bc36106ae3a62175c0210392049431282ea84b309641d5403f807e0a8414f8dc49a53287419090569a4306c45988b4f21a62c4a020ca4314ee298c85a8a56807f38ec1528dcc8077010401f803b1b4900a6015802f0052360266ed29523ea337268acedf07663b4a65bce2506a6387201ec03d196d34161b083631ce116ae70a835f1c39031606285aa88db11b42d54cef813a01b266ec4d50bdd332e0b48026996f00fc01d8da08ff746ac5cd41a78192050c3fd4179a1923bda040c081034e05e264ac04323b5323e05c80c1008601b25e6c04700d92d0e74683bb1d012a4e70d83611cf1251634c86191a311b5e10f822505651b4e30183030ca103060608d870176368a060c0c1017a35fa367c61f1c091b066f08e031d92481c8d945aba39a369a2d4c21f044a0ae2294c5ab0a5216a22f3c58129ba2b0c5a145d3a01e0dda283c36306be388a176c13505d911b605f8da2875b01241df806c83ff07fc7a58f508737198490b8683241d0b7e0a282df02490c2e28391f2821b035c08642ed827204b46f142c9825e04f46df42c381ce0492091cd2102450976312828705d5086e2ba81738c023c9a03cc0791ae205cc6b384bf0c8e356a0b9cd2906c201e603c8cdc82b745dc8a1411182a24b3a06dc18704a1024e15091b080f3198c2a985491ace024c03c84b3095e044406d8143023e24ac95684208223359c33186610aa6152433291c717824a5c21089d30346417206dcd6700f212d425780930bca176c2a9854908de11a40a883c10222036c210865f0cc60c8432a40db878205442f380c901b60702088c6630bce154c2a486651612242421080db834603247d68d6908d901e60498d670cc619842f385db0aa6152433280db23d62cfc2568915162a047c20d842100f20e6c17682f301920c2a06dc093057e359c0b98d3700f22f3422682c3034206740d18cb71996325406d81110da61b040ad84ad24ae35840c58c8e82b705cc69b8d6700f20b0c0d08cb7179a113404982bf033a332c06d81110d9e1b5c0d18c9500ea056a03ccd670cc619842a985490842068c06489451a9e17942ed807882e7024c33085e70bb6154c2a485410ba60ca412e841b08420324164819f05da0bcc0a7821b1ad241f46b28173077e0e6c6ad8d6b038a351479391cb19de136461b42c99ace154c2a4825d0842032420d83290126198c33085e70bb625141cd82c905da0bcc185c14f1ad10b261d6830b199509766b3825d0587198c3308e4a84bb359c5e680930bb6179c19490870cc619842f28fad023e11b40a7846f08d2086c1e0907d1d0e032468a8c9504ba066e8b989e68127359c0498e531cb2066c665819f034634dc1858d671cee32dc33186610bca199454991eb05920b0ca638d0522ae34a273bc6630cca12bc19d8a87067a266a19dc3390676262a72ccd670aa615242108093812612b425a86610cc62b4c3328b3f06560d2469b40939ace198c332865f0126195425783211611024e33086650cbe024a729cd670cc619842f285db0aa615244a28e5908d205449568e529cb3050c9568d670cc619842a985491ca710844958e4b814e24d2710c53f0a9e100a70cce2106be3862108c603055617ba104c2111c96084c1048e589c970844725820d1ced084610582150422394a937c5b51bf1081e14b8206a4d310ac35e400584b600128dbc1a3236d2dae5b58b7b173e50845ca4007881e001a92dc6911e89491e2ce9530a47b1974117858526c2509a3b5c22f0ed514c62989476a4770d841664bab8b122eaa876c42d21da54122d1c5610eae1c7c1f794ef0b4548d630184d10c5248ca3ccd4e50f3148b626785750ab1459e8b3867aa44f196c1e885a70eee3f5ca708f1aa44b183c259867c800f02ec003521f895210f49b7818d06de100a8f9c02b23e5485622980d701f1484e0a88480927b431410e893c8d2711cc34984b31e1107fe0e681fe9b1b36ac1d58d8ca40f380c1648e6ea3e309fc1428a0ea3db2f0475f4ac38c2218343078ac2a3d72ccc2558b3ea3b7032c03651c7928a43dc4b151ab8a0a2e728d0c45f05dd06ee0dd841a9a9b10a49e28d4ca33b))) (q (q (ReplayFast.packedGroup 6 0x1d0c215866d20be2e2ca228bca861b3bcc34c830d183e41562398ef8861b10b418f832f0c1e122c35e874302aa0c343b790dd032614cca3b9055014228da82ac0a116fa17e49918ba69b1751144d28b13066a0f4c2458743091934162558d049653270450bc321064a3bcc34c8a17164e2cfc50c84b30c1e4c8c59b85f30ac645d41ab83530666387c17e8a86942f0c847798699064a285c59991eb144a10b49918b511b1617cc2b1944524b22c5250bc3251652285c9918b2b226a1e5478a8109066a2662594c32524be45ec2f98b2926462c72594d17b1429270682a89c116522d245a38b3522f62c6a4e0c32118623124637842d0c1e0cbca35867d17ba1e94a228fd713814156870832120a9438694b8b489fdf15bc7f7480daa122032554caa909762b22869c0b106f20102298c4af085614c2864cb45065e31b285fcee71e0613b47374d55879216ea1d9c0b107760ecc6aa48a190e622841bd884ea17754544fb85330f4a3ff284bc42b295942361908b20a117047c1a45087a03a06c2842c27504ee01b282ec32f1d9141663a19478a0af0d0ca27504982c6148281ec31f14c140d6197833511a140a63068f2ea027184489c49e1866619ec7f489e09f7718549e34f3d8a3a425a79ac6590c1a43e480a4b9397260dec6264f17a10a190c76fc56d28e93b2e181806c9d3310ac82c94209d2b0e8471d4e8d9e2a1e32740c11f244139e6288821a9cef130c351848a9ce30ccc2b54e49865e0cd44d148138b1a3cd2202ce490809024604891e9102534ce0218d329cc70f7c0594e4987b64eea353c55f0d4d26f60cd89bc8a8315042a9840287d33c7c79683e90165322e2568c8a926b0f64487492b82d640f2151ce4905463782053c0a728c624ac49a4d438bd6350a161d1570585081e14782069cb347c48454e53895e5272086c12d0219392e1f09246859304d41644e3b8b2e438270ec1432af51486aad908c805714840154b43842e2d0a650c3e11941386e2c291609c2b189c8244e058c06404a6f3c57b205121be2ab886e9bc712bc306912c9bbb1074406842100923f7a6e8d1912a1523d6198832d11e937360f982ee9a53157c67f49bb8c3a26ec3268521103a34a26e3d12525ae11ba6bfc2351ead34a6948846e937718742eb8f1708dd203620e90750a9e151c210419b833612d425789ba80eb01d440643599d5e3a541ac8ec69a0b344462f47518ea213724dfcd830122367a4dcc335065e264a482d03523a255ac63246df9f663eec55b46739d520d847184633869a4a041a742c3a18a080c14582b48413374414f8dc683c704d46e841a59462141451940a587ca4bd2015c1e30149001e0038f990b42378c0038dcd0056031c89183af000e386a015c5a11bc600ac0d2800721be06346cc41a58056001ca268141034a031c0c381810355069600390df137214f43398d051372152c24d8d74818b0f24240402b800e3e646f38007018e448c1d78e15000e379c6bf89050586186486f85471c0a17fc30185f1028e485c33080e901d61afc89183af068600ac13689bf018e206c01d8d290ef500ee589831f148500ae0038d7f1bce031c89183af028e2414161921700425134101803b0c32437c2a38e050c82198431981a500463cf46ee80c51c66082401581350d361b7a482cde703160692161d0bf22b20b0ca5141a59bce35fc0a380072246198430c91711f32437c0639217034a0ebc29e854d0a8e03a490786730636180c0c881a1120935fe0038f991bce031c89183af1afe386e7cc8e1590361a6c496481b90363bda6bfcde7014235fa275c1dd09d535fe0038de71c3a386c6bf8e149c37001c6f38e1b1c3b3e640634e1b800e35fc0d5816329f6001c6ba4d7f9bce062c003917121be06742a5849b1afd38566f38185035534160b18d049c0b19840a3920f242d37a65f383d318ad379e6e685a11bc747fc8d24dcd800e366486f4dcb84f2087c0184905920a36ce76d8ef1081e36ca482c8e7120a0c8c4994da7881e369a043c5ef0626021a155c2ab044647d26e4cfcd1ea137160a984809a2b4d3421e4d05aa3e35d236fc6df1a0a34526cac36f087936360c593829b134afc7e6446d8af60942062c0c508d9124e7448493017e36ca002c0bf000935fe003925b1aeb12a47794a9386c23aba283c5071525124e2498e889ad3033c02d4d5b84de4bf269bccc7286934ce065805a9a1b146c0364cf7a1ea107266ac4c90be644d432d8cf6943b0f8c1ec84a8892737d47538e631b6604c424941a5834a34ca3eec5450fb9022e1ef808a808314fc2a783fe800f001c0508040935308d43d1439b9f9a3d9a0a0c0df028104461908a148083001c2d086471c1a01040c389a88083001c323862f0d221684321863902221984342839b0436010470689a99f3e16aa020d3991c1a331c2d08471242650d46a79107031635a4a1183451f3e080402088c326963a241378a1d064a0c7c4d2404180820a6466a826f13523bc266acde91b9639cc85d8e4e80830104175c35f1d4d044670685a10dc63e7c98b8d671c1a1b8c5a18d19018e151c663866102220544a1a817d0366483c09282eb23324a521cdd42f09d2479a003c5a1198e383413c85a1198e383466a86e3000e053483e8643286218e431786470cc23634126839b223e0aac0ed8d751e96) (ReplayFast.packedGroup 6 0x325c0888a4e80030ee4058802f009a328c6648ced01b203dc36486c50dca00041078d26800300043544c9f831a327a23dccdf193e11ea66fcd5f031a11ea2a7c3631a3911ee6af92bd08f602c41bc854f099e14fc26a84d3030a100c4508fbf195911ee95e847a99a74b4c664447b88f615442f5831b031e09147a881fb28c93316122818e88f74af46b7854f0bd215442f5831b093e40cc23d8691200212a2444c0b1099e212c434837b111132e60d587b2995f0d846964c9fa58233d2357c2251f3d11ee357847a827704ec65c8cde877302c41dc8d5888f7005c1a4809708f5325e0588379192d11ee0588d39193e11ec6624ca98446540209fc223056904ee09f813d19a504c60ed823f20c504be0978cd3026232a2097c12f027632ba4f7c9b9136e0cb458149dd9b3209346c08faf03cd004e00e8013003608e48314385843a0e123bec62b05dd08a630e84671d9a11a40248cfd0451066e12d819a8ca71df46b28652937b403c94443938b1e099a0f1c1e31ef9080e2a2907083c70e4c101419b937a066c4ee84bb13dd04de09b813b03c504de70f81371b853bb688293c904053b4e76f856d25e23de2176c56d0b76100a164c2c905d92d4e0138f5716a53b3e23380491f153b362e885d708d13706948802b075936f67748dd908823b3a230c46120e90bb61768dc1026636f21ddced31dda0eec76650b39ef2398c20180652165398ea238e6308053b4e1dc83bd1da549e61229278a4f711fc23e806ca4f354fc0e7504d86fe45ba686c3330c22413492245198a32343293bc64521c6354a6dbc1fb1b6d025e1978096a4eb119c84f84690786488a6dbc2370af236646c08558928b018c6db405d8af60172346c9450d193e7630a858b1f3949c61a48ec88d5b12ac3564e8d898a1d2c3a48fd71d19133630984cc9a8b3514262445b8bda109c1c886130e6a3e9c22d4fb99f7241a2932c6010a3e0e0210dc6010a3e086c1e286508ea315743a852598402263292bc9e718b207b456952538eae2ada408c3351021491e05192fc95d3184c30b8ae89fc3132c13e81ed05ee0cc4974498b866a0ccc4c54f9d83da0cc413e82f726b5323630b8c8c82ef05dc7ce8fe0a287183c25c9142a4670f4c1e88af09e6b132c79a5217a99a291a903d53f044e4ed2828d04720a10e762cd839d0a324c82075c0eb26dd01fe30d851b00fd356e117832d1ab506ee9c081baa3e7166c30d8e1aa3e305149084097866a025a8f4c50302e5479e3ab94eaa3b74ebc8a7801f004a0db43d1515b8a22456c88a51d986f239e28e8c50304353c4e0f28f12a39b17d42f98b1c9be7184c8fe93d9244111463bc937c889f11442278df2a39753dc7ca8e3a88b7116c7d151b18af6090c20151ab8b364de28d2c5e10c9d41ee83d906106fe009a8bbc9cb16ea2c3c5dc51738a064362806c17724f240328b0c5f901a9456e886821a94cf17dc2f98a66a2b30bdc13e8331272944b630b82850f0d39d625b8bda9c3306bc15e81aa83ef39d470c41718bd217740b841cd839a1d9a0b8c5eb02e2503203fc1f700fd434e2a1854b0b6d15262a485530841428e2f0864ca123175c2ef864c9e4330bc5ed8b4515b227ac3528c669c433c84a714dc185920bb46e0400b841a002a47ac0b106f23882467c8f511a20cac46742e984420ba2753cdd905423a9a73dd12d06420c944714e17a75239ec1ab8e1682f305e471945bb8a86152c2dd4d3d8a2634f27f7c29124c137362ef85ed1b993bee30f86749ceb0d8c1b08e749dab1fe434c4e9b9b324c6a74bc5450a9a16ea36ac0d90daa4f6a723ca4f08e6295a071d3cb01c649f2389c3631d2d01d603a92650e2534161ab83611d3526a633183e313523fba0ecc1d9039d33367ea8f6698ff09ec7b344eb8aea13aa1c4c38b071201ac66644d99daa3bec26c8e4694974a5c8f545c1885a0f4c2e046378c6e18b42f74a1798fe44a24e0cac30cf119d63019232861b2b142398aba810f17d42f985f714950046043801121220c3404385d50a7e19d44e0430d810e004404390d3010e175429f86752122285c68284d1002e428c670830d06ae2cf45809481164542468488086a28716047e751398bfe464268dc65d1a350dd62c094b0810f442c0438374a25b244c18f88f0a0f707740284ecb860a3b2a7e9d3f1056938be2eb85df0c9518ce7178ef1097e3ba2109c8470c95013e109804e810f021c83d8fd3010e198c46182351652058c0c981910936152c3198f7f28b143860b1849a9fa70d3471783571d7938d611a80269b474fc430f93ff1b45389e16b85c49653198c7e946338ade44bc0ed90c123064d240d74087810e0dd634c8ef2811337e487740878ade2ca411b8e270cca44b45e08e351e020d5c1b183611d8a3a4c75685af0c7618c47ae90e10c6602241ba8086a1c32f0471a83631d2609dc13a83611d5a08dc7cd81612a9243840c8512d965215bc3328237120e05848e38ef0a20f15bc6a190f0a1f33f6492f4e27965208dc050875d032e064c0b09353224221bc71381dd038a504c3e2861f05dd43866788f68a0ab11cc7754d8ba1ba34463a1848a96532ca46888b3d166210b44e08b5d1a0a362c58083d121fe163c4d24d8ba8aa362a688c9c116520c34682cd111a0a310a186c30d18524154600430d861a310c197848b17ee)) (q (ReplayFast.packedGroup 6 0x212c376934715e9212e515884b064a2e2a425ca2b170624644258af516c22e34376c6ed1a71212e4258f0b200a2e0454c89ad16c20cc45c6856b16e12e165b08b8b064a28ac3338d59284a24625b0c6911a911bb61848d59135a1bb49948b888ddb1bb45c68691000e461418f8a2a8ddb2e0c137861f065a08bc18f8a2b050e0bf4a4890e917022e1408484c90aba00d43d486ed170e386c2cd8b609ab32bd41908b8a9a932e0c34d90071711350e34894cc9a732a645b8833906422e2c2ff8d39145615ac6a14d3986422e2c2ff8d391a87236c5c04d39a03217e45c2916b1e2626b42819167170d34be2558b989a5b0a1c8c286cf20f20312693c1db1935347662a874321b934262398c8a99770a2c65d4cd3a402334a683c5af0a9d33be842856f046e4d04128822319dd334e04b8cd299fb08e471a4cfba366378267ad28f083a166c58f4cf3864a23ca266cfa1099933b62fa85f3181d33ae8fe8ce58106460a670c08305dd0446192811099bf15bc2db4c978c22163c64b4cdb864a28b2669c9910656269a667cec31d6e11046ea4cc982e2504a566c61115991db655d8b230656196c5be8abb139e2c8c60b83d10ac209bc3b64cbb83b60ad229fc4b90a7d32de23381a9083932ce1908b3a97df2724a018bee995f4d8c5434cad86422cfa653c6010a2215d488748b78bea22da652c2952825328e1908a8e8ecb0c843b24c9f86422c62488c321122132767c087430f5644a264dc61d1eae1aa237bc5810ded325e19e94be992347644fa4c898ac215946074c558996162c29d4bdf93ca09bc62d4b4b97d209bc4e14b29899608bc7c74013897624ca000c001002504c6000813088c300042304ae9800247c24d4c001236124ae00089a885c70004171421180020842490c0011df518de000863684930004124490780022ca233ac0010ce923d6000927c81c7000407148bd800244e245cc0011ba10b9e00082e6915b000490842438002090a091c001024522260008e7e8fe3000488f4445800211123f5c0010fd51fbe000946c85af000416b47e98002352218ec00106391f9e0008ee08fbf00049e1473d8002542a05ac00101691cde00090628dd700047db46e580022f7a364c00121811b16000930e8d53000445e407d800201f2076c00101d90abe00082ae85bb000416e42b180020ac2327c0011ef517be000920e8bd700048d645e9800222b22eec001232117560008f708ab300047ae455180023d822a7c0010ab1151e00085ee8a8b12ec8348c5528a114fe2c7842b1ffa1ea43d287571fae121429694268a1712ec5a5906886770cec543867b133513567c2912889a715142a685b689a3476ca4a44cfa2d6079432282b288f7007c01283e70f450ee64a584b912ad00ce0108032876f17dc2f98a30876b4d1404443b3a5ca1cb215cc0011c4d0ade2208ed0853b158436f42158bb24692107c3c3205908365618fb083c73dd40f1420b9eea3bb20fdc063240d04ae2f6892a817702ec095402d8b0a00b200bc47d002d05c62b78d4282df183c574413b8bae32da09bc73d0dd64022097cd891ecd03be30f8da481cb158491340db81ca487a058c5fb053902be332890680f7187c077404d8c261cda020c26d1b0d00e625b90ec805f0ed490a402d865a3e2200bcecd19f9003e2fc850a80170edc0054001802e003c02c80010bba17a44989212802f005c0078049008a0004667818b11ea32cc444401781620de4020800f008a01246678cbb1111003e6af8001001e17ac0c4818b11ea005c01780010a7e175432391d70ce205c4254400f8bba1754016864f1ae6003c29f8d73000215442f580391ece4acc12740398aa214fc06d402f9ece1f9a016cd5f0002053c2ea818b11ea005c81281711959005e29f80010aa23ef2007c16f0b6a47fa000c20f027617ac02682b5048a00046b78643002e011c09b8049076602c40178039008a003c09786a90d8a00b466d807b030632ba03dc0b1005e003c09786a90d6a334c1b08c88809b083c09d80011ade190c00b8047026e01241d980b1005e00e4022800f025e1aa436291cf005b1fa40248047008a17ac26784d1056e0ae464e87df0fde1fc405788b91a5e24846534017802e04ec0264017800200b409d820f0bd6060c0c6807b056a22d410f8f4f1e62032c93d80d9002d04de09b8215041a33ea09bcd2f0416342200bc20f0aa217ac18d92c3041e04ec8f18d6f0d2a0d241dc801680f700b40c687e6805b04ec10782b7193a00046b7864301620de42a8853f09a2135496681fb0322065c03d8ca519e604dc683800f005907ee0fd813b041e0adc67541fb83f612a42f585d50bd2177426a84d31f7e50321dcc097192104ee00086471af6327c10785eb08f63d441228197041e17ac23d8f51048a23d429f85d50002191c338820f0bd611ec7a8824502760ee46e2413b80b204ea23dc20f25a233d400086490c8e151c29f85b70d5e083e000820f0c8e326a1dcc4a9262a04ea107c54f19c904ee26a84d309523efc0c740d99efe05048cf91fc800311ec02680d90306000206ccd5f08f635cc2f58f67256600040c28cf48003000423d804d995e3382000c47b000201340c68d730baa177432785b5254e089c3f380ff25863d3a026c47b1935000623d8d730bd63d9c9598c9d0aa20c6c09d81fb0002) (q (ReplayFast.packedGroup 6 0x496c4b140e78226043c2ff80e712160cbc2c08fb10f52236c2ad91332326253c48e8c9d1ca64f3c18f895b11da1874094d14f22d60f1c321923e8227043c09489630c1a2574042895f0c2223e43078947022617fc46d855b2266253c48e8c9d023a518a094d25b021d044e46b80e7065a242a087c9610226039e087925b01ce401c4af410f8ab61edc4b181c512be04a478585ff129e44cc48e9143128e28ac08787410e861d5c3d5936311f2235c5879483125a047433441c59456258c0b6894f02d2055499489610ab61edc8bd8b55128e247419288ed046e349c3ae40e792c216840e2832501ce23b20e2c325226223b2094c5a10cee1a6409488f912c2157c2ad85f529821e743ab88d726fa140c3678ab28253258c4b088b70ab5043e0aa816d271a253a073c23712be0ca44b087b70c064fe49f2860902aa05a42ad894f16aa24748018de70eba349c46b89470ee2258c34286190b32001c8ff90810c95037e0739150818305349a9916d01be3dfc7b6845f0ce902564c593fa80d315bc000402986fe007411b920b02c221bc2bd8af50aa202847e286eb080208ec80180291c3a065c25383cd0652055403480a715660254475832512ad02562448743091633cc4ba4069868204840948df90d2a3f1a014c37f046e482c0b0857b08021d740ee9003014200a40cb840500d24092014c37f2416058411b875d038a3f1457a86eb080207740e484a700522acc16582370eba400c10f8b1a805302842bd837f2416058400e9003263205fc060823710de2bd42a883f9094e3f1437584010eba07140e48025156600a437581790cca19240a986350c8213f487785470d1210f422e80a7103642fc49740298c8e0b240148341200e0222014d003014200a41f6886f0cca1a6405385b511ea504c1dd843d057e11340878095137e36146c8805f1b35043e35b86b50da2043c6f287d91c012c6e077941285970d04165894111cf0c9447442cb91ce23fc49988f112ae259c17b827d095a13246f68e5705963ee2473d007064a23ac4778d2911cd100690582370eba0774050818319f2100257ac54b06fe482c0b09003046e1d740ee8025043e0284890916f094e05fc674937f04f216bc0bc8ab3a8a625821bfc37f10df0a5c0b290f086ff028411b91dd10de3ebc3ae9003043e15ec55990f10bc20a3c1bf85af1e792ace050823723ba21bc7d7816502d24134013437f90de37e413c810301a249fc0c7837f1995234e19488d290a71844a6b43a990a6220c44f83a911612a660618ddb08823baa524c14f21dd19c622e84330836150c1ec86711ae9272e816849889e3162c0f684f09273011485542b9a7e20ae48794919a30a1b3c654918290e708ac8634871a5ae371c23e846690db0fb41bc92d720de0fba2adc919163607ac6069423127107ae48c8b1b10e607ac5fd8f0b0ab507ae0f5855b98162bd499941eb92322c6c49c8af514922a644e5858f0ab621b443890051566184419e86810f521e9c3d286fb1fae51ec5ba83d10f7a430c24481eb0b9610bc21891530462003257ac93912324d1c58d4a9995322fec25c84bb17e22ee449c8919163640145598161139619ec3d386fb2416521460387af268a292254cc93912322c6c4398176945743c47918f28935b3b54a7d4919935a2acc4d88c0d1232302418f8a490ab64d8c3d486f50eae272c016937d064207a40f685031816301c98491ab22ed26c618f8a491a864cc24d6c91918120c7c5248287127226b428189b1068a0bf49ff8fad000d26c64d68503063e292448c8c090cba156c60685810d9e1a644d88c050992141460389cb045e4c24a488b7517f60f4479d8f1b17e21ddc08e9176936326b4281831f22d629224d6c939063e292414382fd135a0d14a1c8d2d0d224cc24d6cc0d063e292417e8919181226b413789ca935f47e42bc92dc935b0c7c5248287056a074448c8c09065e156c55b86df0ef2170c3a384dd21d230124c3c6cf23324614291921c92330c8418f8a4915be302a428c61d0fbd212e2b093bc8f1f06bc84581aa8a7f10cc6f58f1e86bb12d4a1087431d1a0d74245453786720a1426485f90f0e1e9c7d9437586ea14fc29b947f153914de1ba86ed0c1e21444258fb30f4a3f5c2c0853f046e1e3c29b9347268a05545c78b7521ee45fa29bc60f0cb22dd42148a2f2a4a14dc87f8b8e86eb15e448c853f0dda214442583750d26245a1bac5810dda43fc1e68559200a160487f853706ea0554203860f1f661e9c37d854d2a920c6c13d89870b361a4c4d58a9714521ebc5bc4987944e22345af49198a7e4e6c37688510d262dca428c53f10961bb499488511e1626b229fc919130e14fca48932910961bb44d6c60f172a12e433e87ab0d462dec7a18b9e8a7f24644c3884b0dda183c7d987a90dea26b4281853f292245ac5b98b77080e14145af8b79235607a401689aa8a7f261c42586ed135e52445c7853f136126be34986ec935b1bb44258919130e5334a4886770c1e3ecc3d487570b0226b49be852d0aba43fc5c88b73171e44ac8b5913f08e60d2432286431a0926b63078fb30f4a3f5c4d889ab135e44fc3b7852d06c61b7a4c3c31f0dda4ca451a8a290d2628ba48cc6ed26522bcc57c869315fd234e0aa9268909719dc199833513de234c80289868ddb24645c18b85171a) (ReplayFast.packedGroup 6 0x20fc33088b50ef6140c28d893d271610247f38b01074615ec67e85ea8ef718648c780070ca116a654882f70532269413785850652102c2d4877b07b22c042b094df0eee1c6c9f3808d017636043b08089043e4b0c6d5477b84fa153c916857b169e2c0426485fb204241140d89127166116a6548827d134a09bc11582351f3a06c4a4286ff16622d3c30b842d099215742fd84a19c361ac20efc7cf03be09842af83252a361e745ab8a14888f0f642bd854e84c30c944bb41df9f3216a479f855f0c321a343e7929b0b3a111c0ef882324361e743ab882883bf180c7cc86190cc2190c32384a104c2077c011801b073717541cd4261a2d647320efcf990c86463c0d884a10c8e09bc2c286030c320ca494d859d0cc253043bd879d0a0a1bd47258ddd014606a4056826116a63f3484d81df0569111e226855f0cae102c4c28997133617d490d842b0f361cbc3e384710c86191c223936d01e631fc8b247c78abe265c90d879d0eae17d43e3844d0c06102c43f88891326339c45b857f0ef6140c2828651133e499476548b78f8e113420581b126da0e9c28c811508cd2226a6f8da90afe4f5243fc55f132e486c3ce871f0f8e09b443f899310da4c348a7899e90ff53c480081db047229d22d4c7f70abe18643e7859d000e208c90d879d0eae20a44cc855f24361e6c39785f527d20de42ce86610b5209b48a7899f21ca264c1ec89a929e116a63cd872f237203cc21484732536261430b879d0eae1674444899319ce51244cd84ab10fe3a4413d85a904f12226a6f90e50afe267c27381b09053157ca1348238abe265c2c2826f10462bcca6f8d0b0eee473438d886d229d208e411860319ce20a428186511d960e7493281b10a0a2c72414c8230ef63f448e647f78f9e1fdc4ce855b0bea157ca8e94c08fef1f3c5a347d989e612ac59d47d7895603923e7c59d0f9d1ede7ca8934817b32ac22e944902c614843db80bd112230fc5fb86ed13b213442c2826f229e537c61a87770eea0dec38d86ef07e202ec6ad47b78a4232ac5988b2316022c4c5ac89a50ac21674a1387790eee1cbc38d90e510da453c5a742cf97d24a6c57540bd8cba058c3db8cab2892117405e87d7139e270c4da847b08e64a6c9d7898f13e60a1430b93c6817b113419680bd0fb211cc1678be9155a001c1a28eba859f32ac22e944925362684167843909924ebc57147d9977a4a6c55d40bd995611740b187b72892120c15f87f713420b3c21c84c9017a4ebc60840bd8992185c142865d08e61f6413780bd275e2e9a3fbcbe9177a2db45568b4b08e6185c05e42cf82c651242ce89a10bbe10e41678aa515d62aec2b093af284e2b8c3bc872f21c90b3e19687b709060b3c60d8b7d0b0a09bca6f87e38eea1bbc8e180a3251d0b3e30b82850cba11cc3ec826f059d1f665d893c7275e31da167c285065a08bc32e80bd275e4eac5d385f9105a1ac470d8bac817b1614142832d045e537c3bc87770eea1dfc37d87010dde1a8c18891c3098e02f41b08075059d1ede213842923c22ef23b8c5fd1f5111761fc9464880314143a843f9878e0fe420087710cba0c7c7228a370ac211745278981045e509c3bb87750e361bbc6ad80a30f6e00eca7e9303079e4f0453883791cf229da3dbc59d251d1aee1878f1a88030fe418f9007080100062b78663000224aa22ec45d0d751e361f181630f451dc618f8a7a8d770f1c698803b096a1aec34c8ef68d770fe418f84008ad347d431b445d88ba268473d445d88ba15a473d445d88660f1c69883f90d76117401d46bb887610e4219939919fa0f1c1fc89070d3239ec35d90411d811aee21d843908664e6467e8907198e383467a82790346174635d8e8e8ad310ec2198439078e0fe40b18d3108ba00ec9e887ff208233f448386991d8205e40df81a303164c74867825088bb0c7c2b443f99cf60f1c41f8a230cc6058ca3283f907c647847968b23265a11ec213843b16622c0467e8473120e2d643498b5d0b3a4a6c003922d152206ec5a7827d0c2e0dec6a393c687f30f1ca3281631626391458083f916ba2c8c803883f16b21a6c4d28b0f0eee1dfc38d86a329fa20a450f8b4f06f22cc42ba860109d63c9c3218f1f111220d407484f887f32c8c25a858d079e343c59883f920a63fea1fcc4330f521eac39486a3082213041c684711b9e11942e88850878f0c9419083f92802519422e83c71426097c2fa811087f31dc48668321064a28544bb85f51a160fe23b8d4491cf50fe68038a20878f0c841928a150bea0fe41e38e7b28924334685897687f30c8419287e307f11b862c190a684bf159c2c68657096a43543ce87950e3e1ca478a8be5214e3fec33c83ab04be171ca5546b5a80255d22a8d40114fd10062a884010dc2288c5218a7f20821634a3284b50d691b862a88401064250045098977066a51942c68567096a465c7fe87210f4a4c0c34f837921aa41848e646b59ffa1ea43d587290d46429c73d80a302c653142628e47036a1e3a2b4ca571a1e293a2a8c45d1c8a28da22ece45219910168668a3688030fe43fb83210fc50fe6331856f000224ac0b18e7a878f1d9453d437f8ad23cf2165c32f0cd908ee21583d12211072625787410f521b8424241c5819a0702089c7410f521e32087cca723e9039e08780e72652257a073c10f01ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdea1388cc81c3064c0708196861b189c2cd8501231e0f247f3821d061a531c0a3806d023a18f420d93550aa61cf2186d18f0b36190c2eb8670859f0f4468e426b8b66153a100c5a1017907ee80380bd951a02f20efd3b1229d02f63e7929b035207ec65181fb03521f3c84687cf035202f42ce8f3f03f632cc0ef91350f3610ac2f990b10c464a6c3308321106e4c3457f83d919ce07d40d8916504f6457428d86030a8d077e0fd87cf017a3cfc85881a92536077c2ce8fc70c460c845908b4d15fe17d421584e721fa06c43cd91a9025228820efc1fb03521f3c0ef83211345077e2ce8ce707b207ec3e780bd1e7e42c496283290c4606a494d866103ea1ffc3bd8ced169a303c6388285045e10ac0ef41fb8f9e167405e8fc71e7e42c496283290c4606a494d840b0cc227f45ac88c1059e306c62d822f050a10ac0fd8c7709ce31f4265861503da556453d877b025107ee60d8c5b08560ca426b85f903f60f649c084a90fea2ec20fdc9fd03be31f40fa83a7015610920efc58b0c2a07b485b9165071a1bcc13540bd83521f3c94d859d081619843ff80bd0c420e7427381df16b20b3c61f8c1b18d631dc32e82850c2e10a423993c717620f64673831f0bd6111c1cd8a7a83bf4a6c05e84e703521f3c1908a8f165e2c845a28b4d0c2e1f64239952722221e6c57f873507b23e4c1c6890e817b1a3419481a90f9e4a6c20581df13fa2d641678c3f18fa306c635865d1872132c0f6842908e63e64aac8a7b058602f462d84ab1cd2191c6638e0d03f5077e346832903521f3c94d83210cae2a3c4d18b2f03622c845a28c390fb211cc21481ed0bea3f8451086191f32077c3238cc71c1a08040fdc2791cae0d7c72841df8c0607b47348451218a455c13d82b4835306a419081de8353077c0d4800707ca1a6c34683290d0607ec30084a1061a0cdc18f87ff253614bc2738fd114ed14be1f2840b017a077c0d480070d361a34194868303f61804250830d066e09bc11785852536139c297433784de10249fe83368a5f315c5d687d718750c360ef81a907ca1284137822f0b0a07ec3008007253616742058661158a02f456884ab01ca2a941ec84e7061a3a443db87ef229912861f281a913b24a6c0fd869b0c021ffc003859d081602f44f284ab139e139c2398ef9005612a43db8ce724ca15cc13c90830c8a07da1f2c9ed03f6077c94d832d15b60c7c2738a6d18d24edc20441fb8352077c32e929b0b3a1864371832903f62b6c4f68c6318621f1c4d88285045e09bc264855d0c2e10a42fc84a083f706a40ef865d0b3a102c33080bd0fa60a140fd89d9139e27cc30b91d308e617e426493c70d5626d439683d927d202842bd83790fba153a0fdc40b017a06a4003859d04de07ec61a8c51182211cc2558ef91d221db425441fb8fa60f9430181df045e0a1420580bd0b3a18643ff81a9000e197494d86610992157426c81fb0f0a30a461d8717073a1bb46738ecb0ca214bc6fc85188f0b136430b91d30f0907ee3e984d90aba13240ef840b017a167430c87ff2536198460b8c010e2e07ec5be47858aba1324137859d0dc60ca430c84730bf24f1c3c286b10de2386c97e8bad01462da23e9c40b017a06a400381df253616745628ae3131e4e843e9830d15a2132425587171d222a943b6cdf907b2339c050857b126a370420143e583be08bc20580bd0b3a18643ff929b0cc20c7c5388a6309921574416871714ee28dc0fdcce70a5e06ee0fd827883530f942ce862303be4a6c33087ff03760f6467381f503520e842bd851b0a9e08e437f831f130229dc50684d914e11bfe3018fcd0a8d17ae2bd82350a9d16a62bd80a1288d06a62ce81bb07b21ffc96286230cc24d3c0d4851b08dd07d6a428fe7074e0e740fa8bcd022a423a0ddc59d1f8e0f9496283291e7e077c3e7929b037616a48c78643196d16a69d590a90b5217ac37f89f9136a27cc2bf95688dff08bc2c2923d0b4e0f343ba84250dde491a0ddc59d1e7e12a41f281bb258a0ca40ef87cf25360e9c2d485eb0dfe1db41178c5715a2210c62847c795b627b463484d918c51db685493ab0dfe08bc38b8aa5174e210c5d646ff936a1fd44f945eb97be09bc4fc89b513e60f4428291608b531db460043e58ffe19842ce929b0f9e188c7e38f3f0f8e16a401582010dfe077c3bd84a9025217ac3fb83e513c917ae18f8a7687cb1dec2d4802b0402180414284cb0c2a1fdc4da8561104617ac93d8ff3245a26041f2888d14ea1c7443684ea904702ac04e89e88fef09bc0f683371c9e0d8413c80d11c211f1e2d4888118021dec3b646ff8b3a4a6c3e386ff15cd1f1e0ef929b131e167479f8ad10c461984265880f0ef62a942b087168ef70f6467385eb24591c5e1e8923c8bd700ac11c823524f629d22d4c3a7222914be050839d2002093411a9287073740dc765839a8a3715ec2a782391afd13c6145934b03b60ad41618645231d11469ca93fd01e10e6e3018239073633f2204c61504de405c2788fa70a5e11420efc6190fee1a343e7929b0b3a102c33081df152220fc4d2826f017a42c459e85a9144610240d884d9169e45ac8a78fd10a3e4bb226cd3350e2e20ea204cb231f32167437f8b4f0812191c322918f235650c459890c5252212ac23984d88813167437f8b4f073a2c8c30189a50b0a) (ReplayFast.packedGroup 6 0x2c3c9258bff071a55123f6c9c9200a19ec55847e787061cda186c3a70619048e0a381228dff163ca8c4015802a1bfa28dc0150a35000600a80008f1b00543c64029802a00a229fc0150a7d1f6e00a8cfc8faf005464d47d3802a33ba3e7c0151a4d1f3600a8cc88f970054883447b802a11ea3e4c0151999134600a84d08f8f00546904131802a04c228cc0150a311f0600a927a8f7300545a94177802a05da3dbc01520f51ed600a892a8427005410947b3802a3b2a008c01500211ec600a90848257005409547a3802a35a2097c015025d1e1600a8dc8815f00540574171802a05c23bec0151049016e00a805a8ef700546be4773802a211a3b6c0151bd51cf600a90828e6f00543f3472b802a230a389c01520c91a3600a8736847b005411e4683802a410a338c0151069195e00a8ff08c43005481845eb802a379a2f1c0151c0915ce00a8ff28a0300547f644ff802a3f5225fc0151fbd128600a8fd088a700547e64451802a3f2212ac01504a9111e00a8fb4881b00547cb43a9802a29d21c1c0151ead0c5e00a8f548583005479b4263802a3c9211dc0151d0d081600a877283d700546d84133802a35da061c0150f4501b600a8f68804f00540134059802a01b202bcebf097e3aea02ac0ed0879014e196832b131101267848678808f163c131835f17ad01163898e388087167437540198aca08ea00ac0150032010c22380530089010e02387ff10c5006600c805300aa1e840218049083a219c19a87c880ab006400a8ec0808b1ffc3e44019802a01240218019083a206c803886710b612bc25985008033401c022801910ce014e00a80478086012440d4045802a0064021804929c60f8c71085030a3a4dec7cc83a880330ca400a8049008e010c3dd841d10363b9c737801910be13b43d487a5217e1d6434f851d10ba011489a8864808b432c4248fe310a9006680a8ffb10bd00560218049083a01143d8804300921074022805310ca006402b8055002a010c1a18161062e347a02bcd4100ab0c8440f40458032014c024804500ae030c0f5805509621034265805908ce22144489449195621a45c288270bea159c86a8795296e1f2a02cc0c3096207ac803813308a1015600c805700a6030c0f5820500aa0164099c0072ab635042b9889c80b3012476e80431b6a01146fb84671dd604cc22988850db2058c705405580aa016444d955b0902128477542058d2a00620f5cf8700921ed43dc955b2ac61eca061c89501ce3e1c45184cb11525124655855b109e20bc2fa856721aa1e54a5b87cc80af00640298057095a12dc45480e7110e3504190882e80af00647c380530092030c0f58eeb1dba322c321887500ae3bd20f5c053003207ac024804508e2119c1028695111d0816024804300a601142388467112236cc00c8f87111637dc2af8edd1a02015c0178ef51bb619140c4867283d701240228df7089a07ac00387ed1db907ae061842d089a3e1ca82873f0e6a1a5445983910c26128422b40c39152401c2ad85e3114d006602982050032030c160838321f245ec0f54383896e22ac226805500b2120482a88828583014c00c80c3040a0b044558893095a24e423888830bea340c74c872b11620de43f942c180a60064061820505820124a4f888f10d21eec88b860d11150b0600c8053040a030c25d8049008e011449c8fd90c86187432384ff1262109c2f68f2b05de184430688088187081444088cb11520b04a109533112218743a186111262122c061880e8583101c465401980a60b0444e82050092010c44088a9003236ca160c2c107064c5443543838582014c2ad820500aa01240228059110621a424084b51dd637dc2298edc8583014c10280550092010c02c85f50bd636cc00c889f096a0b04442848120a90b060248047008a24e430e86430c8e24c427f8ef5084e17b444c877d1e6a015c4038e6105823a9200cc01900b2128c1c193150c4212d425888928c43016402a84810092010c0228eeb153211cc0c48183197117ae02982051156225498a88871f861e9434f90fd109e512425187c08ae70c8441542058086012420e820510b514be8688a2a840b010c024841d10ca219c102885500860114297885722f6330442c81b529da1ec2297c0490f764c5442f8de310b10816432886710c621542fa8205190a12bc280c857262a2162102c5810bea2d5c6428795190e215c78a860b0c223ff4498880301870ca4102405381861a5c0294057808e13b473240538086012420e80530d22219a029c691118a014c024804300ae1f6c13c826f1d0a369c7454451911e556c44d440d9f0e222caad88988187010c024841d008a030c42a885b0d2e218c2c0845108ce1034239885688a317fc42d88550092011c321939909fe4c54899885f10b240a4424440d8086012420e804508ce215c2598eea81871a5c02480470032010c02280590bfe114420693150c3a24e449884710c86191c21385ed22660bbc1c180c321c622842808805202621aa280c501109a0dec44b4501a852404c400440d808601240228df700aa01642408eeb0a0212846da8edd08a6103443488db2266221437681c906ba479a280c55b110e236c307850b11291286447847310f9114625a84bd0976221c98a8894888f1684029805704de451a1f2c959094a25d21cdc4ad20bd)) (q (ReplayFast.packedGroup 6 0x1634024429b853607d460a429b983a21ec43b821ba02a161c3d48769139a01de03b822f045a00320b9c07b022a1ff4253810f0ffe15e4215817304360a6c7c0917f16d62ecc16881550916042435187a7098209945d985f908e218740fa83a92432482c3068f3515fe346c1428a3515460e160ed9182853705cc03d87fd094e043c3a1829b17660b44245429b8e821c7c1e8837b0aca0fba10dc17300f604543fe84a720ce20120b9c07b022a1ff4253821b089a05cc4a688048437043c3fe84a700f6086c215865b022a197c14d8bb318823e0430e873f070a2d6c29a807b0c3a043c3fe84a70436329c1d992188a6b4604a8843b38996043c3fe84a700f6196c215821b0c3a04545d98f810e7e0e145ad8f4515da0a1430a888d025229f21c2d005268e504c5768ca714fa09ec90c85fd22c90a6e08787fd094e01ec10d8f450ffe15e414d86ed0c3a0b4424581090e861e9c5b586fb025207d44d98a3524320c7c3d78aff200a2a8a168c329065e40ac57f429b8cda0ca419783352056268a10dcc79174a19b4194832f20562d320b9c07b022a1ff4253844d100a3e043a187ab02e631e4a9589f082e73d147c087430f5611cc2bc838502e629f4a95897e82e73e0439f84730cb617f487591b906f203cc73c81732432190c322829b0ee101ee08a810f0ffe1bfc62e865905a201ec6278f410436309c23984290c1e19f43d3872f070a29842fe831f27d22cec1bc90051cf2278c5678fe124310e16267914f01e62f0a03dc10f0ffe317416887fd094e2e5437f81150af214d41c28bd300f6309c30783b321c90e1632c881285a30ca4197902b1675086e08787ff0ffa129c08a8f450c3a317410d812914c20c7c59d900513c6504c5678ca704f617b4168921884372e5437f8c4f03f20dec768407b8ffe317403d86fe822b1ff408787ff100e0454a7484af096a2f4c03dc61d04ca129c3ff85791e8a07d490c821b0f521e9c3ac87630df601ec5678385046e08d459d89e307060a14168407ba00a047c59d807b20790e163068265172a2b3c19983850e6e07448d38c4f025207743fb8a6107064ee48cd473784ca094c127809d031a1cdc53087af13c51cde9a586d70d5f1f041d44385959e07a47a58f5f0f7a094c530818d03fd07d67f3918f023a07d48628385013a094a2f7c37b0eb21c7c8d38f4707e1086e306948313c5045608787ff100e1ff425385790cbe317460e8bb30cb60f44256842b17d617fc7a2861d04ca17bc23883a9046a045443884eb18f217e41bd856509b61c5428181d10ca2094c357824e822b08d430e8c1d08562ecc1e88115023e086c2758c790bf20dec2b284db218e1c54281873103a21944224824f044a48340798f52843718740fc923f025233c410d45ef84ca18745d98c1d0e6e047c2f78aed101207e46538129243229f430a85fd1fc227fa404cca11012009a39bc2650c3a2ecc60e8871194220241d487b90706190c323830d10de22d439b8173243239645768fbb18f1202611a84eb18f217e41bd90c72855201e4308c5d09563102402c37517651ffe25287fc8a6b08ac29a85391ffa431c3d447fd8af226b2087c10f223a2552087c10f127e17fc92d9133124625cc724866c821f24fc2bc865f046e496c2ff87fd22661ffc0aa81851b6e094c10f8923271a1d0c3d589730bfe44cc92d84af0cda4054194896b267a44f4898861b021d1ffe2ff913324b608dc49f93451e520c6c194828f11fa1ffc5d9856b14691ffe33689728b4b17540814085904a2dfc4d58335010a1604407882316fa20945bf89ab010a09bc2d087a90eae16945bb933b006a2adc5bc8503273a20122d2c7a70df616945798609145226ac4128b7f0ffe2a5c3d78b791003186c65345a5904a2dfc4d58335010a09bc4118b7d0b021684403881f0b4a4cec4048b770a222de42048a9722562002411c823122e0c849a38af2904b209492d8b7c904b245c190942315e5200e0b1853e8f23058c3c84085810a401c5bd4085810a26ac5bf88031049209e29187d2904b2de42c5860d066a2df47d887a50d3e2094514832115e6182489a8b76904b0c945be4803a6522dea042cb7b010a401c5bf408590062bcc3ff855b010a2df43dd880315e62a5c19992d720c22ddc2b185f310a61bfc9f28823864a28a240fc581065e1dd478a880f9fd23ec4894936316f2183c54b86ed0ab6047425a8b5e9013156c1978b7b0bfe236c37f81090f521d5c403831f145245ac5bb933b26fa26aa403c50310122de44078b7b0a0a201c5bb480f86424ca45be480990122dec401c08510052026401880916ee1574281880f135520164028374901f17fc1ba88db231e1bfc5af951b022520262818807863e45ac5144805a31e2d7a401c32116f9200618f8a288fff401448b47f7871a4b5c8f484ee8fe70f442d146ff8dfe1fdc8858c008d1f2d0c34746ff8fda2c643f986ff063e0c8490b8c008fe71fb458c93290fe51bfe3ff8c030ab61fb458c832f17fe1a642538b730ac22724a1387751e2a553c37f8fe917de2ac425a8bfd023a2eda3ffd25b18021fde64f87ed8fee1fb449b47f7a00a24da3f9c32118011fb611b86651562508caa48161005221bc6018a4721e227245b9920b0bc2163c1928c010af2156c3f687a90f4e1ca43ab86fb0f5e2ff42068bb7096a) (ReplayFast.packedGroup 6 0xf42b0808e807b0b2401e80952252017c3d28f491fae14242438b90812b140c05391ab0ff61af448d408f8b02023c05391ab29be1dd43349228811f160489493910f5101c62b0855d1721000e09480032a0e04a40019413012a04a403880770b421ff432f91f51aa6087c6db818b0b5501c603b85a102521ff43358003012a00a411b886f273615e49888f0504a6178414a8099031a009c8ff80891f3e0e2c113865108e23834650803f022a29ba001c129200a28ac0aa933d051e0afc04a802910de4e6c18480770b4215e4333865f0ff222f4782817f030a060c0e88f771b6e09b48ff8df9043e02d464781e7004a10f422682cd1fce029c7188ddb1b6a365c09a80710006023c15086b71d521b4416d810d1bed0b36abc82cd05c10b9e2ad8c6519862e8a170c7ed1732314c9c5850518b10b364a18927198625a204ac12910de01dc2d085790cbe15c40158095200a22f41478a2b1e0a06140b481dd1b6e009c16080b506e60dbc134c559083a39e42cf4095812a196c0948029100209a40428aa714722ebc21585fd0c2a3f844db426980ee04a47a0809507a2168401494130bc2329c1668561005608dc43785790cbe09a49f383ef011a0de46db825324ee37e413c810301a2063c18989d484d3196c38e87210efe509c4e8899113f610ac13442cd8ac2260c5078a79284e0cc491b8408812b04a403b8029273629941708ad304fa0bdc5698b990ac2504c4f380950bc2509c653877918b2495c37d861505990b86094939b28210696264837b0dd214ea094d25b034a04a403b85a10ffa129459f831f14c90a062ea80ed031d09fea1092db273906960d2812900ee168413f925b0ffa129c18f8a3884ff0694094925b046301dc2d087fd094e2c0a0d2c483025201dc1e88561034a09fc92d8841108a2c944d39427045a1ddc25691eb0e362c5448a83ef04ca0de41bd8b510c0a3d0427590e30c3a190c1d4422d8ac2509c3bb8fd704de16141e880e5218612241168231085e10c4006427fa4b62d220d2c12900ee15e492d81a50502260c4e8827f00ee496c2ff83d107da196c2bc865f085617f446f82e113f6132c2bf82e713ea1fcc3a086b1284243743058615138a276c4c88265023e21c465084eb0fcd0b9e28280d485c30b843a0942121ba27140fa89da85c315841e8871f279e32441f742818ac2120c18f858504de08bc38b80e5099612b40ad8a79148a07d447941a5863e29ba094c0770af2160488e85ff226604a4140832f034a43fc1708561027a156c64e84bb01ce0b9c117831f147e295478e81f514d10b9e18f897c827b15842c090ff095e19b409e42e1865e021421581b9063e28ba0d2c32f0af217fc89980770b0214b41e883d306ea069433f8fe916ca24740fa8b9c834b1ea437a87630eae0c7c513897911ca356c9be81f50146069451987f7083904f6245917d237604f450b41b9895e3e0c245413d8e861c8409e83bd08f206e424493e712021ce2141c4af09762d92140c5ff22660a0418f8a2c85030cbc37f807705c21a4c17382810506158418f9427147a0ba6a68877485cf0c7c52942e1863e296a140c32f0af201dc170828103ea0c7c47542e18ac23fa43d48757284e0a0e18f897a85030c7c52f41298af217fc899911d00ee04a437f8af7166a15843498909164e266c19a94270eea3c54a958fe9096a06c40fa8b08825317fc8998077025202142ad83d10ac207243ab9427132d04a609485ff226601dc14182e702520b842ff913300ee1604174828103610ba68c7851112064c9c48642e782520b842bc85ff226601dc2c08281036207d414142e18bfe44cc03b858106ea0f447c090ff0e824f3c3f98b2a850710ac2c09233090a1d0c7eb82830e821dfc3d587250a16514420a85c71372158478694eb04b2454a141d2330b022bc458581c9264e168c58642818856132c30690151f9e1e9c3d28815103228444468fd705020a0c8bf83d5090904a62bc85ff226601dc2c084af09764a640738b0b0c3a09940fa81b10c1a04a45a0802b05c21d8c3fb93550f820ea49218dcf24b10b8633b87a928ae3ec2094c035133901de2bc807705c24ca4604925b0bfe3d1463687ff226619646238b9f085604a4802934713d62044a098ad914d609ec17b8c97202617f49ca886117b607d46334129988e2e7c1e88c6d18122d14864831f14d60b9c43084bb0c3a04a45ed8c6103ea159490c8fe91e3a21cc3d442e7a9023e04306860f0e86319c61787ab28a207d45ed42e180ee039a10bc383021d03de10b82e880070c9c38387090d8e1ae4047800300e203dc6cf42d19ec6516a14dc23505224f8c127421b850e180c9a982e705c23d9a02fcd911b36360c02f8d8480ef4ca403b417385f20784004411594ca291451c942914a1043e3158674815f058411b80ae80f72fcc3368c3680ef496c08785790cbe1ff4253811500f605cc0428c1d0436122c08487430f4e532437d842717ea172c03b8c890c3a1afc14d8b21063e2934789828722d6486455c850322ce273214dcc1d200a4d1c4e68ca7157229343d7921884370ca4197902b164101de1e88c1d10f621dc32d94c90912109c2e4842f08620a6c23880771776493c10d921880ef5324218842f07a2122432d858d02261da438f872900ee2f941d590a68537307414d8bbb0093))) (q (q (ReplayFast.packedGroup 6 0x1c42c081150272158414c86111e5e2cdcaa787a90eae48bca13850327b904e62f0855b15aa3114308850b01ce2f6409ac265097e07c208ac07700e21604001805f0566076c0f281d1118e22d42bc9199292204542ad81dd234e0cbc3a98f151fd23ff4aa78aa9290a2b5a08ac4c90b02158408a86ff07a2072438f875722a64f9ca6f822b235d04562c085610bf2469c1bd87150ea21d4c3ad87470a0a3c54390877907e2537c046826d044e366419d8e15159a3eca038c0770ac2000c02f82b303ca231c92d949100e21bfc5928c1307a2132491e89d080e301dc001949124b600fc02f8f67056607440f2856100e2314c8d387470ef2509c4f340718ac2074438a896900c601c40aa818f048a16aa038c561271a1d043ab942713e9018e39e847d27e20f0c6e7405f80ee000c2bc918705e2496c8cc94912612199c32f82f500be07440f281db1aa6018c09a8071027223d41c18099044e09b408a855b1692312c56e82e718ca0cac9e781550e1a063c0da8366822b02642b082690dfe250c132815f022a2efa134c099047209a45698b3f18a617bc195870d06ce0f940da8d3484d302642b0871512d209940af8be3022b063c2c184ad0229089e00f801b0132111a09cc0770b0215e400191872922197c32288f5084e0e0c21a84370132111c136813929be1de43bb87750e8e3f5c78a94c90dfe32bc8d3954f159504e62ad81dd027218443068ac915aa2b5c596918f155107762c08b41166a2a249e787a9248904e61978fb30f521d643ab91a729d62f6413280e680e301dc0018579230e017c031813503ca354c0ed9199007e5244984865f010a01c432c88f5084e0e0c21a84370132111c322830502722a7457c8b9b0c2214da09cc085027218443068a8115362a84197918f0916416454a41398cb2021409c8a9b15ee14dc5c841398132168425790090f4a3f5c0478155031e40948ff873c826b08dc9fc812582d21f3a038c65f00064c242bc918724b601dc02f81db03ca354c031949117322e8c0388ba90aba23d41c18435086e0264223826d124e02645d1826502be2dbc0c78583022b06d46a24071895a2dbc4938265070623d2031d25b00065244984806300e20dd45c68d2f01f101c603b80032922496c02f81e500c624142ae91c7268e07448cc807101ae003c37f84ab17f1003ea7c8715001e11cc61540d78992156c5a48add186630848d385f90cba185c142938880e3000ca48925b0af2018c8e3934700be079448280711aa6076c0e88077230e466432f8581252e04542ad832f234e19143a980d71e2a083208ac659099212cc25786ff157e469c2fc88f50c220a143a984270d55043637f90dd17f1035eaa691aa812b156c07c80d70ac204341e88b2d012904366258c45159217e427090732a5901ee9938b2b186e0cbc03d40fb80ee1584001925b29221bfc86187410e861d5c669848b284e2742031c5790006461c02f81e51aa652449848603053201dc32f8645233218c4182806311e9035e2ad80f906f6035c62240f986ea2e8a06bc37b07a2025663283d71859018e68b84270cbe22b43238ddb1dd637dc1dd8ed100c6208406b84410d8603e437f80850d9a1ab42b081b51e1a0254046828080e315e400191870c8e017c0f28d5324b6524498482990cce197c5e08ddb1dd604e403880fb0d961c2c193830923324d649a491ec812b049421e83731bee1f9476e4071978211047688d1711e9018e2ad864711ea3bac68b82b680bf000c2bc91870c8e133c7a8828b050e1784844803f24b64c2414c93491efa334c02f8dd31cb63aec71f813923821b9c36580fb1ba63aec22081f91d65017e0018f51050e0aec182812524b64224669828b007e3df49a48dd31bde396c85c8e3e807f000c0f0803f06060aca01fc06300064c242bc82f100d607840b9806724b652443018183031a062407f934504a61d84126896f0fb6089c15a922b2692334c8b586510bda0e2c24083771942118ca33803d814e3afa001d25b0af21fe401e8099011a000c094802910de4e6c03b85a10af206140c690f124163ca42f0828f004e0ca402f826d048a47fc7cf83b50056089c1c593f108e2383465089bd0b42167c2ac83cd00e200fc5178a2d095e45f2038c5810ac248c202fc129007a0614794832900ee21bc04c920b21e20a3c2f085d91456062c04e808d000616040148fcb00e20dd42b080950056329c02f4095a3ea354c1118e0d27e101c6147920b004e17b42f085a100e2354c2d540718056329c3e086af0b3e3ebc1b8846480bf08343d4871f0bce4fd41f8403d800604a4014823710de4e6c03b85a10af2197c6db825304da47fc6fc821f0206325402c80d1031e05840b485ff1e8a00f40ee802700be22f445c9413011220042f0809506ea158403840958bfe087c767864310e24a52047d17f09120f4404240718b02471c66389c127e21ea4281925280bf0b04892837304d100f67a285ff025221bc03b85a10cbe36dc6fc810323fe08dc2bc8253043e0164068818f02c2055405c8c9503a209b4001802927363ddc1c491f503ce44f4a0980250652187c45e8427087a01c402f803d0c8e4682038c5610aba01c404292691735017e2c08ab70dbe1de43ba85c30c1a1d1c78a84dd1ffa46740538fe7189900f630f82bf0652140c32883bb05b6) (ReplayFast.packedGroup 6 0x26644688041134e0ca47408096812b4c244cb89931f024c9c1e887410b46267a03dc97700ee267402089a7095e017c4cc855f1fb617dc4ca8c870c2218340d8811d1309017e02089a7133a12cc00189a50c1e017c4d1855f20121e9434f921b132d017e02089a7133a000c4d288d100be497c4cd816300f6128c4c9825f132a09943da407b91a2267402089a700be497c4cd816327a2265c4ca94bb00e1017e2fb85f300bd01de00189a480e30c94a93805f92ee4c8c4cf40418082265480389a300be1a440d488d080bf01047cc899480832674020899b132e50843a1879f200e268c5ab89a50d225334094404191a2401c4d1899d2a2606a44ca8997200e268c02089992a2613dc4d24041933a0104290941f0d220fe2020c16311a100fe21684b91e6900f60f981d8801f026c22340038af2197c03b85a100064c24178925b007e017c0798183031a4d1400f800f225600f4042892100e208c45d48ba30bf227bc4db858504de08bc02080a32586099c11386f307061cbc8dc8b8c808301c492d803d00064c2402f80ff0af20bc40c6801f00ee0624042800f05fa52445cc912b1752157402081830cbe2484052802706e61072020cba316de010413f4071801e000c32f80770b4215e4178925b124200f401f805f031a007c0c1934503124c241ba8383044e4b0c17e878f069a275201ec077000615e4178925b001e44ac038805f03064d140c480f32922197c17e803d19b20d84692403d8ac201ec01e8c5316a21c5c4fa407b8ac21bfc592871713a101c603b85810cb21584007857900060bc402f818d003e524432f80710dfe156c1e890ff03921d5c2d3826d135e089c11583f7042e2fca038c0770ac2000c00782870af20bc402f818d003e060c9a2925b2922197c03882fd1242109c05a869300f6308c4ef8383284e25443bb877504ca3f5c78a809480f71a4c2c086590ac212bc1e88f2f0cda01ec0e485c706521d5c3b48fad04ae236205acc4528ae450c64e80e7185a12ec1c1826517b10256a648b3717a20cbc4944071801e000c02f80f30cbe00f61bd85f9230624840e8842721ad003e001805f0af20bc400782ad0312496c9a489d4801f000c02f865f0af2461c178818d049a01c40c4801f001e00c43648183268a496ca488cd3269206bc01e40718bc2177c47a922a803f08d49d2400f800615e4178805f03064d1407f818d020203cc01f925b29224c2403b85a10cbe07ac03880b5003e003c115854d022a03e4078809503a2035c1b983970562149c2408fd281af093409a810c812b035c04a4135a3fe093207cc01f19420e841c5942f00ca0ea443c40f181e2156c07c8c4b01f6319208ad16b03ca453c28f824d25ae043664a87c681e3043404294f901e1043608691eb164a2cfc9938b50821b15846b5865d022a043455e80fb15a504566298c3718ea0b3c4fa410d850a197408686ff185617e41bd816f1a99043632e856107a203ec60c89d10afe141459440fba79e1cc466b40f1810a2a9c5d48b9916062ebc4db85f9050a196c28280f0801f000c2bc82f100be060c9a2818d24b6524498480770cbe26bc129854f04da07440f282110afa0e0c04a80d7001e2a9c58182850229003e2b094df0eee3f5c086800f18a624147c040d7800615e4178805f03064d1492d9491261201dc1ba813501f5025602f81410af2000c17881890306496ca48930900ee02549a481ad238d02d632f85790006017c07f81eb05e2060c0c6803f004e111c13280b525e901c609c87db0819017e92d800329224c2403b919900be231c1598f6703a207940ed85e100e2035c2c0837501f604d42ad809503ba469c5e791c7065e1d4c1328f1508a6083409cc59b206d04d62b081350d26469c38a8753157e2c9c78a954e826b160437f83d121fe072458b94d5138d03ee1ba8581120a025407d86ff0f2e2fca07dc5810d26308c8738ac081af01c4001805f1ece09ec15981e524b64664a489309022a035c6298c1318ca30dc482851521b9035e03b80032612524492d919900be0acc0e881e51ece09ec03881150ac2231c06b800f0dfe2fe425591c901f504560428b8d01f22a9c5d48b9908e6185c26485f909564da4a7940718006017c15981db03ca07447b3807724b64664a48930900e2021408a8aa717522e645d185f9026a18545d7948516de160c645875108e23f9209ac003261201c4042949124b604545cc842b0cb6017c15981e5175217e403b855d09922e8c7b3827b03b607448cc86ab0b9e1d4c3a190d9284214145b79485175d0456001930900e2021402f8f6704f60acc0ed81e5116a01dc8cc94910b02045426485f9026a2a745c7861128d2491209ac003261201c404294910af201dc8cc805f116a231c7b382b303ca076c08a85f90aba09ec0e88135153612bc2158f3511ee2a840fa8a9502260d74a1f41358bf2157426486590c2214c457b954f0f521e9c3d587590f0e1a8c86c84e10a06141421f8b93298a463c5b14115810a17845cd8a9f17221844a998b67026a247a038c00300be0acc0ed81e51ece231c45a8077233252449848071022a04e40f886ff156a2c741e88339027907c600193092922466402f88b5118e3d9c15981e503b601c408a813903e22a2c1658aca83e301dc00193092922466402f88b5118e3d9c15981e503b6)) (q (ReplayFast.packedGroup 6 0x264013818b20060a3c8a885d90bc217b406694350ca248e41bb81d725aa124a017c22304aa4d1411b831b051e0aac0228297031645442ec85e1030e092c033815123ea1944271802e84970714022422384aa4d1411b831b051e0aac022824b24160a5c04c802703160514332837104860fac11186851da90aae0a79148844708dc12a831b008a085411182b084ab05f40224145828a0112111c22304a908ae6fe8e6b058a3ab20a2c17d1e510116022812582da08f2022c315028a4c4c02280b7046e52841158145200a493412681250d32058418d819505560ac20a2c23708da08ac2544125a68e4522022c125046e0934926822b08da528405b8315028a36046cc869906460112092c237049a4934115846d294202dc18a81451b0236648e384a90646064c09280e086474ac42104145814e199477881451aa618d4320831b01be151a0a2c699028a3a3a18ac0b7046e52841158d811b32493412683231aa60c5418d8327033a05fc0b68ce30d3210840538f00864f08dc926824d0646354c18d846d045605b43e2904a864708dca508323016e08ac34c8506864702dc11b94a104561a6410a831b02fe3bca189cddf05423ab2175c2230cca1aa42b4414586be3ac205bc6191b320d0412690c50d0e02dc32293790c7619949268d81046e11b4191831311ea0d0c4b781450c8e0c6c1758237049a49346cc822b08da0d041918313063602dc4b78339064e065a19cc2ad22050bae3328f4d19c605fc0bd80650842517485e8d17005d02de6cc8687046e0934926822b08da0d0419183130636431433280b726f218dc06f82eb1d11037e24884a8816f366411b824d249a3604115846d06820c8c189831b0686431406f88c703b645b419386650c0603b43548169004e0dcc249890f016d037e6cc8687046e09349268d8108da0d04191831306360d0c332833901be05ec4528cd102fe10844ee802507120cec93a83b1005d0cee69b863908c236cc19d8ea714810cee7538a3b0fea289a19ccd99046e0934926822b08da0c8c1898687046e0c6c1918343064e19940cb81c90c66039a193c16d09510c4e1a18313052e0a248fa806719a21b6a191d32b22790be62b68e6280af015c71242f585ea2f4c2558bc885eb12c42568c2685e30c845f442e7877225d2017cee91b7a37d476d802f1bb10b969fc931f21dd094e2b7825285c70d3493042e18f6216e216dccd324e10b3e848849e859b141436f42cb80a21fbc8af42c9802e1eca160c60305ba462a15ece831d460d9471542bb8be6202a15bc43906ed0ac62ec90a2839b17640e642698cba44b2038c66300e1099e32e876a84c30cc420442598612414212bc667078d08ee2f2851a84634f444e5422b8cca36da01ec235007908762f5802884230c34927420da31e3f9c10e83a7061a119c172859b084a3df4313902f00c232c20f9c0c72165033e067927883e31f0432941dd8bbe116a0ecc65b0a61074e0f5844a839318e43f84145828a11120d7cc7b001a317a093c56d07fd048610a85d90bc21df432640e98242049c21b80e90fd106a6257953a82df176c2f2846882d7193c211413d9c1a1c4a09cd35322da043c7bf4135843e08ea094c61d0901037e0cc80de81171f74045411585c60d1a058c0b1182503e61e785830ac21c7c39487570ed20fcc8538259273903d611282bc816b10ec013409b8d6a1542006c0b5001a000c014809b16b9035e32d852a81370c9405a809b144902d6190800327a502c6078809b164a0c8c52840a5a5224c8204dc029001b035c05a800d0f7e04f4039c00318dd003609480b50856026c006828f21e2055408a938c801b02c404d842b016a17ec1bd80a5025204d422480f521b6000c2b283d101f2140c264865b027204f45f6810d15de166c8c7827d0c3613ec621838d24aa323430b87530e321cfc35891a707ea4e341b481d300e6003209ec129016a026c21585fb06f6029409a8449054a22ba09cc09b00060c9464040b1885602d404d85fb06f6029409481350892159432d80b1014a141409480b50856026c30a8115155e2bb49c681550f9504d611b800306f615941e8842b0a0617ec264865b0e621cb439787590e3e431c7ff879b234e0fd429e856f271a07440468155049a43c4905827b0bc20a3c3558f7509fa04d4282861515d904d687e8c808253026c00180f9064a2d7208ac37b0bf61d0439f87590e5e4e4c8d3410d8006232207cc00301360c241918d3081e3000c60f40d781ae026a052c09b014a035e0018325183d029605280b481ab000c5da40b58136000c1928bb4814b026c2fd83d101a9026e528809b1472135c8898018813728e45288a6f0f7e291426b911306f60f44238847314b2187498684db14fe140c2ff918f0c9629e434b850514f9025e0d981ad019202ca04ac3d1027901ee25780e680ef1f645974071886605ac00a405f8f161c8c260404180f6268c4cb8095134a01043ca8070808301dc02f89990c3a234402088031335010678a8fff133a265c03d89a300be266402089a7095e51e480a90871329025603b807b15be268a03bc26100ed01ee02f899911a201ec4cd809512ee3dcc19289a4812b01ec4cd805f1332187440188d080f702544d2807b133a01044d384af132e025c37b4095933a01044d384af0b02025403d409780be) (ReplayFast.packedGroup 6 0x7400a849507c618ec17e8305060648343ef8ae9012e4f941a4426b8c620fcc18183b304d60f2c99c426b8cc603441ff86990b5e09aa1ffc69504f10f2e32283ff0c8a0fcc2f681891ea20bf424886470d3202f486293b51a26004c1e5944909a1004e181873c8007000c009440580061012173c00305cd0cee001833a864f000c19340df8006037a178c00305e106be00181ae8137000c04d473b800628721fcc00307f11ce60018bde8e6f000c5a547278006532a392c0032a8d1c8e001904084b3000c12c47218006391a38ec00326e11c6e0018e7a8e33000ca324717800637a201dc00300751c5600189d68e1b000ca73470b800653fa384c00323ed1c1e00193aa8def000c9cf46f380064daa374c003215d1b9e00190a08db7000c84e46d1800642c232ac0030ca91b3600190ac8d97000c79c46c78006411a361c003209d1a6600186988d7f000c63146bd80061f4235cc00311751ade0018c7a8d6b000c3ea46af80062a42356c00315a11aae0018ac48d37000c4f2469780062602348c003129519d600189d88ce3000c589466b80062f2a333c0031265197e0018a428caf000c46e4653800623fa327c00318d519360018c488c53000c59846278006288a305c0031079181600188388bff000c4ab45f780062cf22f7c003185117ae0018c568bcf000c53d45e5800625022edc003139d174e0018ada8b9f000c53645cb800631a22e4c003131d171e0018aac8b87000c57745bd80062d1a2dcc003186116c600189128b47000c4b6459f80062e822cac00317b9162e00189ec8aff000c5f345798006270a2b8c003140115a60018c3a8ab3000c621455180062d7229bc003190114d60018c3e8a63000c575452b800631da293c00317d1148e00189fc8a3f000c5f6451b8006320a28ac00316b114460018bd489fb000c62f44eb8006316a271c00318f9137600188be89b7000c53f44cf800623c2266c00314ad12e60018a628953000c53b44a7800612a2252c00316d912760018bb08933000c4da449380062492247c003172d12260018aa4890f000c51b447980062c02231c003175911860018c5088bb000c4b3445b800627ca225c00317c1111e0018ba6888b000c5384441800630d221fc003169d10d60018c728863000c55d442f80063042212c0031835108e0018c168843000c5fb440f8006293a206c003164510260018bbc83fb0d340fe42318bea097a0e7c72b093208c424d901b0bda50c42ab8345039d0ffe0c58e9a87eb031c0c743f385a205b4171c23d05a3000c22e41fd83ae015a0f0c62923164d4c06dc34d1ed5036617e918b01a7460c0ed82fd0c3e0a1c3018987192607840c4818d01b619442da87731a7a034c06c82ee81b707840c682fd230622d44c381db0c3e15bc30386431d3616bc06d86630ce21fba06dc00301b612a42a0867483c30bf48c188b51926261c34a81e10c3e15bc14382e30c0e331c240864320fa1eec1f9935303fa09141688ceb2aae38740c941fd8f76460c0ed8cc703c215bc2d082bf1aaa16ec1138597004e02cc0fe82b7178236cc7358eff00163b921f9c61f19c10b8e17e88b51926261c34a861f050e180c32880110a461f4c3b981bf24ba0b8a148c29127c500f6148803c8413000c4b8419b833608221f8c003272d0fbe0c4817b09390fae0b490f087cb000c4ba43d79a2250821eac00d14e50f1e239835c877b163c020407f8b3601fc1ce8ce700b101f603e80148777341c12843b9a84e01021d9c48f0ed90ec62668fa2875723d47b343a1828e22b2134c4290bf209a21c5cebf1b5a103c75c4389850a07b42c58faa86ef0284a78837d03c21cf2166c60d059903b619783350081004e4ab801312e9006e010801b01da030a1bacca1004d0dce01383830ba50dbe30e853e86d318ac3ef41cfa2ae073a1b2c4bf0569075e81a81d684370c7410d435da1ba12ac39d433b93ca12b44e14339967e12b458a4327967a12b45894315a68e00a2111c223062a2b8a111c22326522b82111cad504462b9434d83150d222b8a18ac22315ca23ec19094231515088e56a822300062b8a111c32115160c9c19c8acb02da0f8c18a8f2d15822ad4259860f0386088c57087352a6e3cca19cc4af11f60ce419490bb15690ce6190902b15150c9e1908a8b15560c9c5658fdd293e2a7c5708237005208747b7934707d50c9e5558321151605b418a8327265a2a7a193c4b521aa52f43ca8ac11e2a3fec194865711f50c562fa8ab4858b16b42d8854e827f01643bd813e84070b1418a85bd0ada0a24101831b24c605b46ba4315858a0a24101831b1ede0c548c2816107d50c562df85230c92231c08087d2858b0a2487883150202209c193816109a61b3c1624315862a0c9e2ca90de862b0a247a88cc505123d4418a823f1edd0c8e67d8e02862b05846a542c5869e3dba152c3050202231a150c37306de0f2a14bc7730b7d09563d8935e849710a43c5839108e61c9a111c79b0f4e446a0ebd4051229066e15082a51c7905160228237028a09549a2831b051e00bc0d081a30316066c15590c509250736749835f1d59066e12a8237063601140c5802f00060a3c0a28343034608f49a091fb262e1a642108e8f0bc207347808db9033639b2017c045019a3d3401793110aea47ec9a08255241608dc18d8297008a)))) (q (q (q (ReplayFast.packedGroup 6 0x74c1a98357027e388a0e9c32919a63a0409e413f85fa334a034c077022201a409f869902cf0ca40eb8cd3063a34b209fc2f519a501a603b832104162d24190811100ee04fc0f0820b26462d442b186630c06486c3ce879b0e3e1cbc72281c327ee439458a8b3300d2241c796861d10a208d40b381f903a5082e0f085f5027e198c0888603064239140e185671fd606c43dd861b0c7e144c10183c1043640b491a85470516082a10dc66300d2241c1d183bc83c304fc03b811106422c94991855b1c8a2c748e681c3055a097c81d8b17210e2c120efc6631926086a09fc0770222077c09f82fd2692077c760413f8c0622d42f1813f1d420d841af8e291d1e04844288f6707de011497f413f916a178c0f08163267213fc78f87c925fe42440808cc7079204fa0f0c34b050e0c748c191850d9e078412bd0e91951077e34c8077a00e01dc0ef891080ef077c0888321200e2d1405e8b1104ae070c2b383ff00ee412459d8cff164101de05e8077089e058c00d86731de206243e4444f965e2c4459d8d0916410ffe0209123289a06c41618a8f03da399a12bc0bd162251242508b3b169a12b412b43b9886e04cc11d42579a062c820efc1110642077c0e184a1239a0c842af94c10f3a1d5c1dc41df8222157c19083ed0082509c3bb869f21fa53048e68f1322d6077c0d885030bd20984541411186420c9450d81112802113c3b2855f06420c941ff8a13017a238a088c321064a286c0768321089e1d942c083250222095a227c321064a095c803809b0e320104076858f022320cc08843ff86420c9412b8cff02210e6e7eb869f2a2e0e6a134c4c904d10fae18783f6801f15ec897800f004d0ef611a80b4877712bc25985ee86b3028480094f10fba07441bc88ae8607372c6cc42af8662393212bc25714310ab6156860f055e12cc156867728ae183ca388040855f0ef433c42ad855a1e9c39781c30b7a439420642ad8f4a1a7c50381c3855a070c57f82af150211e486682f5863a0362156c2ad16062bdc17a84af15f10bd657b808508f20ab458189b92175070e04282ad160611e417a86ed03862be217ac4790bea0ab4581855f055e2a0417a8af1023a06c44dc8fea85eb11e42fa82ad160653043cf86a30f2a3ffc1578a8128f22bdc481933f08e2531457c42af855e2bec1568b0308f20bd494987a485eb19ec02042af88f2433478982ad160606c48b5850322ce0102156c90308f20ab457b82af0c46200c1928a10855f1bb423c900715fe02f4578808509ee2be2156c2ad200e2bfa156c47915f2157c2d0808519fe2bc405e8902852f034486742038ca2006c32541fd89fa064c65641818ade0a241f5886f046e4d1489886650c0646642ee91831aa206043e7820326de0eea0c9d41127de0c9427e417b8c0214742e24141828237ec2278dfc8283050477c84551dc505062279154827b036434c40d38bfe12b43334045998e0114909819301a61e848ff40d382f650d4022813d036605047bf8d2d01a61a6209ec1fd0326484c1e08189030e011477986990b5e16cc14b813d0cc61b2209ecbc1027a3b1214bc5b30c7218bca9a85530ec207242ea813083fb064c90983c90c0e061c32391ff20c2134c3e282528327484c0c48187008a064c0fe86471de507be0f78e8e83fb07f434c835883fb0f2474d41ef86aa3b020c9c187049a1e8400386191a3206240bd901b032619840b581cc829339f41af8e9e827b0d4c7564045808a07f409e80d9269104f609e80450efa05240c3860704ea0a5c129906103dd0a5e2aa81c909a507f68038044827b01148039435034604f40fe424382b61c6418f8a4a83fb50d40a48189008a07f45e082970c8e07320fed2ef0a86152c6aa9212808b05240c38189286a011497785010a86008400f8102808b0624a1a80450d32001c05e8ef103270bd46238e75185d01160c48187008a50d40d18193000e02f4a2691231e420bd477841939c1a1c4c067cbc11ded0116a1a819d06863fd434c8045076a048487840978cca05841d081aa80af1454142853080630284253401b812e0fcc18182fd0cc618c431d86470c8a015c34a80cf0766006c9f2819315d200c42f68491055e1a140fe83cb055a090c0c743cba9863d42157c1ad09a2039a0fed2c31b7d00c631883f305fa198c02b80970d2a033c1d993e5055e127c99c818500620f2a0c9c66310a213e421981fc819f0c0c18293e50a020ffc906823503b64d2c7a88497019e064a24bc16303023d6401886e280af025c1f986310c8e015c24b80710021015e32383f3012e0bf433186310c7619141d9801b00ae214421991d503fb200c15c4057a7ca198c1d98cd326922ba40fe933900ae039a0fec491035a07f407342498b5e09222a6c54d04923a5a268c8cf00ad126e1a38d1887ff140490681db23f63d449d1849a816b198c05a801484d7007413541c58e0e169a04bc63107e6071404b83b30a960c1417e8645204a4f7c2dd869907970d1c37141c587e607141e583050606483424d81db197d0f2e1f98025003a0624135c1db0f09071604b83f3060a14040e2871102fe4bd40614097812e155c11c823502c6030a0e7cb07064219aa04bc26b21c218c41f9866304d61cac24b801d002a19142a18495012e1a540ed81cf23fe44ba04bc3f30c6209ac24b86630e56) (ReplayFast.packedGroup 6 0x401c37b80090eae082432b858529be124c294850322d600a401b80090eae401c37b82090a52140c8b5871a806f401c37b80090eae082432b858508ba15742d3400981ce1bf40218009068200dc03880d3824a17fa038c6f30ca6401c1048657095612b4348807700e2034c2d1861509b2098483f845d0a0645ac26740d384220e9c186820d086e119c39d91510c6501c60f48fe707e100de30c955f1a32034a004c0430e0601c42ff84ab095a1a4403b92c5068e01c42ff85b1200e082432b8585006e0c7c26785e505fa0a1c874800908ba07442fc840080e316c480382090cae1614038862501ca1a4400384b100ee167468c83290dee0c7c26793ff0a061f8c29440e5863a044a038c5b10cae194c3aa815508f61864072807709621a44038871a81cb186424d404381ca16c43a687410bca13042398691022217fc7c094210926010c03b41118c3210cc35483f281cb1d3407286911e861792072c0e5022217fc18487410bca10aca10848500ee0f342ce92c5068e0c7c267823b0bd1044e18f84ce81cb04442ff8657045e401c104858509261bdc07241118e9a130423883090cae19842f284730d2210cc27c925102720cb418f926b099e4b5c3018115199d042630b86b081d3120c25680e1894e3bc206fd4d30f52164a060c5a100f71a6477b40778056199a034c0c9045100f61788b10805f05b48bc402b80d2030401480c1005e01a4192802b02aa0584070823703a601dc03d86a7007a28d203bc32500ee03040349437005700ac06f80e1818203a467940df8056030403b832511d601a40158f2906520304017832500f6239401ec1370cde29aa015c0c101d200bc34c807700d200ac80290f1007a3a3c1b181451c6500f62ec861d011237e409091ff042a1e8c25380e0805701a480280c101d200bc34c8077064a40ac878832904f6178401e85750056139439e85d1011209e46638214807b00f408840c180d203a4017869901be0a9433290050c3e0bf48cc9183230a1b3c06083c90522120431081690fad037e06f8068805f00bc03b8069030201a401780df851203a4a09402f81d201dc0348325005e0584802920b0ade00a481580af21e20ca42ec827b01be135c28e9061072a0de431f8117028228bc51689791406289c1418a3302123f640898d2303da1e9c37a86fb008d050603b83250282296c7ee8a3e828301dc19285670cde282451e89e11f1a4c0a08bc32501d201dc034819314de28e44c18a45141e53d42b3839b095a18540f686f90e9648ec26240df8052477c046803d147229145398567140e3f045f2403d807a299c5178a0b101625f201ec03d19b628244bd82bb14b900f633783b71462280c2b18852805f060c0748069046e055c01e94351e9a07040a1802f0b6a28ac9f8817d2826094c0bd8da2807b060c01e86390c5e191c034823702ae00a443780e900ee19941928a2b02d2045c9bb94130a8e037c0cb81410f82117c6e683828283191c0ad81f726de092208bc069005203a403b832502e2045a01ec069005203a403b803d0023129c008403d80d203a40c1803d10de08dc3328a2b282605a42ec85ed052a471415c8207004e0dc4162403d80d201dc0748183005208dc0ab886f0cca0c9451590f5007a045e0538140807b18742b7868d007a548402c8263022e3b3414d926f0b89060e034802900ee05962538ef282af09dc2bb40e9a00e03a20a0c8eb11ca452c47440e980d203a40a080770c321aa411b93450c1206140c184a708da231c10e857b23fe1ecc2a5838724fd0506074806900ee00a425340e980d2508c074832511de239c5ab879d0eae157c192833681d301a40f0816502d20554073860306820a94074828902821f5c3e78cbb197e3bcc3238632828301a430486190d52109c1a080771b2a468c68a821b03f223f411180070be6050455f81570dd907e603b81f904161bb45aa81570be62fca10dd3830439082e6128c2713a6136461141f980ee07e44a8895511aa13644a941f9a55e1d0c3cf913512ca2d5c49d41e1a68a01a20e9c32906664904470411194b2064c5398cd5141d01de092806980ee0444190806903a607840fc81fd164a452c4fb81c30de21ddc2508b51226a340c3ce8795162a3ffc78c85390a66082c5ad80410ac609bc98091f30361082e1ec80a1094253dc020929106b2538c136918883f307e410586ff0cde070c08484a10f4a4a4c58e420b8bea42ec1058b3b26462cdc2b19527237a45d43ca81b10c1e3c545938ffd203a54ba105c4d516ad07e62ad90bb166907860e9806900ee044419081f9252e07842ad8b350bea12ec585820b168a0c0489b81b1023a2a22105d323203a2d0480881b083c34a5c0d484af0dfe17d40f09323203a2cdc8de81b083c31a640f091850d9e0a1c17e9183023a095a0fcc06900ee044419081fd164a2d248f585f5085606a448a826503f21a645ad8b570f361cbc105914f16a24c342d481c2841718741bc844308e23bcc1d484a707f60ff400f41f9964a4c8c5a8930d03860284a878e3a835306a419c41e1950e44dc59d41d7952638da0e9c07703ae0d4c1aa835700d201dc08881d31d1e1a640f0813f1c25078609f856f225e089c45a802706ee129c73941d386a601dc08881d303c207e40908f6703123aba0fcc11100ee04fa0f0c11100ee)) (q (ReplayFast.packedGroup 6 0x162c3848579096a533c68687a90f56041439486a324960e343dd870b08d611c426040cda056058401c80cd0b020cfc194802b0b92162c936831521e21ea43d584990bda1d5c35194df06c6034492494d90af1034634d84af0989033605b802b0ae102dea1180b681874fb401440bf8aba0b3205ec4b1049502be31682ea81531244061408b8ade02ba00cc5f9003100ee015803a80ff0f9c15b4047866a011a03dc5650349017e258805e80af091c098404f850a042201ec15f01524afa01cc02b041202fc194807b0a2a193c01e84eb063e179c01c851b009e14c4212866d203212742fc84a10a55013e03d8515063e179c64980bf0652193c01e84eb0072146c24587430d3210943369479093a149c8c291830d9e128403f8ca8807301ec28a831f0bce02fc05e83450a4e01ec28a8523045e02fc1948057007a13ac027842520d21d14382831102aa1d04394873f085614c401c86230cc2196c07080a10af6128400f852b0bf245942718599250a0ee41c683a52522105c00a80a3011502fe03d8515009e02fc28d869920b902fe03d8515063e179c02780bf2406148c2718ceb05863fe429840bf80f61454196852280f7082403d94230d3101ee01c90050a620584327803d09d6415c28d8333268a179c2b58424809f00f4275804f0a4e12b4327404f809e146c386803d841200e40b1803d0a420fca01ec07b09e600e401e8309009b4124168403d807210cc28d864f096a26842934039807200f4027851a807301340aa85350a4e00e428d84bd017e170427540bf817e05b40264039807214c41a080bf8a4e01340aa85350a2a082405f84eb096e0f4c939873f0e861eac083851b019a00e429883450a6a17a40ee80d0820f183c2c6832f0d0102fe0b1804d8c9e013427580bf09c6041c29384250a6a12c4309824b093a51241044107820e013427580390a6200f428d943d07f1041e05f804d09d600f428d804f0a6a00e429885e9084a11cc21382870c06138c31286610a4e12c41d8858907222eac0f4850305fa1b3c6f9820305de0d1409140bf807214c401e851b0b325104104404d841202fc28a80cd007a146c05e8527007214c41a28535095610b491091fd020a07a402680d1a406138a01ec2090a6a183c32784b3007a19f43d3872f01a200e429890050a2a041c27586631342512421285df093a0c7c87285e7230214aa083c0390a62193c80285150a6a00f46c5849d0cee1a6401c8531063e179c2508c93230a1b3c48c8cc70a310346293858d0a6a12f4307803d0d02193c3d586a3143e109205fc20900723fd4298404f817a082201cc0390412013ca11851a809f00e41048535009e13ac3278523067a362c18a849c809f00e40bb8208807314d401c851b0a2a193c06887a90f4e1d8c39a84b30c2e0afc35c84dd084a3fdc7998269020e0e3429591150a46138c0f68f0f202e0e3c3c980bf009d034628d864f0966409c28a40cd863e179a01cc64f0a6a00e42398424807303343278209017a149c28a853509d60f4c30b82bf084a1dbc85a80390e7e138c1c68269222a14aa066c209017a149c29a864f0962145432e82bf00ae185c0b19449084a11ec24e842908e64f1c1258eeb0a56138c8df9114809b0e442c4804c81970c0c0658d98816f19dc01580e4816b4a447b284028163053483e40a78a0a1afa012c02504d5021e90192c50c465172006c6cd03fa06bc058842b001a0f540438ae513ea456463a4037866a195a009c601035d002e67b8174800b054400590250c8e00140f7400b801611f401b8151000a191c005847d040a004c7479149049a062c1aa8ec6806f0bfc39e400b800a054470680b50c8e002c00280371d8204fc04d4037806e191c00281511c1a029c05ad163200a0c1a053cec100560cbc28a85bd0c521a4c20640378c8e19242df80d108a200dc29e80a680df1c8c02083350aa100de32486470b7e03442289077006e002c0378bc1094e3c02037c0050c92191c2df80d108a240ac0a8822520fa1eec1e290d31ae218d4320800b008a058c15b848305a20a64696816705860e846eb8df11c124d2c09680b500de1b5201bce450c6a1904324800502a2383401b830724260e041e28e0d014215ec2a0840307be0f6c3b086831eee337407582f2806f484c1e28e0d006e002c31a8641008a191c002829905fa02842bd8541288e07fc1d08bc10d8100de31a864902a2331c706921320fa0f1401b84fa807b0cd4291400b8c8e45c4002c647000a054400581c1268e00f417e8348814f337c8ff403d800a002c0a881c1268e353c67181fb0592448c00383af200e206c01e4017895e39da005c1bf000a0bf406880cd0c6a0d3c05b868a800b191c002800b01a23a3a005c647000a054400590ef1d1d002e0a881c11a9e191c002864919c60afc16c9005068a0b4413180170782090c74790930b42206c7378f0300163b9a002c26d19c6001406689450c820b4c0df81170cca1a2469b8369101a029c77b41179b32437c1a6400584da338c0a88d4f038218d409b804502720b4408b82bf068a0b641218de11b76380c737812d0009045e1558116827309b40a241379a9e18d400b87c104c608840a28117a62e1a1c1a441159ef204ec2374111880a0c7c0e140e580120f92038c65500e5010e3048028806f36348b74009806e) (ReplayFast.packedGroup 6 0x24e2c1939d0a5214b4281953d0821021e1f481aa80e3058c001406d825a064a034c18f12de01b201bcebd006e000c0d980c90c3a06240c581bd012601a40b784671d9a021c8ea8afd094e01c40a180db03c2092c11283ac81b7048c0f9815902d101c6a439203258a14f40f94069806e000c0d98ebd03160324034948705e2074a034c037000606cc06487c1000a01a475e81890126050c30e80e7094e041c0a48257005601c2065c2b70559024e064844d045200140494069800600dc75e818b036601a4a4380cb03a501a675e8037037e01a423e873d0366062c30e800501b618e4321814301ce129c09180fb0272087c03c82e10d920a0c8f740fb81ca0522073c53f201a0b42072c4a7049600ac32a851f095a07f206dcebd006e01a40c48005089a024e6f88ea10126375a034d1c51d9a119c75e803710a2129c0c58003036606f40df8069010e2bf406d83bf22de1b8c0a182e081b725bc02c408788ce0f0c10580870285034e9a38002811b08dc7cd800280ef058c253404382b60c8a01bc1ad000500a6100800280130c7406c4003805600dc18480030052187c0048043099e0bf40ef80da80870a6401b83090e3500de2d88029292e000e01480e50bfe039c00185b1051e179401ac237227a234c18d40038006039c2ff802901ca0cbc24587430e66044c135919908ba179407985f908565084336844900ee124c1bc80a103c1000e0018493011a17fc01480350b620a3c2f290f102aa195c9c687430f561d043ab85610052039419a937d161e51c42818077231e19a201ac65701ca0cbc1848003092615842ff83d1005208bc78e871b0b46466478985e501e603ec22e400381ca160400485ff0cb200dc0698657006a01dc00194510f521e947eb80430b6208bc18f83f7099e128422e40438bfe00242f2842b0a5d00d632b857b011a039408e85b10cca08dc7ad85a3006a010c22e411d8cae00a40ee811d0b450776072803508ba128408940d380520394194832f267a16c201bc0e5006e03942c086e91ffa1ea43ab852d03b902362ff80e50d22101c03b808d0a5a0f4424980d3001217fc348842d01ca183c17391190eea0776a13865681a700a409880d90dd6133c18f85b0811b1a442ff80e521fe163c32b402f83d205a2014c65303ba00a422e84c901a617942fc827d0d2202342498429040e00bc267408d8852199407283330c221964091808d0f521e9c3b187350f0e039c23984b31f2611641c682c70412168c69f878900ee140c09883d904961b9420f427d8bca034c0ee86650ca609f4301828905ea02343d28fd701ce187442883170bfe0704a10807685eb124c0ee827d0bca194c017c0e506660024073866d005e17fa13ec5e5005211740ee865301ca0ccc2678207084e10ac2ff80e7228a522c24980770aca4fdc7c694ce840f039430886591a561e9404640d38bca194c014845d01ca18441998fb30f4a196406984cf1a5609f43d387a90e3e13240ee888d085217fc348913b2916124ca7e807681a70774004834f2261023607283330c2251c432b4029811a077430484cf0aea08dc33280090ca603941998611005221bc652849303f201dc2c68fb10f4e1bec3de80e50ca6184419980090b1a3ec43d4872903ba039c25a924b071a504c1f885e1040d02360ee86090ca6039419986110b023ecc3d4871f0eae00a4249856129be09b4926808d27ce034a179c5610c220ccc7d987a90eae16041b185a683bb03943298611066607747d985b10f521bd438d8657005a0fc4789845d0aba546a0eec6530b620a14072833305e60d7c0ee8bd70df6039c3d394cf0e9e3fa403b84b30b4605dc34842f38b62194c07283330c22195c2c7949b0f521bd47d281e905e507760f481dd05e705a41f8429789120bdc24340cb8b42032a124c5a1052d00e6124803885e3168418142ed8a9a00e20bdc17b0071049e093803882af055c01c42eb8a1a00e206cc0d90071052e2d0814a85c30be401c42d9902e00e2129c25300710b4e170803884ab095401c42cd89a600e2165c2cb00710b269a080388117022c01c41bb8b4206ea000c00100710b16a9a80388587168439c42bb8b421cda15cc5a10769015e02b8038856f3b4c01c41e383c600e2156c2ed007102262d080888557472c01c42a58f6e00e214dd2f300710a5669e803885233a6c01c428b9d2e00e2109c21300710a0e74a803884f30dfc01c4277a9c600e213acd55007109ae991803884bf1ec401c42579e2e00e2125cedf0071091e3cc8038848738ec01c422785f600e210ec4190071086e61e803880a3014401c4211a1a600e2106c39f0071082e3b9803884131eec01c4207aa8a00e20fdd00b007107e6346803883df20c401c41e1a9ee00e20eec5a10ded074e803803883831b1401c41a586fa00e20c9d2670071060e81c8038830341b401c417d8b4237e20bbd01d007105d6852803882e3418401c416da0ee00e20b4c63f0071059e84a803882bf143c01c41518a3a00e20a1c5a10d3105062898038827f16d401c413b8b6600e209cc5af007104de2d680388263165c01c412d8ade00e2091c56d0071045e2928038821309dc01c410784ea00e2082c5b7007103462df8038819b00ac81583430ae20cfc2e48329046e03340b087cd2a9243c4014869704f617842f6849905ee))) (q (q (ReplayFast.packedGroup 6 0x10c45428b0e812b08040a1855b0056001c20780a5011e080407883152916022401a80950dfd0296210855b040203c42598ef6811f0c7c20640078056001c2048265011e1bfc0b193d113421e3479684ff0876076c9a58cbb004a0f2c0a582df01f9023e0159347081a001c20482010ab6120c078832f0b021974257867f0916050c3d487a50e861d5c0528035094e023c2b083d11af21aea052c4a10af60284052826f0bb50296217855d156e02fc2818423288e166c052400780564d1c20680c5000e1bfc1e980c10052128421784c90aba48f42ed40c18dfe0f4c206843101e24d8c25d86110f521d5c06084a1085e13242ae80df0bb5030601a8b0f0bb5001e01593471c8a156c0038019096a0302062c40b00564d1c06286ff1c8a0c7400380190d960302062c02b268e10341e980bd01e20cbca2887a905fa0a1c9a3840d21d210bc264855d29a6176a05ec34505fa460c0a491708113022407640b982c221bc9a39377032102a60668040813b1cf40bc40858c3202848008d99046a08e4a438ecf1efe0684a39405f814215ec00f84a10c0619842cc84fb276a4a443ee840308da3d7c09987810e7a0a02008c011009a156400c803501e211cc21480031342175c2ef82030a0605441b586b6802315640548559006a13f486e8fff0e9212ac26181b50021013601a851f0ab201342388019010a03c402f8b390a6e060435b40858a3e11c400c862f0c7200d4078805f167214dc0f786b6809b156428f8035003203c42398b39017a017c35b853702be18040ee40198052013400c8085013902a623980f0813b1564078847302863bba009c6030025021600c804d0052021400184330286154499f825902f24e3c0d08ec0810b00a403d40198052006403dc14302c9006600c804d0052021403d80452332026a042c1b508e200d42b094a90a3e03c4263874d0e3e1d5c042930310960de48e84019805202a404e8019063a026a00cc0f108fe1874238803509fa006435b912b01e211c401a84fd00321adc30084a709b63bcc6b086470b4a3a9a04ec09d0052050a04ec029015203c4026847d0c3a11c401a810d01360a6406286490f6645ac05c809d0d6e50bc042837b0e6238b46c98ed9038e06dc284830a818b075c253880306a22752054c029028602a205ec03506ba13f2054c07b0052026c64980c50d9d021638f87590d6e3f8ca7e85030e3a463c28f407b80520134001855900f6058c2e186170aa20a1432e803501e20214239842927a226841f18265278e175c2f680a90d6e48244c688012965021628f85c30ab2185c07880bd167214dc8ad86b680f700d4026802909fa0f1c078404d80e600a600180078052013401a83450402001c783857d00f61654338857901ce0cb475d407ba406001c04280d500f618a206ac3cf2406001c2b080d50cea15a4265923c81ab557425884731ac63afc2ed865d079e158411787e10a76408c3704085879e15842de85b90b16172c32e822f09960e4462a93c11e36408c3ba875f082653ac12d8fa28053013401485bd0b72174c00182010b2a156c2c1858b0d4a09bc2e584e70d7e071413487788053013400380290c52000c03dc2010ce21034239955c805300a40268007006a1584001820102c611ec04280e7079e01ec23984b101aa176a03dc583006a0f3c32e84210cea08bc18f807b0e424ebc2204085806a15846ab80850cd619d41e7923c810b197401a955d0b8e10241428617085203a49e393af089500a6042864d009a17bc01480e081ab358c91e402980521c92042c04d01c2021425b84ab000608042ca40858b7212b4014866a809b00a402680850b160cec07040858052013401a80d5010a16f206ac029009a00d406a8561247a129c6ae40e9863e197a06ac3cf07a21442042c60b0c0a17dc193822c809b01340014035800600d401580d503a600d401580d52846044401a802b01aa0804252859f010a1bb482480e9091d0216015859f006a03540e1800304021294258844d000e3bac2398084838700ac01a81d301a9022619a80cc806b00ac0f280d303ca070c1038499006a122419986110cfa1e9c37d87a90dea0224350838903bd081e2cf84af0966081a0f2c4870932022401a848906661844a3887a70df641fc3d781df83d20792044c0350cee050c00181df0386126413793471d1e0a5c0448eaa806b000c802811105fa187c143859f21d232ec8cc88b5088e03cc04285f9041e123c01a842b03860cbc001848b0e861ccc2248379095e51e425282650856085c242860f0c1a0f34376837308c5085e215859f0a164464252872d23721bb408f82650f71083e18e93e501b2077c0e141e582d2118a0efc309005604440f2820f0912077c789846304c212620efc48926c61ea43ab870703bd083e01581e509124d8c3d287a70c220a141848111010a140c8b58447099217e41349369040f1bb4247861d03e7200c00141e5861204440158677230607440f28707088e07cc28181430d9d07ce04290d90e8e1de40efd37d0931077630d8202835b097c148416f847e0a2a01bc34919a600da0adc555047208d410b415985fa180c2e282fd050e036465d8295207d05260a1861f0d1e097208ec211059d044e12282b281f746fc107922281cf1024239866a81b7092474740c9863e12e2053c0a70b95) (ReplayFast.packedGroup 6 0x1449328607026a001c0b380ad054a02840ae818e80b70f6400381230262090c4a480a10169015604480028017191c005404f80aa151a005c00b000e054c324804f059a03441128ef3198e41f402f80a100b5017e003800b0c920b340038d71000a063c0b5825280b7129c0c6824505ca01fc16880990f09002e027800702a619240688211044a0114779818505b2331c03b907d00163bda027c153259d011600381d28053186c3b38168803302dc003808d0186000ca098029008a40ac045934702c208dc0ab801919e201a406381ab1c3203d411082c8803317b402782c900324fc40a880ae809f17842ec808b046e055c0968665027e04e408386c927e21f0404b404582c2482c815808b268e08dc0ab81bd028a38748db820b020e292412f8f7500c64fc41e08bc1008a129c189822b1b662812014c08d0006504c9a38029028a29240904029800e000c0458161025a0234a0985e1268e09e48ef80c70bb2030c0d5823702ae42641098019894e02e2003c0070005005e2e7831f0b79003e3008afc800f005c007802b00e6005c0158029000e4d1c2e740078052005c01585cf009e006400b800f000e00ac2de832f028616e4747860f1f661e9c02d9143006a128435f878102fa09a424091850ba5016e00b802b0b72183c7d987a90eae006400781431d1e193472280350ac253ac36f85950a0626848488e2f0f023712027c017005616f400b832f0056001c014804f0032173c326842b00b6017c89385cb0c1a02fc35f84a122d600d4281829c80bf193421585810cb219542ca8ffd193a0f4c3d487a5006a3f5c250848d07d61afa02dc64d0b0219642a18553079a155c2a585730d7e13242ae80bf0b9607d432a8ffd0f521e943b48fd7061e1232027c433296a173c30e876c807b0c7c2fb4029802e00a4802802d85321c62014c029002e00ac2e940298532006400b936306660bdc3d6870f06ce0bcc01a83150e31006613780170056162a00bc02b00520c2400b8019007a1284301800f000e050c72281fd005a147c2b8826f1d1e05f43c083d90af6013c094805b1a6649fc948841c809f00f40078143005600a41848723230a0d24760403d80520c2400b800f013500b618480192842342464587410ab211c43ab80130c3a192c28193bd0aba0c7c35b84a109b5005e014800f0286001c015832f005a005c32a91290f521e943ac8fd7007a508402785610aba0c7c01a8461094212e2027c00700520cbc016802b002e195489487a51fae003c0a187a90eb200f4a10875705864e7201ec32f0a2219b401d80350a5a0c7c32f84a1089617e480c85c723061b3c0e89172802f00b4014832f001e050c003802b007a15ec05083d9010a06d489f8403009e17bc33a801704de11c406d404f8052003c02f808502fe06d401e80a10af609940168309005601e402784a1003e4a441c1841d021e069c01b404f865e160402780c8810b00f4050857b07b2100c0168029065e0c240078143000e00ac18f8085077644a43d3872f011e063c0aa815d1d8202049348d950692152416084b8811f0de40798607038e3b0439091850691021603c8ec102f20d24315811f010a063c3c787c3029a02ac4dd81f0810b09940aa815d24d21ee400f84b880f70c7c266405fa88a00f2027c4af237500f6016800f00f500b6014832f0612003c0a180070056058c0168f2d0d2609943c68ec106920c7c1c284cc805b00ac0038029005a003c0a18e45006a15843498d6d0cd652d41e6923d0af100b6014832f0cba003c0a184b51ff61ea425a8e45006a35b407c4029801e050c054826f1d1e1e040be802902c24d1c802941310de0ae408185d90bc2085409087a3031d00a60078143015209bc2c2802b000e15440378029007617dc722802d006a0f8ca6f82e90ce100ee21581b880530f3401685f707a600a2016c1631e3e1a4c31440298a720f442578035231a02843d486f5072602ec6ce400f800e00ac05b80290402512400786710bee160c1e985bd064e508468487411ffe18a437a87290eae1d2420a84c50152028c0da826f1e22507404986af03620cc48b4400f800e00ac05b802928921864330857b0142003c01d803d009e017c117832d005a1184264855d063e4e7491e84b90ef21ddc3ba83cd017a007c38086ef0d5a356c42182690eaa028c2f585ef02aa166496c823b25ea0e9400a402d8b0650841e984ad04fe1d042ae86f50e521d5c01684110a52024c276843480bf1a6c22d855d04fd013e01e800f0076160c01580b700525124100800704e609bc13882c30d6a1af419d845b28420f4c64584c90aba1d0423a847701ae1ca434e82330d66105201ec00f007600ac05b8029000e5124250803d04da09bc1618d09191619d42388084807b160c05b802928920c7c25c869728420f4c25687410dea1ca43ab802d082214a404984ed095100ee01580b7005200ec2508718807700ac05b80292892162c007864d07a6186435f84c90aba099c3ba831f26fa173c281805f014d003e003802b016e00a4a2482010a2210ac050857b0c321b442bc82bb045e0cb401d8603017a128400f85c70896210c264855d0bf215fc2cc8e1b25b2013c33583b90fd20e941468453001e00f40dd403b840202dc01d4007800e00ac207808f0056025420480b701e20c5480285db006a)) (q (ReplayFast.packedGroup 6 0x17c42fe85f9006201dc17e861f02f6008c0238033216a0182005c007008612ac239844d001e002c30f80130046011c1e990b5212e018407980332316023a007c003200a0234001800702b1003602f86a1005e17aa002c189003200140d184a7001a001c0b38009009e466401586db0119003600281a3094e00240da818b031200641f683291b6a365c8f280910b22013c8dd9199011900162538005003205fc0c58007037e06f40068167048607840cf9291075a00dc07b8050801b001c0de81bf041600141f6801902fe062c0048015001a00dc04481a701960e2c6c791e5013636ba006c005000e06f40df820b0316016c002861d00d6006400a800702fe00dc0d3811b004229240de81bf0416003c006406b800e083410e873c801b00640048089001a3afc04983210db50086003818902fe062c36b873d034a08340ff92bf2696009a00ac01d000e048c0c4817f031600240df81bd1932047c0d98015027201e436440158c3a082c00a806b044e0bfc07b909f1fde045409982d8802b082c3e080cb08cd0016003818b037e06f410580050522001c00a824303c20aac1d6861b043900560048079000e048c00e81390d91001600381bd037e082c0c58291000e059c042801d02fe06cc0de81bf0416002403c80190312062c00281ad0366001c0359265034a04bc00a87db1a3e36843ae4015804204640f38f7d011237547038e9f1c86042c72e4005800a005410287eb054210f202dc47d0359014e363808b00c5005600a817f03160814003814f204a002431d8631003601e402d8a4915d21aa4037839d00a501be004800700f204ec09c86c9009e06ca02dc14f0c6218ec003800900f2151c00a817f0316409409d813900360b5c16e82d5036605a4364800700a70aac2534015840a0894003814f204a002431d863100b6014c03c8547241a0054678806f052602b40f58683072e0b1200ac4bf05520bac1628cbd072e0052037c205044a001c09d8139029e151c906829303f21f1c1cb87da80b708140a7902500b61e0c678405b840a001c0a79025027604e4004863100f211a423280e303320e6403e819480a7006c0428ef0803b002402d801d02f10116197832b00a612c40374011808a0042026c0450099004e0228012806f011401b409b808a0392006c0450019025e022813c812b01149f94093808a06a2047c045035d0236022809a8117011412c4089808a334a042c0451781020602286cc80ff01143614077808a1ada039c045069901be0228ac680db01140784069808a170a033c0450ae10196022855880c701142a84061808a14da023c0450a3d010e02284fc8063011426d401d808a00c4021801917820074023404380623bcc003847d08fe129c050825f008500c6001816300620dbc1714031800e000c0b1805b198e002c08e820b028e05341fa94ec803b016c00180070c3e00c40b1847b0256018c030800b023a082c0a394ed05de02cc00e829480c3001c0304063800e331c030d4b51f221e4410892f702d100c6779803100c2019400384a7013e0424021cd9904a900c602d8003000e00c423e847f0f82098c10582b1207e086428340319de600c40228bc10c3e3bcc003806300ce054c0a3814d1d62010c0a885168087011400380d917820afc02180ef0545018e1058211094e120409183c50805016e022805b1d823bcc0bf8007000606f40df820b059a0c64015806e80b73bcc0bf818900b608f4031919905a1018e022805b1de605fc11e834880b700640228349008a001c7798003037a06fc10584a70246187c0d0805b0316084403684031ef211bc067405ba1220014717404f808a0d22023c04505b5005e213905b21fa140c3cd9195244500060038001000500260158017001204942de4009808a01cc2c58335002e001c11780090ba60a1433d805f0f521e9c2e586f50df605a40f4804680130c2400380090e3100b6096813102ea05b410582d2802f011402d830928ae013c001802b00e6162c01685cb002e174c02fc1ed050a08bc7f487a90f4e1bd437d8046802f0c2400b82fd050e339481f402d808a1934003800300e605dc32a816903d21a842e9820d044e1cf42ca858f0612514401687a90b9e1bd417e8fa504da07da027c04f00b7006401585bc809f013c18480070e3200ac06c85b90e2a162c2e986a103d205a40f685ca809f0114039801906422d22019c15f0436443414d4023800e000c011800182c60002011c003000e04c4005801900b6129c019812d04ea1204909814d009e05c427493b325ae0644011835b010209da027c033000e04c409682752426000c02d84a7006a0064005942f000e0114037804f06920d6a027c0d9035e0af41bd86bf0cda1182019c0330006016c25380350032001c0228131001601bc122812d04820144a17804f1d6a34ec74e8e4106f6153c14f83650889013e0038033048a0144120800304ca04b400c804500de016c2538035198e3834098800b069203640d7804f00be066c05881c90aa6106a02fc5cf0cda12e2027c61f094e04c40b68d71020a1204909854f0c7a05341f081910d06013a019c00300b6129c00c8007008a04c4005812d04ca01bc02f83c1073a060c75e841b0c7218bc1a4855307c21a0c2a380eb00664dba02fc4a70902484c0a6819680b7001c12b805b02e2) (q (ReplayFast.packedGroup 6 0x4c000800509e2002c001800704d6187413283a90c8e50bc45a83748017001c13580a103c24a4412140098026001430e81f300260014000801f00124ffc23f847d004e05cc02c4009800e004432a800900a600c400684310bb6017c350802f00150036003800900a600440098031002a533c3d28fd70caa5084356800d0d3500560038011001214442e38409203217e4135844a8027004400b832f002e00ac0098015003200cc2074019863e005a00ac2d10029004e00b800105a2007c0158013000e00140bb80110dce00242578ffd0f521bd418f840f0d2e19b401a824b236a059a00bc007001200ac16885f70022005c0158028802f12bc313860b0c0a00142458743006205dc0d8840d0c1a00ec2fe917f01ba0762009c2d1019100160158013006a00140088009002e17bc21080550cd9005e0098035000a00440048019002e1bfa00cc011000a00241dd8013094e00d42398d0f003214440118ef880330044004801780aa362a009c013002203b40028017010a00ac75f8005002e0214009801100121c240188ffd0f4e1cd400c807b0c1e006c79986ff080e102200dc00700f60e34104800b072203a200cc007002603640274017800e048c050944707b204c4004807904860b2c94840138032001601580050842005c9f280170002025c00880090966183c002805300261ea43d386f50df6001c029840d0862176c1c486a1005e108a00bc125000a00dc206400580e200141714013a44a0022002c0070002006c33180051242004c1448095196a18dc0b74013800a0084004801100261b2c19091408027001c33180051242180c009861b02d2151c01291008027198c00289210026007401a86030022196456180390bf215941bd801703a200b42a3827b007e080c238803d278e10a40e7403f800e00040088013003a00d4331800512422b0c2fc856506f6005c0e8801b027e4d0a016c001003648aa00bc8af09c2014c8398726800b005c003802d0026007468b84390bbe00d4000801b0aae0f8c1d9849527f203ec10480051dae00e60048011007e11cc22082311789005e003802d0026007468b80350c06000400d93e50072010c10482c5008200142fc837b002e014c75b4043800e10e42ef80010036198c07d804302820e7491192130742407c0014043a5c22c7c9114041800e002410482c5000a00fc239844106422caa01fc0110446184401e802b089500f6024800880734f94027802d812e0002012c007022e3834369401da4d6001c25183dd0002006c21c8127103a4dfc9114013800e09aa002c011001212d425986cb160e2f1c02285f520750006015800500020592002c003000a11c40038123001200740fd816d022e0272005c00b0bd61c5c01240058006004c00e800500020024005802d095e12e400c803c805b001c77e847f0059004e0098029000a00040058009077613342f78ec900721aac738842080730cfc03d8628806f0c7c2074033801615140744031801619c42fb83d70819004e0058055000e000400e8013006a0f64098800b001212cc30780050cfa1e9c39a8031085a115c1c6841a8063001c25c8d71038208dc01e40138002002400580291b16001425c803d00020062002c005003a001c6b8802d00260c1445a80570a0d0016001801d000200140058009081600c40198ec7033a06840d18e0f1e0237fc6dc84b30db2012c03a403380160ca419791630bed00c62578f008003000400e402980aa002a013c00702b6055a00fc011000e009c00f86450282054409f8503005622d465d801908c217ac2fb85870c1a0cbc7d887a90eb21bfc0038fe30bf200d405094f102660b640e8837909bd009e0038645027e009c90285ab000a000a013c009095e129c0e6401f800e050400c802b003e43ec25440258076108a00fc0070a0604dc09f864302a2007c00c802b0c8a0094313843f001212bc80a87a90ec61e24277838d003200ac02091670d5e000c00381e9001212bc80a87a51fae1ea43b180270b9a09ec861903f006a090c31482470ce1009e2fd8009095e40543d3860d01021b7401f842709ea18a2012c007001212bc80a87a902a2045c09f831f0d2e111483580350142017200fc019002b00ac01e84b880270c1408082b2802300ac005c007001609ac007808c8017002c007c1250031002e046800f00ee01b42fc800b00d2034c03182850cba014c0278011002600540038067025a01dc264800b00d2093412890c50aaa05a4030807f03da0abc1af92e91caa109c15388f4802b001c00580d300a6003c027801100ce01a409c8f75027e4de403081ed1cb5004e0508099006a0dec0098015094e062c00d81131acd005600380a1025a34ec75a8d17270248e4a1783ab00720bb49f882a7049d004e00380ff031a061c0138d3b1d6a385c1b680388023001c096801f004a063475e400f800e002c0698603025a003c9a581cb03260752007c0070016013c033806900a600a40f18e5f00c1002e036800b292e0054004800f00260042010c9a1000500460118010802b003c0058013001204940264013800e002c00194b5023e058c3c88557044e083439e8157010d003e722800b801e002c18f80308017000c00382fd050e002c032903f02b604b40ab8f5f0f820562007c003200a018a005c0090086002c0038473089a) (ReplayFast.packedGroup 1 0x1e00ac0038013000a00240bb800105fa0a1c15a8083207e01cc67540018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31144 : (runProg 6 (evenMask 217) (s31144,get4 s31144 0) p31144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h40 h46 h64 h78 h86 h87 h96 h104 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31144 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4324,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z968 u87 87),(R Z5312 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1972 u104 104),(R Z5766 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7290 u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4584 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1244 57),Z5419,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5868,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3237,(R (R Z7661 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z478 78),(R Z4965 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u124 Z1430 124),Z5530,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2665,Z6422,Z2665,Z2665⟩,⟨Z3591,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z683 78),(R Z5206 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1750,Z5672,Z1750,Z1750⟩,⟨(R u53 Z2808 53),Z6740,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4382 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z5336,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5789 u112 112),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z3036 121),(R Z7441 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4652 u112 112),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u30 Z1300 30),Z5449,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩,⟨Z3333,(R Z7704 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z540,(R Z4997 u15 15),Z540,Z540⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5547 u106 106),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u124 Z2707 124),Z6498,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3677⟩,⟨⟨Z737,(R Z5230 u87 87),Z737,Z737⟩,⟨Z1802,(R Z5691 u112 112),Z1802,Z1802⟩,⟨Z2859,Z6904,Z2859,Z2859⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4417,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1105 86),Z5367,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2151,Z5813,Z2151,Z2151⟩,⟨(R u124 Z3094 124),(R Z7535 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4716,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1343,Z5475,Z1343,Z1343⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6242,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3386,(R (R (R Z7786 u40 40) u64 64) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5019 u15 15) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1592,(R Z5566 u112 112),Z1592,Z1592⟩,⟨(R u117 Z2739 117),(R Z6598 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5264 u87 87),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1853 68),Z5717,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2911 u104 104),Z7077,(R Z2911 u104 104),(R Z2911 u104 104)⟩,(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4538,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1150,Z5393,Z1150,Z1150⟩,⟨Z2223,(R Z5839 u112 112),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7615 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4937 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z5495,Z1377,Z1377⟩,⟨Z2585,(R Z6334 u46 46),Z2585,Z2585⟩,⟨Z3488,(R (R (R Z7822 u40 40) u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z5040 u15 15) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5654,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u53 Z2756 53),(R (R (R Z6660 u40 40) u46 46) u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩,⟨⟨(R u86 Z901 86),(R Z5287 u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1909 117),Z5741,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2938 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z5319,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1976 u104 104),(R (R Z5770 u106 106) u112 112),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2981 121),(R Z7369 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4600,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),(R Z5424 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2319 u46 46),Z5986,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3259,(R (R (R Z7674 u40 40) u46 46) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z514 u15 15),(R Z4971 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1447,Z5534,Z1447,Z1447⟩,⟨Z2679,Z6442,Z2679,Z2679⟩,Z3602⟩,⟨⟨(R u78 Z691 78),(R Z5211 u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1763 u106 106),Z5676,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2818 53),(R (R Z6823 u40 40) u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4390,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5353 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2086 57),Z5794,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3040 121),(R Z7460 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z309,(R Z4668 u112 112),Z309,Z309⟩,⟨Z1317,(R Z5457 u112 112),Z1317,Z1317⟩,⟨(R (R Z2395 u106 106) u112 112),Z6174,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3351,(R (R (R Z7720 u40 40) u104 104) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z545,(R Z5003 u15 15),Z545,Z545⟩,⟨Z1553,(R Z5552 u112 112),Z1553,Z1553⟩,⟨(R u53 Z2721 53),(R (R Z6512 u40 40) u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3684⟩,⟨⟨Z748,(R Z5247 u87 87),Z748,Z748⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6981 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4472,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1118 86),(R (R Z5375 u106 106) u112 112),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2161 u46 46),(R Z5821 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3098 124),(R (R Z7565 u64 64) u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4731,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,(R Z5481 u112 112),Z1358,Z1358⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6270 u40 40) u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z7795 u64 64) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z583 68),(R Z5025 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5571 u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u117 Z2743 117),Z6622,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3758⟩,⟨⟨(R u65 Z845 65),(R (R Z5269 u87 87) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z5721,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),(R (R Z7112 u40 40) u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4212 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4556 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1154,(R Z5398 u112 112),Z1154,Z1154⟩,⟨(R Z2238 u111 111),(R Z5845 u112 112),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7624 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4942 u15 15) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5502,Z1388,Z1388⟩,⟨Z2610,Z6358,Z2610,Z2610⟩,⟨Z3498,(R (R (R Z7833 u40 40) u46 46) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z633 78),(R Z5046 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1680,Z5658,Z1680,Z1680⟩,⟨(R u117 Z2780 117),(R (R Z6666 u40 40) u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3799⟩,⟨⟨Z917,(R (R Z5293 u87 87) u112 112),Z917,Z917⟩,⟨(R u117 Z1917 117),Z5748,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2942 121),(R Z7234 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5328,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1998 u40 40),(R Z5777 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z3012 57),(R Z7419 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4616,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1276 121),Z5429,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2328,Z6050,Z2328,Z2328⟩,⟨(R u124 Z3291 124),(R Z7679 u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4975 u15 15),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1473,Z5538,Z1473,Z1473⟩,⟨(R u124 Z2694 124),(R (R Z6469 u40 40) u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3620⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5221 u87 87),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1782,Z5681,Z1782,Z1782⟩,⟨(R u53 Z2822 53),(R Z6860 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4402,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),Z5357,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2102 57),(R Z5800 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3085 124),(R (R (R Z7476 u40 40) u104 104) u111 111),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z329,Z4692,Z329,Z329⟩,⟨Z1330,(R Z5465 u106 106),Z1330,Z1330⟩,⟨Z2406,Z6198,Z2406,Z2406⟩,⟨Z3357,(R (R Z7731 u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z554 4),(R Z5008 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1558 32),Z5557,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2726 53),(R Z6530 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3712⟩,⟨⟨(R Z756 u111 111),(R (R Z5251 u87 87) u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1817,Z5703,Z1817,Z1817⟩,⟨Z2896,(R (R Z7010 u40 40) u104 104),Z2896,Z2896⟩,(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4500,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5381 u106 106),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2196,Z5826,Z2196,Z2196⟩,⟨(R u124 Z3102 124),(R Z7575 u111 111),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4923 u15 15) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1367,Z5486,Z1367,Z1367⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6302,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R (R (R Z7805 u40 40) u104 104) u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z590 68),(R Z5030 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1605 u87 87),Z5576,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u117 Z2748 117),(R Z6638 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩,⟨⟨Z864,(R (R Z5276 u87 87) u106 106),Z864,Z864⟩,⟨(R u53 Z1879 53),Z5726,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),(R Z7124 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4563 u106 106) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),Z5406,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2242,Z5853,Z2242,Z2242⟩,⟨(R Z3206 u94 94),(R (R Z7637 u40 40) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z436,(R Z4950 u15 15),Z436,Z436⟩,⟨Z1392,Z5521,Z1392,Z1392⟩,⟨Z2635,Z6382,Z2635,Z2635⟩,⟨Z3538,(R (R (R (R Z7837 u40 40) u46 46) u104 104) u111 111),Z3538,Z3538⟩⟩,⟨⟨Z638,(R Z5052 u15 15),Z638,Z638⟩,⟨(R u65 Z1698 65),(R Z5663 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2784 117),(R (R (R Z6672 u40 40) u64 64) u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3808⟩,⟨⟨Z941,(R Z5299 u87 87),Z941,Z941⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5754 u106 106) u112 112),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2946,(R Z7264 u64 64),Z2946,Z2946⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z5332,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2016,(R Z5782 u106 106),Z2016,Z2016⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7431 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4632,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1288,Z5445,Z1288,Z1288⟩,⟨(R Z2344 u111 111),Z6114,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7699 u40 40) u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z531,(R Z4993 u15 15),Z531,Z531⟩,⟨(R Z1497 u94 94),(R Z5543 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u124 Z2700 124),Z6486,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3671⟩,⟨⟨Z732,(R Z5226 u87 87),Z732,Z732⟩,⟨Z1793,Z5686,Z1793,Z1793⟩,⟨(R u117 Z2843 117),(R (R (R Z6873 u40 40) u64 64) u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4413,Z88,Z88⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5362,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2126 121),Z5807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3090 124),(R (R Z7487 u64 64) u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z334,Z4708,Z334,Z334⟩,⟨Z1338,(R Z5469 u106 106),Z1338,Z1338⟩,⟨Z2413,Z6214,Z2413,Z2413⟩,⟨Z3376,(R (R Z7776 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,Z5561,Z1566,Z1566⟩,⟨(R u53 Z2735 53),Z6582,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3726⟩,⟨⟨(R u32 Z778 32),(R Z5259 u87 87),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1833 4),(R (R Z5710 u106 106) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2907,(R (R Z7033 u46 46) u64 64),Z2907,Z2907⟩,(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4524,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,Z5389,Z1132,Z1132⟩,⟨Z2212,Z5831,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7586,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4931 u15 15) u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5490 u112 112),Z1372,Z1372⟩,⟨Z2576,(R (R Z6325 u40 40) u104 104),Z2576,Z2576⟩,⟨Z3445,(R Z7817 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5035 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1611 32),Z5582,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2752 117),(R (R Z6654 u40 40) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩,⟨⟨(R u86 Z891 86),(R Z5283 u87 87),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u117 Z1900 117),(R Z5732 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2934 121),(R (R (R Z7159 u40 40) u46 46) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4574 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5411,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2266 u60 60),Z5859,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3232 u64 64),(R Z7642 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4959 u15 15) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1422,(R Z5525 u112 112),Z1422,Z1422⟩,⟨Z2658,Z6402,Z2658,Z2658⟩,⟨Z3574,(R (R Z7843 u46 46) u111 111),Z3574,Z3574⟩⟩,⟨⟨Z651,(R Z5196 u87 87),Z651,Z651⟩,⟨Z1712,(R Z5667 u106 106),Z1712,Z1712⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6697 u46 46) u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3828⟩,⟨⟨Z958,(R Z5305 u87 87),Z958,Z958⟩,⟨Z1955,(R Z5760 u106 106),Z1955,Z1955⟩,⟨(R u57 Z2954 57),(R (R (R Z7282 u40 40) u64 64) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4328,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),Z5315,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1973 u104 104),(R Z5767 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7291 u64 64) u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4588 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1245 57),(R Z5421 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨Z3244,(R Z7663 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R Z490 u106 106),(R Z4967 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1435 124),Z5531,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2666,(R (R Z6426 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3594,(R (R Z7852 u64 64) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z685 78),(R Z5207 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1760 u106 106),(R Z5673 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2809 53),(R Z6745 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4384 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z5338,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5790,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z3037 121),(R Z7443 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z281,(R Z4656 u112 112),Z281,Z281⟩,⟨Z1302,Z5450,Z1302,Z1302⟩,⟨(R u78 Z2383 78),(R (R Z6146 u40 40) u104 104),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3337,(R Z7708 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z541,(R Z4998 u15 15),Z541,Z541⟩,⟨(R u30 Z1507 30),(R Z5549 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u124 Z2709 124),Z6502,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3680⟩,⟨⟨Z739,(R Z5231 u87 87),Z739,Z739⟩,⟨Z1803,(R Z5692 u112 112),Z1803,Z1803⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z6940 u40 40) u104 104),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4418,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1108 86),Z5371,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2157 u46 46),Z5816,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3095 124),(R Z7536 u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4718,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨(R (R Z2477 u46 46) u64 64),Z6246,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3412,(R Z7788 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5020 u15 15) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1595,(R Z5567 u112 112),Z1595,Z1595⟩,⟨(R u117 Z2740 117),(R (R Z6606 u40 40) u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩,⟨⟨(R u1 Z814 1),(R Z5266 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R Z5718 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2914 57),(R Z7078 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4540,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,Z5395,Z1151,Z1151⟩,⟨Z2224,(R Z5841 u112 112),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7619 u40 40) u46 46) u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4938 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z5497,Z1379,Z1379⟩,⟨Z2602,Z6342,Z2602,Z2602⟩,⟨Z3489,(R Z7823 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5041 u15 15) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5655,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u53 Z2758 53),(R (R (R Z6661 u40 40) u104 104) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩,⟨⟨(R u86 Z903 86),(R Z5288 u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1911 117),Z5742,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2939 121),Z7197,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4354,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R Z5320 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,(R (R Z5772 u106 106) u112 112),Z1977,Z1977⟩,⟨Z2999,(R (R (R Z7385 u40 40) u104 104) u111 111),Z2999,Z2999⟩⟩,⟨⟨Z225,Z4604,Z225,Z225⟩,⟨(R u121 Z1270 121),Z5425,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2320 u46 46),Z5994,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3260 u111 111),(R (R (R Z7675 u40 40) u104 104) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4972 u15 15) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u30 Z1450 30),(R Z5535 u112 112),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2691 u60 60),(R Z6446 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3603⟩,⟨⟨(R u78 Z693 78),(R Z5214 u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1764 u106 106),Z5678,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2819 53),(R Z6828 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4392,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5354,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3041 121),(R Z7464 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z316,(R Z4672 u112 112),Z316,Z316⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨Z2402,Z6178,Z2402,Z2402⟩,⟨Z3352,(R (R (R Z7722 u40 40) u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z546,(R Z5004 u15 15),Z546,Z546⟩,⟨(R u32 Z1554 32),Z5553,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2722 53),Z6514,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3686⟩,⟨⟨(R Z753 u111 111),(R (R Z5248 u87 87) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1814,Z5698,Z1814,Z1814⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z6986 u40 40) u104 104),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4480,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1121 86),(R Z5376 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2162 u46 46),(R Z5822 u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3099 124),Z7567,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4732,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1361,Z5482,Z1361,Z1361⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6272 u40 40) u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R (R Z7797 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z586 68),(R Z5027 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1602 u96 96),Z5572,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u117 Z2744 117),(R Z6626 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5270 u87 87) u106 106) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u104 104),Z5723,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2926 57),(R Z7114 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4560 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,(R Z5399 u112 112),Z1155,Z1155⟩,⟨Z2239,(R Z5848 u112 112),Z2239,Z2239⟩,⟨Z3196,(R (R Z7627 u46 46) u111 111),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z428 65),(R Z4944 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5504,Z1389,Z1389⟩,⟨Z2611,Z6370,Z2611,Z2611⟩,⟨Z3501,(R (R (R Z7834 u40 40) u104 104) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z634 78),(R Z5047 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),Z5659,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2781 117),(R (R Z6668 u40 40) u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3801⟩,⟨⟨Z928,(R (R Z5294 u87 87) u112 112),Z928,Z928⟩,⟨Z1919,Z5749,Z1919,Z1919⟩,⟨(R u121 Z2943 121),(R Z7237 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4368,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z5329,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2000 u40 40),(R Z5778 u106 106),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z3013 57),Z7423,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4620,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u121 Z1277 121),Z5430,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,(R (R Z6078 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3292,(R (R Z7682 u46 46) u111 111),Z3292,Z3292⟩⟩,⟨⟨Z525,(R Z4977 u15 15),Z525,Z525⟩,⟨Z1485,Z5540,Z1485,Z1485⟩,⟨(R u124 Z2697 124),(R (R Z6470 u40 40) u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3627⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5223 u87 87),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1787,Z5682,Z1787,Z1787⟩,⟨(R u117 Z2833 117),(R Z6862 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4404,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z5358,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2121 121),(R Z5801 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3086 124),(R (R (R Z7478 u40 40) u64 64) u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z330 u87 87),Z4696,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R Z1335 u94 94),(R (R Z5466 u106 106) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2407,Z6206,Z2407,Z2407⟩,⟨Z3372,(R (R Z7770 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z555 4),(R Z5010 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1560 32),Z5558,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2728 53),Z6570,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3713⟩,⟨⟨(R Z757 u111 111),(R Z5254 u87 87),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1822 4),Z5704,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2900,(R (R (R Z7023 u40 40) u46 46) u104 104),Z2900,Z2900⟩,(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4512,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5382,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2198,Z5827,Z2198,Z2198⟩,⟨(R u124 Z3103 124),Z7576,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4925 u15 15) u87 87),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1368,Z5487,Z1368,Z1368⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R (R Z7806 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z592 68),(R Z5031 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5577,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u117 Z2749 117),(R Z6642 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩,⟨⟨Z873,(R Z5277 u87 87),Z873,Z873⟩,⟨(R u53 Z1885 53),Z5728,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2931 121),(R (R Z7139 u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4564 u106 106) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),Z5407,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2243,Z5855,Z2243,Z2243⟩,⟨(R Z3208 u94 94),(R Z7639 u46 46),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z440,(R Z4951 u15 15),Z440,Z440⟩,⟨Z1393,(R Z5522 u106 106),Z1393,Z1393⟩,⟨Z2639,(R Z6386 u46 46),Z2639,Z2639⟩,⟨Z3539,(R (R (R (R Z7839 u40 40) u46 46) u64 64) u104 104),Z3539,Z3539⟩⟩,⟨⟨Z639,(R Z5053 u15 15),Z639,Z639⟩,⟨(R u65 Z1700 65),(R Z5664 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2785 117),(R Z6674 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3823⟩,⟨⟨Z945,(R Z5301 u87 87),Z945,Z945⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5755 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2951 57),(R Z7274 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5333 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5784 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7433 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u86 Z264 86),Z4636,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u30 Z1289 30),Z5446,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2345 u111 111),Z6122,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3318,Z7700,Z3318,Z3318⟩⟩,⟨⟨Z532,(R Z4994 u15 15),Z532,Z532⟩,⟨(R Z1498 u94 94),(R (R Z5544 u106 106) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u124 Z2701 124),(R Z6489 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3672⟩,⟨⟨Z733,(R Z5227 u87 87),Z733,Z733⟩,⟨Z1796,(R Z5687 u112 112),Z1796,Z1796⟩,⟨(R u117 Z2844 117),(R Z6875 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4414,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5363 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2128 121),Z5809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3091 124),(R (R Z7516 u40 40) u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4713,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1339 u94 94),(R Z5471 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2415,(R Z6218 u46 46),Z2415,Z2415⟩,⟨Z3382,(R (R Z7782 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5015 u15 15) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1568,Z5562,Z1568,Z1568⟩,⟨(R u53 Z2736 53),(R Z6588 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5260 u87 87),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1834 4),(R Z5713 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2908 u104 104),(R (R Z7035 u64 64) u111 111),(R Z2908 u104 104),(R Z2908 u104 104)⟩,(R Z4106 u15 15)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4528 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R Z5390 u112 112),Z1135,Z1135⟩,⟨Z2215,Z5833,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7599 u40 40) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4932 u15 15) u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R Z5492 u112 112),Z1373,Z1373⟩,⟨Z2581,(R (R Z6326 u40 40) u104 104),Z2581,Z2581⟩,⟨Z3446,(R (R (R Z7819 u40 40) u46 46) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5036 u15 15) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),Z5583,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2753,(R (R Z6656 u40 40) u104 104),Z2753,Z2753⟩,Z3782⟩,⟨⟨(R u86 Z895 86),(R Z5284 u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1903 117),(R Z5734 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2935 121),(R (R (R Z7160 u40 40) u104 104) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4575 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z5413,Z1235,Z1235⟩,⟨(R Z2268 u60 60),Z5862,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3233 u64 64),(R Z7656 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4960 u15 15),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1423,Z5526,Z1423,Z1423⟩,⟨Z2660,Z6406,Z2660,Z2660⟩,⟨Z3575,(R Z7846 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z679 78),(R Z5200 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1729,(R Z5668 u106 106),Z1729,Z1729⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6698 u46 46) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3829⟩,⟨⟨(R Z964 u87 87),(R Z5306 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1967,(R (R Z5761 u106 106) u112 112),Z1967,Z1967⟩,⟨(R u57 Z2955 57),(R Z7283 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4332 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,Z5316,Z970,Z970⟩,⟨(R Z1974 u104 104),(R (R Z5768 u106 106) u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2977 121),(R Z7342 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4592,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),Z5422,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2316 u46 46),Z5958,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3246,(R (R Z7667 u40 40) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z493,(R Z4968 u15 15),Z493,Z493⟩,⟨(R u124 Z1436 124),(R Z5532 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2667,(R (R Z6428 u40 40) u104 104),Z2667,Z2667⟩,Z3596⟩,⟨⟨(R u78 Z687 78),(R Z5208 u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1761,Z5674,Z1761,Z1761⟩,⟨(R u53 Z2810 53),(R Z6761 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5339,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2029 u111 111),Z5791,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3038 121),(R (R Z7455 u40 40) u104 104),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4658 u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u30 Z1305 30),Z5452,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u78 Z2384 78),Z6150,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3339,(R Z7715 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z543,(R Z5000 u15 15),Z543,Z543⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5550 u106 106),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u124 Z2710 124),(R (R Z6509 u40 40) u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3682⟩,⟨⟨Z743,(R Z5233 u87 87),Z743,Z743⟩,⟨Z1805,Z5694,Z1805,Z1805⟩,⟨(R Z2881 u64 64),Z6964,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4419,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1114 86),Z5372,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2158 u46 46),(R Z5817 u112 112),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3096 124),(R (R (R Z7556 u40 40) u64 64) u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4720,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6258,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3413,(R (R Z7791 u46 46) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z580 68),(R Z5021 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1598,(R Z5568 u112 112),Z1598,Z1598⟩,⟨(R u117 Z2741 117),(R (R Z6608 u40 40) u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5267 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z5719,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2917 57),(R (R Z7089 u40 40) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4548,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1152,Z5396,Z1152,Z1152⟩,⟨(R Z2236 u111 111),(R Z5842 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7620 u40 40) u104 104) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4940 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5498,Z1384,Z1384⟩,⟨Z2607,(R Z6346 u64 64),Z2607,Z2607⟩,⟨Z3493,(R (R Z7827 u46 46) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z631 78),(R Z5043 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1623 32),(R Z5656 u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2759 53),(R (R (R Z6662 u40 40) u104 104) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3792⟩,⟨⟨(R u86 Z908 86),(R Z5290 u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1913 117),Z5743,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2940 121),(R Z7224 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z5325,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1990,(R (R Z5773 u106 106) u112 112),Z1990,Z1990⟩,⟨(R u57 Z3010 57),(R (R (R Z7387 u40 40) u64 64) u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z228,Z4606,Z228,Z228⟩,⟨(R u121 Z1271 121),Z5426,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2321,(R (R Z6006 u40 40) u104 104),Z2321,Z2321⟩,⟨(R Z3261 u111 111),(R (R Z7676 u40 40) u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z517,(R Z4973 u15 15),Z517,Z517⟩,⟨(R u30 Z1453 30),Z5536,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2692 u60 60),Z6450,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3617⟩,⟨⟨(R u78 Z696 78),(R Z5218 u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨(R u53 Z2820 53),(R (R Z6833 u40 40) u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4394 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),Z5355,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2095 57),(R Z5796 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3083 124),(R Z7467 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z322,Z4686,Z322,Z322⟩,⟨Z1328,Z5462,Z1328,Z1328⟩,⟨Z2403,Z6182,Z2403,Z2403⟩,⟨Z3353,(R (R Z7727 u46 46) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5005 u15 15) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1555 32),Z5554,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2724 53),(R Z6518 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3707⟩,⟨⟨(R Z754 u111 111),(R Z5249 u87 87),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨Z2890,(R (R Z7003 u40 40) u104 104),Z2890,Z2890⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4484,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5378 u106 106),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨(R u124 Z3100 124),Z7569,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4921 u15 15) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,Z5483,Z1363,Z1363⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6274,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R (R Z7803 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z587 68),(R Z5028 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5573,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u117 Z2745 117),(R (R Z6630 u40 40) u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3761⟩,⟨⟨(R u65 Z851 65),(R (R Z5273 u87 87) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨(R u57 Z2928 57),(R (R Z7122 u40 40) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4228 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4561 u106 106) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5401 u112 112),Z1182,Z1182⟩,⟨(R Z2240 u111 111),(R Z5849 u112 112),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3198,(R (R Z7629 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4945 u15 15) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5505,Z1390,Z1390⟩,⟨Z2623,(R (R Z6378 u40 40) u104 104),Z2623,Z2623⟩,⟨Z3503,(R (R Z7835 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z635 78),(R Z5049 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2782 117),(R (R (R Z6669 u40 40) u64 64) u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3803⟩,⟨⟨Z935,(R (R Z5296 u87 87) u112 112),Z935,Z935⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u121 Z2944 121),(R Z7245 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z5330 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2001 u40 40),(R Z5779 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z3014 57),(R (R Z7428 u40 40) u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4624 u112 112),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1279 121),Z5443,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,(R (R Z6080 u40 40) u104 104),Z2339,Z2339⟩,⟨(R u124 Z3295 124),(R (R Z7684 u46 46) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z526,(R Z4978 u15 15),Z526,Z526⟩,⟨(R Z1495 u94 94),Z5541,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2698,(R (R Z6472 u40 40) u104 104),Z2698,Z2698⟩,Z3642⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5224 u87 87),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1788,Z5683,Z1788,Z1788⟩,⟨(R u117 Z2834 117),(R (R (R Z6870 u40 40) u46 46) u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4406,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5359,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2123 121),Z5805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3088 124),(R (R Z7483 u46 46) u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z332 u87 87),Z4702,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R Z1336 u94 94),(R Z5467 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2409,(R (R Z6210 u40 40) u104 104),Z2409,Z2409⟩,⟨Z3373,(R Z7772 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z557 4),(R Z5011 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1562 32),(R Z5559 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2729 53),(R (R Z6578 u40 40) u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩,⟨⟨Z758,(R Z5256 u87 87),Z758,Z758⟩,⟨(R u4 Z1827 4),Z5707,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2903,(R (R (R Z7024 u40 40) u104 104) u111 111),Z2903,Z2903⟩,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4516 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5383 u112 112),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2207,Z5828,Z2207,Z2207⟩,⟨(R u124 Z3104 124),Z7579,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z387,(R (R Z4929 u15 15) u87 87),Z387,Z387⟩,⟨Z1369,(R Z5488 u112 112),Z1369,Z1369⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6314,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,(R Z7809 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z5032 u15 15),Z599,Z599⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5579,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u117 Z2750 117),Z6646,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩,⟨⟨(R Z885 u22 22),(R (R Z5278 u87 87) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1888 53),Z5730,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2932 121),(R Z7142 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4247 u87 87)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4572 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1221 86),Z5408,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2253,Z5856,Z2253,Z2253⟩,⟨(R Z3209 u94 94),(R Z7640 u111 111),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z450,(R Z4952 u15 15),Z450,Z450⟩,⟨Z1394,Z5523,Z1394,Z1394⟩,⟨Z2645,Z6394,Z2645,Z2645⟩,⟨Z3540,(R (R (R Z7840 u40 40) u104 104) u111 111),Z3540,Z3540⟩⟩,⟨⟨Z640,(R Z5056 u15 15),Z640,Z640⟩,⟨(R u65 Z1703 65),(R (R Z5665 u106 106) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6678 u111 111),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3826⟩,⟨⟨Z947,(R Z5302 u87 87),Z947,Z947⟩,⟨(R Z1949 u46 46),(R Z5757 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2952 57),(R (R (R Z7279 u40 40) u46 46) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z5334,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5785 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7438 u40 40) u104 104),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4644,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u30 Z1294 30),(R Z5447 u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2346,Z6126,Z2346,Z2346⟩,⟨Z3323,(R Z7701 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z535,(R (R Z4995 u15 15) u112 112),Z535,Z535⟩,⟨Z1499,(R Z5545 u106 106),Z1499,Z1499⟩,⟨(R u124 Z2703 124),(R Z6490 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3674⟩,⟨⟨Z734,(R (R Z5228 u87 87) u112 112),Z734,Z734⟩,⟨Z1797,(R Z5688 u112 112),Z1797,Z1797⟩,⟨(R u117 Z2846 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4415,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z5365,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2131 u106 106),Z5810,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3092 124),(R Z7518 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4714,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1340 u94 94),(R Z5472 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2418,(R Z6222 u111 111),Z2418,Z2418⟩,⟨Z3384,(R (R (R Z7783 u40 40) u46 46) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5016 u15 15) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,Z5564,Z1571,Z1571⟩,⟨(R u117 Z2737 117),(R Z6590 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩,⟨⟨(R u78 Z785 78),(R (R Z5261 u87 87) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1838 4),(R Z5715 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2909 u104 104),Z7038,(R Z2909 u104 104),(R Z2909 u104 104)⟩,(R Z4108 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4532,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,Z5391,Z1137,Z1137⟩,⟨Z2217,Z5834,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7602 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4935 u15 15) u87 87),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1374,(R Z5493 u112 112),Z1374,Z1374⟩,⟨Z2582,(R (R Z6328 u40 40) u104 104),Z2582,Z2582⟩,⟨Z3471,(R (R (R Z7820 u40 40) u104 104) u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z5037 u15 15) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1614 32),Z5586,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2754 53),(R (R (R Z6657 u40 40) u46 46) u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩,⟨⟨(R u86 Z897 86),(R (R Z5285 u87 87) u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1905 117),(R Z5736 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2936 121),(R (R (R Z7162 u40 40) u64 64) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4576 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),Z5414,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2276 124),Z5864,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3234 u64 64),(R Z7657 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z469,(R Z4962 u15 15),Z469,Z469⟩,⟨(R u124 Z1424 124),Z5527,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2661,Z6414,Z2661,Z2661⟩,⟨Z3577,(R (R Z7847 u64 64) u111 111),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5201 u87 87) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1739,(R Z5670 u106 106),Z1739,Z1739⟩,⟨Z2806,(R Z6710 u64 64),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R Z966 u87 87),(R Z5308 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1968,(R Z5763 u106 106),Z1968,Z1968⟩,⟨(R u57 Z2956 57),(R (R Z7287 u46 46) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4340,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5317 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1975,(R (R Z5769 u106 106) u112 112),Z1975,Z1975⟩,⟨(R u121 Z2979 121),(R Z7367 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4596 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1265 121),Z5423,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2318 u46 46),Z5974,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3258 u111 111),(R (R Z7673 u40 40) u104 104),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z503,(R Z4970 u15 15),Z503,Z503⟩,⟨(R Z1441 u96 96),Z5533,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2678,(R Z6434 u46 46),Z2678,Z2678⟩,Z3601⟩,⟨⟨(R u78 Z689 78),(R Z5210 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1762 u106 106),Z5675,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2817 53),(R (R Z6787 u40 40) u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5352,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R Z7457 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4660 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1316,Z5453,Z1316,Z1316⟩,⟨(R u78 Z2394 78),Z6162,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3341,(R (R (R Z7719 u40 40) u46 46) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z544,(R Z5001 u15 15),Z544,Z544⟩,⟨(R u30 (R (R Z1525 u14 14) u22 22) 30),Z5551,(R u30 (R (R Z1525 u14 14) u22 22) 30),(R u30 (R (R Z1525 u14 14) u22 22) 30)⟩,⟨Z2715,(R (R Z6510 u40 40) u104 104),Z2715,Z2715⟩,Z3683⟩,⟨⟨Z745,(R Z5234 u87 87),Z745,Z745⟩,⟨Z1808,Z5696,Z1808,Z1808⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z6976 u40 40) u104 104),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4420,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1115 86),(R Z5374 u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2159 u46 46),(R Z5819 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3097 124),(R Z7558 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4730,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1355,Z5480,Z1355,Z1355⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6262,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3415,(R (R Z7793 u46 46) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5022 u15 15) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5570 u112 112),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u117 Z2742 117),Z6611,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R (R Z5268 u87 87) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z5720,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2920 57),(R Z7091 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4552,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R Z5397 u112 112),Z1153,Z1153⟩,⟨(R Z2237 u111 111),(R Z5843 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,(R (R (R Z7622 u40 40) u64 64) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z424 65),(R Z4941 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5501,Z1386,Z1386⟩,⟨Z2608,Z6350,Z2608,Z2608⟩,⟨Z3495,(R (R Z7831 u64 64) u111 111),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z632 78),(R Z5045 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5657,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2761 53),(R (R (R Z6664 u40 40) u104 104) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3793⟩,⟨⟨Z914,(R Z5291 u87 87),Z914,Z914⟩,⟨(R u117 Z1914 117),Z5745,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2941 121),(R (R Z7232 u40 40) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5326,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1995,(R Z5775 u106 106),Z1995,Z1995⟩,⟨(R u57 Z3011 57),(R (R Z7394 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4608,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1274 121),Z5427,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2326,(R (R Z6008 u40 40) u104 104),Z2326,Z2326⟩,⟨(R Z3263 u111 111),(R (R (R Z7677 u40 40) u64 64) u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4974 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u30 Z1455 30),Z5537,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2693,Z6462,Z2693,Z2693⟩,Z3619⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5220 u87 87),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1773,(R Z5680 u112 112),Z1773,Z1773⟩,⟨(R u53 Z2821 53),(R (R Z6850 u40 40) u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5356 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2100 57),(R Z5798 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3084 124),(R (R (R Z7475 u40 40) u46 46) u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z328 u87 87),Z4690,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1329,Z5463,Z1329,Z1329⟩,⟨Z2404,Z6190,Z2404,Z2404⟩,⟨Z3355,(R (R Z7729 u46 46) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z551 4),(R Z5007 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1557 32),Z5555,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2725 53),Z6526,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3710⟩,⟨⟨(R Z755 u111 111),(R Z5250 u87 87),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1816,Z5701,Z1816,Z1816⟩,⟨Z2894,(R Z7006 u111 111),Z2894,Z2894⟩,(R Z4058 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4488 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5380 u106 106),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2194,Z5824,Z2194,Z2194⟩,⟨(R u124 Z3101 124),(R Z7574 u46 46),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4922 u15 15) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,Z5484,Z1364,Z1364⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R (R (R Z7804 u40 40) u46 46) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5029 u15 15) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5575,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩,⟨⟨Z859,(R (R Z5275 u87 87) u106 106),Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z5725 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2929 57),Z7123,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4238 u87 87)⟩⟩,⟨⟨⟨Z175,(R (R Z4562 u106 106) u112 112),Z175,Z175⟩,⟨(R u32 Z1191 32),(R Z5402 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2241 u111 111),(R Z5852 u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3205,(R (R Z7631 u64 64) u111 111),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z431 65),(R Z4948 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5508,Z1391,Z1391⟩,⟨Z2634,(R (R Z6380 u40 40) u104 104),Z2634,Z2634⟩,⟨Z3536,(R (R (R Z7836 u40 40) u64 64) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z637,(R Z5050 u15 15),Z637,Z637⟩,⟨(R u65 Z1694 65),Z5662,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z6670 u40 40) u64 64) u104 104),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3806⟩,⟨⟨Z938,(R (R Z5297 u87 87) u112 112),Z938,Z938⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5753 u106 106),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2945 121),(R (R Z7259 u40 40) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z5331,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,(R Z5781 u106 106),Z2003,Z2003⟩,⟨(R u57 Z3015 57),(R Z7430 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u86 Z257 86),Z4628,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u121 Z1280 121),(R Z5444 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u111 111),Z6110,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u124 Z3301 124),(R (R Z7686 u64 64) u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z529,(R (R Z4992 u15 15) u106 106),Z529,Z529⟩,⟨(R Z1496 u94 94),(R Z5542 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2699,Z6474,Z2699,Z2699⟩,Z3647⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5225 u87 87) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1792,Z5685,Z1792,Z1792⟩,⟨(R u117 Z2835 117),(R (R (R Z6871 u40 40) u104 104) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4408,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5361,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2125 121),Z5806,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3089 124),(R (R Z7485 u46 46) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z333 u87 87),Z4706,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R Z1337 u94 94),(R Z5468 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2412,(R (R Z6212 u40 40) u104 104),Z2412,Z2412⟩,⟨Z3375,(R Z7773 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5013 u15 15) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,Z5560,Z1564,Z1564⟩,⟨(R u53 Z2731 53),(R (R Z6580 u40 40) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3721⟩,⟨⟨(R u32 Z777 32),(R Z5257 u87 87),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1828 4),(R Z5709 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2906 u104 104),(R (R (R Z7026 u40 40) u64 64) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R (R Z4096 u15 15) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4520,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1131,Z5388,Z1131,Z1131⟩,⟨Z2210,Z5830,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7585 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4930 u15 15) u87 87) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5489 u112 112),Z1370,Z1370⟩,⟨Z2560,Z6318,Z2560,Z2560⟩,⟨Z3443,(R (R Z7812 u46 46) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z619,(R Z5034 u15 15),Z619,Z619⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5580,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u117 Z2751 117),(R (R Z6653 u40 40) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩,⟨⟨(R Z887 u22 22),(R Z5281 u87 87),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u53 Z1891 53),Z5731,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2933 121),(R Z7144 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4573 u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1224 86),Z5410,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2255,Z5858,Z2255,Z2255⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩,⟨⟨(R Z461 u14 14),(R Z4954 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1395 32),Z5524,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2649,(R Z6398 u64 64),Z2649,Z2649⟩,⟨Z3543,(R (R (R (R Z7841 u40 40) u64 64) u104 104) u111 111),Z3543,Z3543⟩⟩,⟨⟨Z641,(R Z5194 u87 87),Z641,Z641⟩,⟨Z1706,(R Z5666 u106 106),Z1706,Z1706⟩,⟨(R u117 Z2787 117),Z6682,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3827⟩,⟨⟨Z952,(R Z5303 u87 87),Z952,Z952⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5759 u106 106),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2953 57),(R (R (R Z7280 u40 40) u104 104) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4380,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z5335,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2026 u104 104),(R Z5788 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7440 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z269 78),Z4648,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u30 Z1299 30),Z5448,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2347 u111 111),Z6134,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3331,(R Z7702 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z538,(R Z4996 u15 15),Z538,Z538⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5546 u106 106),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u124 Z2706 124),(R Z6492 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3675⟩,⟨⟨Z736,(R Z5229 u87 87),Z736,Z736⟩,⟨Z1799,(R Z5689 u112 112),Z1799,Z1799⟩,⟨(R Z2857 u87 87),(R Z6898 u111 111),(R Z2857 u87 87),(R Z2857 u87 87)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4416,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5366 u112 112),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2138,Z5812,Z2138,Z2138⟩,⟨(R u124 Z3093 124),(R (R Z7533 u40 40) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4715,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1341,Z5473,Z1341,Z1341⟩,⟨Z2461,Z6226,Z2461,Z2461⟩,⟨Z3385,(R (R (R Z7784 u40 40) u104 104) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5017 u15 15) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1591,Z5565,Z1591,Z1591⟩,⟨(R u117 Z2738 117),Z6594,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩,⟨⟨(R u78 Z786 78),(R Z5263 u87 87),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1848 68),(R Z5716 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2910 u104 104),Z7048,(R Z2910 u104 104),(R Z2910 u104 104)⟩,(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4536,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1143,Z5392,Z1143,Z1143⟩,⟨Z2219,Z5837,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4936 u15 15) u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨Z2584,Z6330,Z2584,Z2584⟩,⟨Z3472,(R (R Z7821 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z5038 u15 15) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5653 u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u53 Z2755 53),(R (R (R Z6658 u40 40) u46 46) u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩,⟨⟨Z899,(R Z5286 u87 87),Z899,Z899⟩,⟨(R u117 Z1907 117),(R Z5737 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2937 121),(R (R Z7167 u46 46) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4582 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z5417,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2278 124),Z5865,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3235 u64 64),(R Z7659 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4964 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1429 124),Z5528,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2663,Z6418,Z2663,Z2663⟩,⟨Z3579,(R (R Z7849 u46 46) u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z682 78),(R Z5204 u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1744,(R Z5671 u106 106),Z1744,Z1744⟩,⟨(R u53 Z2807 53),(R (R Z6725 u40 40) u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3831⟩,⟨⟨Z967,(R Z5309 u87 87),Z967,Z967⟩,⟨(R Z1971 u104 104),(R Z5764 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7289 u46 46) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,Z4316⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31144 ok31144)
