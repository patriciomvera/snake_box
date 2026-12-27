import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s23417 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026932874152804428) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 117655261151318) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 1153003977508569102) (lf 1679563) (lf 1679563)) (node (lf 8523800679) (lf 1153035866567475262) (lf 8523800679) (lf 8523800679))) (node (node (lf 1006739467) (lf 1026907583170740254) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 124806381305876) (lf 34637770711055) (lf 34637770711055)) (node (lf 14765719748) (lf 936839987327189012) (lf 14765719748) (lf 14765719748)) (lf 3195149)) (node (node (lf 1237015) (lf 837768490630168628) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1022438072832983078) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288929) (lf 1153049058022850582) (lf 6510288929) (lf 6510288929)) (lf 3457357)) (node (node (lf 4228128799) (lf 13690994764) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 1044912086343385100) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958115) (lf 140751447654432) (lf 1958115) (lf 1958115)) (lf 86870479077406))) (node (node (node (lf 1335435) (lf 117656804786262) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 9371981942711529554020) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 990869989521358862) (lf 121509793849485) (lf 121509793849485)) (lf 141303956054201)) (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 1022424877619511318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14497276102) (lf 140750105313300) (lf 14497276102) (lf 14497276102)) (lf 3326231)) (node (node (lf 3825410069) (lf 927840485727911988) (lf 3825410069) (lf 3825410069)) (node (lf 136351858360472) (lf 1022438074040942648) (lf 136351858360472) (lf 136351858360472)) (node (lf 128108474179749) (lf 1153025968546758682) (lf 128108474179749) (lf 128108474179749)) (lf 3391845)) (node (node (lf 104464276209814) (lf 136353804124246) (lf 104464276209814) (lf 104464276209814)) (node (lf 97926681079912863791333380) (lf 936825693675978764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389500973) (lf 1153035864822644772) (lf 8389500973) (lf 8389500973)) (lf 95666437881902))) (node (node (node (lf 188423) (lf 126452763590758) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 1022408384273760268) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 1153029266276384782) (lf 5436465167) (lf 5436465167)) (lf 141304224653533)) (node (node (lf 113811198828687) (lf 7527082325669036064814) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318457409680) (lf 124805575901216) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711884953) (lf 6493947550754970746902) (lf 16711884953) (lf 16711884953)) (lf 3359023)) (node (node (lf 12550627467) (lf 113256140750902) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844155546) (lf 1022435875822960708) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1071983720075411622) (lf 828759092217905184) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408241)) (node (node (lf 88255274414891845003001860) (lf 138553901154406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 8117396131735627300876) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927727) (lf 7674728336952530599984) (lf 7449927727) (lf 7449927727)) (lf 8926396470))) (node (node (node (lf 1187975) (lf 837756398552432670) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 1022408384407977998) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 1044919782924828692) (lf 62128917192783) (lf 62128917192783)) (lf 141304291885304)) (node (node (lf 5436219409) (lf 139649654702126) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 1022420480512458788) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272591) (lf 7010510428015306260502) (lf 6510272591) (lf 6510272591)) (lf 3227961)) (node (node (lf 6241394701) (lf 12483166266) (lf 6241394701) (lf 6241394701)) (node (lf 139100906021037) (lf 1044959922884509788) (lf 139100906021037) (lf 139100906021037)) (node (lf 1049465172316979368) (lf 936852081955274784) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441021)) (node (node (lf 88859811120682653817520134) (lf 8486529206778466173004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 675618010907705358) (lf 7047094345) (lf 7047094345)) (node (lf 958515) (lf 8117423177522647384120) (lf 958515) (lf 958515)) (lf 14362402902)))) (node (node (node (node (lf 286727) (lf 1144026464598868044) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 1035953265466703968) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 6936669404126758780942) (lf 13893197963) (lf 13893197963)) (node (lf 7986798647) (lf 1153035866970128452) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476770955) (lf 1144001175227203614) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 124807723646996) (lf 97318524510351) (lf 97318524510351)) (node (lf 14765719748) (lf 936845484885409812) (lf 14765719748) (lf 14765719748)) (lf 3260687)) (node (node (lf 84023517546408279848181766) (lf 112162266251316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 1022420481317765168) (lf 1515577) (lf 1515577)) (node (lf 12986944727638820388896) (lf 855768595756744730) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293521)) (node (node (lf 34636696870927) (lf 136353133035596) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551768223) (lf 7674521151578461880332) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859755) (lf 140753058463776) (lf 1859755) (lf 1859755)) (lf 918828890909671468))) (node (node (node (lf 1597603) (lf 125353386082400) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 9372063007504822370404) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 7305658328797149446158) (lf 121510062301325) (lf 121510062301325)) (lf 140754200232120)) (node (node (lf 918828891648401540) (lf 11543511084) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672361) (lf 1044959918186889238) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 936856480001851412) (lf 1777753) (lf 1777753)) (lf 3326241)) (node (node (lf 5973155865) (lf 12482723894) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 1022425979681292348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1044961022799544484) (lf 1153049058291286042) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408231)) (node (node (lf 6509830175) (lf 15435874400) (lf 6509830175) (lf 6509830175)) (node (lf 125907840344261) (lf 140746883858444) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 7674674288259443916838) (lf 15906676909) (lf 15906676909)) (lf 918833288956182580))) (node (node (node (lf 1237127) (lf 138547391594608) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1022424876948422668) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 1153040261392826382) (lf 131405666967751) (lf 131405666967751)) (lf 140754468831420)) (node (node (lf 7600842271574581174406) (lf 95663954509870) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3691421747) (lf 124807186710560) (lf 3691421747) (lf 3691421747)) (node (lf 1802394) (lf 1153006177068728342) (lf 1802394) (lf 1802394)) (lf 3522863)) (node (node (lf 4093911067) (lf 126450683084854) (lf 4093911067) (lf 4093911067)) (node (lf 33539064504365) (lf 1022431477910601798) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 972874282441244704) (lf 66528037642343) (lf 66528037642343)) (lf 3359091)) (node (node (lf 125906229436579) (lf 17046683760) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 8117414146134136815628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718439) (lf 1153030368069730352) (lf 17114718439) (lf 17114718439)) (lf 12483354682))) (node (node (node (lf 1187973) (lf 117658348077086) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 1022425976594284558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 96760244731924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249042680)) (node (node (lf 11879456909) (lf 7896134300734210031662) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 1022438072698765348) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510207007) (lf 7674638250666331865110) (lf 6510207007) (lf 6510207007)) (lf 3391803)) (node (node (lf 6241624085) (lf 918836585008037946) (lf 6241624085) (lf 6241624085)) (node (lf 138551150198956) (lf 639588115048153100) (lf 138551150198956) (lf 138551150198956)) (node (lf 909421) (lf 140750105313312) (lf 909421) (lf 909421)) (lf 3383707)) (node (node (lf 783718705347707014) (lf 9298276018015710412876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 846754799297921038) (lf 14564270279) (lf 14564270279)) (node (lf 111830139851395718072385586) (lf 1153025970828460092) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15301910628)))) (node (node (node (node (lf 286739) (lf 113258758144078) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 126451354222688) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 747675606019473422) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500640313) (lf 8117540284307098763344) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624270987) (lf 9371981904228622581790) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 124809334456340) (lf 131404458762415) (lf 131404458762415)) (node (lf 5973401671) (lf 936849882931986452) (lf 5973401671) (lf 5973401671)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 125356405981236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511308765289750265880) (lf 1044959919931719728) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892579) (lf 1044919782924877850) (lf 1892579) (lf 1892579)) (lf 3227993)) (node (node (lf 2080563215) (lf 13825212494) (lf 2080563215) (lf 2080563215)) (node (lf 139650795946142) (lf 7674539165976971395084) (lf 139650795946142) (lf 139650795946142)) (node (lf 7584194661) (lf 7231916400593078714404) (lf 7584194661) (lf 7584194661)) (lf 94565516541959))) (node (node (node (lf 172037) (lf 139647037456480) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 9372063008604333998182) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 7674638246268285353998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1040507)) (node (node (lf 81605370651179753903570950) (lf 139649520484396) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11216124826914795126800) (lf 1022418280818081818) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103972048137830297584074776) (lf 990906273405468692) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162407)) (node (node (lf 1269787) (lf 14362001462) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 1044959920737026108) (lf 105016045559987) (lf 105016045559987)) (node (lf 108203214782563847118798918) (lf 936838887815544864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211625)) (node (node (lf 12013838499) (lf 17046683744) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 6936723446222775697420) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135037413527748780) (lf 7674701309857208188966) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 1116991671687872519))) (node (node (node (lf 204807) (lf 95668115193886) (lf 204807) (lf 204807)) (node (lf 95119232770189) (lf 1022438071088152588) (lf 95119232770189) (lf 95119232770189)) (node (lf 936862535504150670) (lf 828744798566531092) (lf 936862535504150670) (lf 936862535504150670)) (lf 14093884496544902529086)) (node (node (lf 2214731791) (lf 112161863598126) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 124808529051680) (lf 12148170915) (lf 12148170915)) (node (lf 1810525) (lf 846759197344530454) (lf 1810525) (lf 1810525)) (lf 3309873)) (node (node (lf 6241345557) (lf 1035953265466703926) (lf 6241345557) (lf 6241345557)) (node (lf 68723570860077) (lf 140752723689542) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500738601) (lf 846777889042399264) (lf 66527500738601) (lf 66527500738601)) (lf 3408249)) (node (node (lf 6641602578041397330052) (lf 8412643151291691417676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 1153030365653811212) (lf 4899528773) (lf 4899528773)) (node (lf 17114718383) (lf 1153035865627951152) (lf 17114718383) (lf 17114718383)) (lf 1026922978548154426))) (node (node (node (lf 1253521) (lf 136350046027806) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 1022438071222370318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858316945) (lf 114354578259988) (lf 114912858316945) (lf 114912858316945)) (lf 3547567)) (node (node (lf 1204243) (lf 1026916379263762478) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 1022418281623388198) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8523538463) (lf 7674692293861860409366) (lf 8523538463) (lf 8523538463)) (lf 3350935)) (node (node (lf 18144022454287) (lf 927843785336537146) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576148527) (lf 747674506507747340) (lf 34638576148527) (lf 34638576148527)) (node (lf 909355) (lf 936856480001851424) (lf 909355) (lf 909355)) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 1026933971449806926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 675618011578810382) (lf 15638012101) (lf 15638012101)) (node (lf 8121131109) (lf 1153030368875036732) (lf 8121131109) (lf 8121131109)) (lf 16643981319)))) (node (node (node (node (lf 1335429) (lf 1144027564110495822) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 139646433362016) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 855761998686978062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13872496543862660726840) (lf 1153049061915164752) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5167751181) (lf 7895990184446622285868) (lf 5167751181) (lf 5167751181)) (node (lf 131404458746023) (lf 124804636344342) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106488855) (lf 855787287454646292) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 1677910037) (lf 138550545711156) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 1022424879901212728) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 8117396139432208695322) (lf 57731139018789) (lf 57731139018789)) (lf 3162463)) (node (node (lf 105014032031895) (lf 138552290541646) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624729795) (lf 792710503452639244) (lf 13624729795) (lf 13624729795)) (node (lf 8389501029) (lf 8560118002699601379364) (lf 8389501029) (lf 8389501029)) (lf 11678031918))) (node (node (node (lf 1351813) (lf 1117018060839911524) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 1022399588180606988) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 7010609502809062080526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 14020088513050675347516)) (node (node (lf 113810124972175) (lf 1135001672419639340) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524526737) (lf 1022431474957811738) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384921) (lf 1044956066809085972) (lf 14564384921) (lf 14564384921)) (lf 3309863)) (node (node (lf 102815008776331) (lf 16912449590) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911276699) (lf 1044959920871243838) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143297191) (lf 828753594659684384) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8117360102938608271372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584211023) (lf 1153022671488221232) (lf 7584211023) (lf 7584211023)) (lf 112159112134710))) (node (node (node (lf 335889) (lf 86867861487646) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 1022399588314824718) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071970524325265550) (lf 828746997589819412) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 140754603065534)) (node (node (lf 3288473613) (lf 125356003328046) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 17181728800) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8389369933) (lf 972859988789952534) (lf 8389369933) (lf 8389369933)) (lf 3424567)) (node (node (lf 2214764557) (lf 117660227125306) (lf 2214764557) (lf 2214764557)) (node (lf 8389107765) (lf 140751447810128) (lf 8389107765) (lf 8389107765)) (node (lf 136904835899593) (lf 1044936275599491104) (lf 136904835899593) (lf 136904835899593)) (lf 3219847)) (node (node (lf 1368103) (lf 1026932871938179148) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1153040261258608652) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992464) (lf 7674692312553558081592) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13691297868))) (node (node (node (lf 1646745) (lf 7896134291938117009438) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 124804904730644) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912791199888) (lf 17180131348) (lf 114912791199888) (lf 114912791199888)) (lf 3227913)) (node (node (lf 12013723795) (lf 8486529190285791756334) (lf 12013723795) (lf 12013723795)) (node (lf 103366442524836) (lf 1022425978204897318) (lf 103366442524836) (lf 103366442524836)) (node (lf 6510321753) (lf 1153025968278323222) (lf 6510321753) (lf 6510321753)) (lf 3162439)) (node (node (lf 34636831121431) (lf 1135009369001033786) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216705583) (lf 855760899175251980) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958125) (lf 972886377069330464) (lf 1958125) (lf 1958125)) (lf 10604290078)) (node (node (lf 3825541159) (lf 1144027563506270286) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 6936651389728249266190) (lf 1663051) (lf 1663051)) (node (lf 7852564533) (lf 1153040264479834172) (lf 7852564533) (lf 7852564533)) (lf 17046757502))))) (node (node (node (node (node (lf 548869) (lf 112159112429644) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 1135024762163822678) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 693632410088325134) (lf 13758980235) (lf 13758980235)) (node (lf 8523800663) (lf 8560280146579838173246) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812062219) (lf 1035914782559698974) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 124806918242324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1802456) (lf 828759092217905172) (lf 1802456) (lf 1802456)) (lf 3162383)) (node (node (lf 47832447049751) (lf 12080037940) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 1044959919260631078) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223393) (lf 792718200034033690) (lf 6510223393) (lf 6510223393)) (lf 3457359)) (node (node (lf 17044242358287) (lf 125358016593996) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911243935) (lf 140746883760140) (lf 105015911243935) (lf 105015911243935)) (node (lf 1958091) (lf 140751984590880) (lf 1958091) (lf 1958091)) (lf 837764097616855084))) (node (node (node (lf 1597579) (lf 1144031962157006934) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 1135032458745348196) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1044913185855111182) (lf 121510062301381) (lf 121510062301381)) (lf 136904835801273)) (node (node (lf 774698310208405636) (lf 837764095133827116) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 1022425977131155478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14497276054) (lf 936853181466918932) (lf 14497276054) (lf 14497276054)) (lf 3178785)) (node (node (lf 5972893717) (lf 98963563479092) (lf 5972893717) (lf 5972893717)) (node (lf 1116994424494424216) (lf 1044959920468590648) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1062977070778040516) (lf 1153035864151556122) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424613)) (node (node (lf 104464276209806) (lf 138552827412566) (lf 104464276209806) (lf 104464276209806)) (node (lf 13758931139) (lf 972854491231813644) (lf 13758931139) (lf 13758931139)) (node (lf 7315497005) (lf 6789194543922755797030) (lf 7315497005) (lf 7315497005)) (lf 95666572099630))) (node (node (node (lf 319495) (lf 1117019159478976517) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1022413881831981068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302181903) (lf 1153030365788028942) (lf 5302181903) (lf 5302181903)) (lf 141304224653501)) (node (node (lf 6420178585566483398790) (lf 7896017207143898185774) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318457376912) (lf 124805710135328) (lf 97318457376912) (lf 97318457376912)) (node (lf 1117012018962432152) (lf 6936669408524805292054) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3408175)) (node (node (lf 837756402512576650) (lf 117654187327542) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 846779546229620890) (lf 1022438074846249028) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1908841) (lf 846773490995822624) (lf 1908841) (lf 1908841)) (lf 3441009)) (node (node (lf 88255274414894044227608580) (lf 139653412798566) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 1153022669072302092) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735119) (lf 8560172052492199690288) (lf 8523735119) (lf 8523735119)) (lf 136348368306230))) (node (node (node (lf 1253511) (lf 9297996769550045495326) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 1022413881966198798) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 140747823333396) (lf 62127843418185) (lf 62127843418185)) (lf 141304291885304)) (node (node (lf 9731956877) (lf 7600977388355065577518) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 1022421580024102948) (lf 33538661720085) (lf 33538661720085)) (node (lf 8523620439) (lf 7305658333195195957270) (lf 8523620439) (lf 8523620439)) (lf 3277113)) (node (node (lf 6241624097) (lf 138550948364346) (lf 6241624097) (lf 6241624097)) (node (lf 139100905971885) (lf 140752723869788) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150634525732254580904) (lf 972880879511109664) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473789)) (node (node (lf 88859811120685952419553286) (lf 9298185946023162839116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 693632409685622798) (lf 7047159881) (lf 7047159881)) (node (lf 974947) (lf 1153025970560024632) (lf 974947) (lf 974947)) (lf 1089632)))) (node (node (node (node (lf 155659) (lf 963883578881130574) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 125351842578528) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 7010456380421731205134) (lf 1663171) (lf 1663171)) (node (lf 7986667575) (lf 1153049061109858372) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 8486529181489698734110) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 124807857881108) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 990888681219162132) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 118208171548823) (lf 113261777895476) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279136309) (lf 1022424879364341808) (lf 66524279136309) (lf 66524279136309)) (node (lf 827491) (lf 936833390257373210) (lf 827491) (lf 827491)) (lf 3342673)) (node (node (lf 2080595983) (lf 138552156323916) (lf 2080595983) (lf 2080595983)) (node (lf 105015844126878) (lf 693631310576697356) (lf 105015844126878) (lf 105015844126878)) (node (lf 1663147) (lf 6789194542823244169252) (lf 1663147) (lf 1663147)) (lf 94566926254124))) (node (node (node (lf 7158066364012550996100) (lf 8926396512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1135033558256975974) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 7674593210272011567118) (lf 121509793800333) (lf 121509793800333)) (lf 136904768684216)) (node (node (lf 1171471) (lf 125355869110316) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 124804904779802) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 140750642249748) (lf 66526963769431) (lf 66526963769431)) (lf 3178789)) (node (node (lf 12416393367) (lf 102261024309302) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 936852083230507068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1062975421309026468) (lf 747687700647411744) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424615)) (node (node (lf 10625756950164884619280) (lf 917600) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369609413) (lf 6493992581253686394892) (lf 15369609413) (lf 15369609413)) (node (lf 16980484301) (lf 8560118003799113007142) (lf 16980484301) (lf 16980484301)) (lf 98964972765236))) (node (node (node (lf 1368199) (lf 139647037456496) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 1022425976460066828) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 1153049057485979662) (lf 114912858267791) (lf 114912858267791)) (lf 140754468700348)) (node (node (lf 7600842271574514024582) (lf 102266258800686) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959857203) (lf 124807320944672) (lf 3959857203) (lf 3959857203)) (node (lf 14765605018) (lf 738672804677025814) (lf 14765605018) (lf 14765605018)) (lf 3211569)) (node (node (lf 6241394715) (lf 7516979254) (lf 6241394715) (lf 6241394715)) (node (lf 4094124085) (lf 1022435875957178438) (lf 4094124085) (lf 4094124085)) (node (lf 66527500754985) (lf 990888681219162144) (lf 66527500754985) (lf 66527500754985)) (lf 3424627)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093574) (lf 1153024868095590412) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911055) (lf 7969930285327948841008) (lf 16040911055) (lf 16040911055)) (lf 918836587491065914))) (node (node (node (lf 1253509) (lf 10603986974) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 936826794463068174) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298454544) (lf 101158828113940) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195139)) (node (node (lf 14026940557) (lf 927837187193028654) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1044959919126413348) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523620383) (lf 1153018271696814102) (lf 8523620383) (lf 8523620383)) (lf 3440955)) (node (node (lf 6241624077) (lf 918836586081779770) (lf 6241624077) (lf 6241624077)) (node (lf 1135011022429913260) (lf 7674485122781442850828) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 892971) (lf 936853181466918944) (lf 892971) (lf 892971)) (lf 3408255)) (node (node (lf 8486285992611741450374) (lf 9372081008709192351820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 936826793187508238) (lf 15638012103) (lf 15638012103)) (node (lf 1859763) (lf 7674728343549600366652) (lf 1859763) (lf 1859763)) (lf 15436128358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026933971449659397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1135033558256894048) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 792711602964267022) (lf 44535388872717) (lf 44535388872717)) (node (lf 13872496543863466164312) (lf 1153040265822011472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476885643) (lf 1134993975838375966) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 127558583386132) (lf 105015105904807) (lf 105015105904807)) (node (lf 7986683991) (lf 990893079265738772) (lf 7986683991) (lf 7986683991)) (lf 3293461)) (node (node (lf 963853893275631750) (lf 126455917625396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 140752723509296) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859779) (lf 140747823382554) (lf 1859779) (lf 1859779)) (lf 3277145)) (node (node (lf 4228112407) (lf 126457662455886) (lf 4228112407) (lf 4228112407)) (node (lf 1144019321196232862) (lf 8117261023746805940236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8389533805) (lf 8560081973902582349860) (lf 8389533805) (lf 8389533805)) (lf 1116987274514333740))) (node (node (node (lf 303109) (lf 1035953267547095140) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 124805710831654) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1153018271159943182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007675)) (node (node (lf 81605370723237347941498886) (lf 918828889500385324) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 1022420479841370138) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900407449987383320) (lf 1044949469739221012) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211559)) (node (node (lf 3959676955) (lf 786486) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559963) (lf 140752723607612) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798886) (lf 1044925280483049504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260777)) (node (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 6936768482219049484300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8117504232420335550502) (lf 1957999) (lf 1957999)) (lf 1144013270325116980))) (node (node (node (lf 335879) (lf 783713203023888414) (lf 335879) (lf 335879)) (node (lf 103915460059277) (lf 1044959917515800588) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781587041621250719886) (lf 846759197344448532) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141304358887615)) (node (node (lf 3288473615) (lf 113261375242286) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 124809065988128) (lf 12148170899) (lf 12148170899)) (node (lf 68725987057741) (lf 855766396733489174) (lf 68725987057741) (lf 68725987057741)) (lf 3424565)) (node (node (lf 4093861901) (lf 1144040757645852726) (lf 4093861901) (lf 4093861901)) (node (lf 8389107771) (lf 1022435876628267088) (lf 8389107771) (lf 8389107771)) (node (lf 108807751456828358694338600) (lf 855785088431357984) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424633)) (node (node (lf 8412490009117514285188) (lf 9150512914241415659596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 8117504218126684389388) (lf 5436416071) (lf 5436416071)) (node (lf 16040714415) (lf 1153040263674527792) (lf 16040714415) (lf 16040714415)) (lf 102263507779642))) (node (node (node (lf 1384593) (lf 138549069316126) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 1044959917650018318) (lf 1433647) (lf 1433647)) (node (lf 114912791199944) (lf 118753161642004) (lf 114912791199944) (lf 114912791199944)) (lf 3383707)) (node (node (lf 1543675923) (lf 95665028595758) (lf 1543675923) (lf 1543675923)) (node (lf 103366442524850) (lf 1022420480646676518) (lf 103366442524850) (lf 103366442524850)) (node (lf 8523472927) (lf 1153024868766679062) (lf 8523472927) (lf 8523472927)) (lf 3547567)) (node (node (lf 34636831121435) (lf 963872581281824826) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148511) (lf 792710503452540940) (lf 34638576148511) (lf 34638576148511)) (node (lf 811051) (lf 1044942872669356064) (lf 811051) (lf 811051)) (lf 8926265351)) (node (node (lf 1384489) (lf 1035941170838765646) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 6124994650483552600078) (lf 14564335817) (lf 14564335817)) (node (lf 8121131061) (lf 7969930291925018607676) (lf 8121131061) (lf 8121131061)) (lf 16912523388)))) (node (node (node (node (lf 1138823) (lf 117656670437462) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 1144052852273938528) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 882783596853854222) (lf 121510062301387) (lf 121510062301387)) (node (lf 13872496542763149099064) (lf 1153042465382170712) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 81000834017446539126980612) (lf 98967589650476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 1022413882503069718) (lf 131404458745999) (lf 131404458745999)) (node (lf 47834326425623) (lf 936852081955274772) (lf 47834326425623) (lf 47834326425623)) (lf 3227927)) (node (node (lf 2214797335) (lf 139650057355316) (lf 2214797335) (lf 2214797335)) (node (lf 136351858458792) (lf 1022425979412856888) (lf 136351858458792) (lf 136351858458792)) (node (lf 107598678076773038304280644) (lf 1153022670011826202) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277151)) (node (node (lf 105014032031887) (lf 139651802185806) (lf 105014032031887) (lf 105014032031887)) (node (lf 1017924579749298371) (lf 828739301008474124) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7315693645) (lf 7674692301558441803812) (lf 7315693645) (lf 7315693645)) (lf 11678048302))) (node (node (node (lf 1613957) (lf 1135032459349426276) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 1022401787203895308) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7674692289463813898254) (lf 1695823) (lf 1695823)) (lf 14020088513050675216444)) (node (node (lf 113811198713999) (lf 1026915280557473836) (lf 113811198713999) (lf 113811198713999)) (node (lf 797232803100295312) (lf 1022435873004388378) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136903762043081) (lf 140752253059092) (lf 136903762043081) (lf 136903762043081)) (lf 3375405)) (node (node (lf 10671579275) (lf 17046683702) (lf 10671579275) (lf 10671579275)) (node (lf 102816351084699) (lf 140752723623998) (lf 102816351084699) (lf 102816351084699)) (node (lf 1071984270166999238) (lf 846767993437601824) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457387)) (node (node (lf 55528894341157) (lf 139653278580836) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1153018271025725452) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 1153024870511509552) (lf 7584210991) (lf 7584210991)) (lf 117656670355510))) (node (node (node (lf 598033) (lf 1026907583170396190) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 1022401787338113038) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 846761396367736852) (lf 1712209) (lf 1712209)) (lf 17114710206)) (node (node (lf 5435957261) (lf 11677859886) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1022408385884373028) (lf 1482805) (lf 1482805)) (node (lf 1810637) (lf 990874387567869974) (lf 1810637) (lf 1810637)) (lf 3473719)) (node (node (lf 4093911061) (lf 12483035194) (lf 4093911061) (lf 4093911061)) (node (lf 8389107757) (lf 140752723771472) (lf 8389107757) (lf 8389107757)) (node (lf 136904835899561) (lf 140749836845088) (lf 136904835899561) (lf 136904835899561)) (lf 3375485)) (node (node (lf 56628540203047) (lf 112157703012428) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 8560280119092047478796) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992432) (lf 8560136028093227171896) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 13825515598))) (node (node (node (lf 1646761) (lf 927828391100006430) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 15233974292) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912791167120) (lf 936838887815544852) (lf 114912791167120) (lf 114912791167120)) (lf 3260681)) (node (node (lf 12013756563) (lf 9150611976940543574062) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 936839988602601510) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321745) (lf 8117504223624242528278) (lf 6510321745) (lf 6510321745)) (lf 3227975)) (node (node (lf 2214846487) (lf 1144016568389992506) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705567) (lf 882782497342128140) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941731) (lf 972891874627551264) (lf 1941731) (lf 1941731)) (lf 927828393717252126)) (node (node (lf 7046766631) (lf 1026933972255146062) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 7010438366023221690382) (lf 5302231115) (lf 5302231115)) (node (lf 8523817079) (lf 8560280145480326545468) (lf 8523817079) (lf 8523817079)) (lf 963882479369502796))))) (node (node (node (node (node (lf 90119) (lf 1117004866700378188) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 8486529212276024311894) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 6493947546356924235790) (lf 13893198019) (lf 13893198019)) (node (lf 8523800631) (lf 1153049060707205182) (lf 8523800631) (lf 8523800631))) (node (node (lf 9597722763) (lf 86868935573534) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 124807186710548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1769668) (lf 846773490995822612) (lf 1769668) (lf 1769668)) (lf 3211535)) (node (node (lf 84022336846697872777953286) (lf 102266661453876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 140752723427366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555735073) (lf 828746997589868570) (lf 53332555735073) (lf 53332555735073)) (lf 3244369)) (node (node (lf 34636696870935) (lf 126457528238156) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866543) (lf 675616912067182604) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958059) (lf 1044956066809085984) (lf 1958059) (lf 1958059)) (lf 11543814188))) (node (node (node (lf 1335443) (lf 125351037239301) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 1144039658134306916) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 140747018076174) (lf 114912724033677) (lf 114912724033677)) (lf 140754200363224)) (node (node (lf 918813498284261508) (lf 112161729380396) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 1022431474689376278) (lf 1450033) (lf 1450033)) (node (lf 118761685827734) (lf 1044939574134423572) (lf 118761685827734) (lf 118761685827734)) (lf 3244321)) (node (node (lf 3825475609) (lf 8486529193584326639668) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 1022421581634715708) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040484) (lf 8560280126788628873242) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457381)) (node (node (lf 104464276177038) (lf 139652339056726) (lf 104464276177038) (lf 104464276177038)) (node (lf 125907840311491) (lf 990868890009731084) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484325) (lf 8560081975002093977638) (lf 16980484325) (lf 16980484325)) (lf 1026916381478387758))) (node (node (node (lf 581639) (lf 1117019159478976519) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1022418279878557708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364581849158054887438) (lf 8117504219226196017166) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 141304224522429)) (node (node (lf 7600770206283894702214) (lf 8412526041208705155118) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318323159184) (lf 124806381305888) (lf 97318323159184) (lf 97318323159184)) (node (lf 14832722075) (lf 7010456384819777716246) (lf 14832722075) (lf 14832722075)) (lf 3440943)) (node (node (lf 2214813717) (lf 1035945568885194806) (lf 2214813717) (lf 2214813717)) (node (lf 855786745484361882) (lf 1044959921273897028) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129454243941) (lf 855780690384781344) (lf 62129454243941) (lf 62129454243941)) (lf 3457393)) (node (node (lf 99517413499043) (lf 16643981424) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 7010609501709550452748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735087) (lf 1153029268558086192) (lf 8523735087) (lf 8523735087)) (lf 136347495350279))) (node (node (node (lf 1384583) (lf 112160789856286) (lf 1384583) (lf 1384583)) (node (lf 130304812884109) (lf 1022418280012775438) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 90162369658900) (lf 62128917192781) (lf 62128917192781)) (lf 17249059068)) (node (node (lf 11879456911) (lf 918829987938271278) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1022424878559035428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272543) (lf 7674593214670058078230) (lf 6510272543) (lf 6510272543)) (lf 3309881)) (node (node (lf 4093812749) (lf 139650460008506) (lf 4093812749) (lf 4093812749)) (node (lf 103916332548268) (lf 140753059471464) (lf 103916332548268) (lf 103916332548268)) (node (lf 1117020816129196200) (lf 990895278289027104) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539325)) (node (node (lf 127005338443943) (lf 1035940071998275660) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 78067473219598) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 8117504242315940200504) (lf 974899) (lf 974899)) (lf 786439)))) (node (node (node (node (lf 286731) (lf 963883579015348302) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 1135032458745249888) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 8559982882616152113166) (lf 1663115) (lf 1663115)) (node (lf 2039929) (lf 1153035867104346182) (lf 2039929) (lf 2039929))) (node (node (lf 10403045515) (lf 9150611968144450551838) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 124808529051668) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973401683) (lf 140749299908628) (lf 5973401683) (lf 5973401683)) (lf 3326223)) (node (node (lf 118208171532435) (lf 117659824472116) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511025036863824265240) (lf 1022431476434206768) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 972862187813208090) (lf 843875) (lf 843875)) (lf 3178841)) (node (node (lf 4228112411) (lf 139651667968076) (lf 4228112411) (lf 4228112411)) (node (lf 139650796044462) (lf 6789095450437302304780) (lf 139650796044462) (lf 139650796044462)) (node (lf 1071986468854513834) (lf 6936768495413189017636) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 1026915281966759980))) (node (node (node (lf 1089541) (lf 9060614240) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 1144040757645934694) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 1153012773601722382) (lf 130306960629901) (lf 130306960629901)) (lf 1153058409375531192)) (node (node (lf 43433863553039) (lf 11543642156) (lf 43433863553039) (lf 43433863553039)) (node (lf 11215841098488869093392) (lf 1022407285701640218) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210438467608) (lf 140750776483860) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195173)) (node (node (lf 14563877015) (lf 13690830902) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 1022431477239513148) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 828752495148040224) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 2617548835) (lf 16643981408) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 7674584201973245181964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484269) (lf 7674692302657953431590) (lf 16980484269) (lf 16980484269)) (lf 1026919680013271092))) (node (node (node (lf 1630343) (lf 1144050653250650119) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1022431474018287628) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 693636807732150292) (lf 131405666967695) (lf 131405666967695)) (lf 139104060407996)) (node (node (lf 1187857) (lf 7896044228741662457902) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 124807723647008) (lf 3959873587) (lf 3959873587)) (node (lf 14765605018) (lf 792716001010778134) (lf 14765605018) (lf 14765605018)) (lf 3244337)) (node (node (lf 1812111373) (lf 138546787385398) (lf 1812111373) (lf 1812111373)) (node (lf 68723570860085) (lf 1022438074980466758) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 1044931877552914464) (lf 66528037642341) (lf 66528037642341)) (lf 3539315)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 1153025967607234572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 8117504237917893689392) (lf 16040911023) (lf 16040911023)) (lf 102263507648570))) (node (node (node (lf 1384581) (lf 126454441230366) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 1022431474152505358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461164236816) (lf 103358119804948) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3326211)) (node (node (lf 14027202705) (lf 8412679163596036030510) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 140752723410980) (lf 103915996995749) (lf 103915996995749)) (node (lf 8523538511) (lf 7010591492808599076886) (lf 8523538511) (lf 8523538511)) (lf 3473723)) (node (node (lf 1302559) (lf 9298077849736501100602) (lf 1302559) (lf 1302559)) (node (lf 138551150149804) (lf 693631310173995020) (lf 138551150149804) (lf 138551150149804)) (node (lf 909411) (lf 1044939574134423584) (lf 909411) (lf 909411)) (lf 3441023)) (node (node (lf 1035920284480454790) (lf 963883576398102606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 140747017977870) (lf 14027399365) (lf 14027399365)) (node (lf 1851570) (lf 1153029269363392572) (lf 1851570) (lf 1851570)) (lf 1089648)))) (node (node (node (node (lf 1138821) (lf 113258758275150) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1144040757645852768) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 828740400520101902) (lf 51132458639373) (lf 51132458639373)) (node (lf 13872496543863466164280) (lf 8560280156475442823248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624369291) (lf 95669054717996) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 17181728788) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973401623) (lf 1044936275599491092) (lf 5973401623) (lf 5973401623)) (lf 3326229)) (node (node (lf 963857191877664902) (lf 12080513076) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 136901614280873) (lf 1022420481854636088) (lf 136901614280873) (lf 136901614280873)) (node (lf 1859747) (lf 6936768489915630878746) (lf 1859747) (lf 1859747)) (lf 3293529)) (node (node (lf 4228112399) (lf 13825343566) (lf 4228112399) (lf 4228112399)) (node (lf 4765294659) (lf 1153006176397639692) (lf 4765294659) (lf 4765294659)) (node (lf 7584194637) (lf 1153018272636338212) (lf 7584194637) (lf 7584194637)) (lf 1135001673023848492))) (node (node (node (lf 565253) (lf 1035953267681312868) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1022395190134030348) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 7010591488410552565774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072701)) (node (node (lf 81605370723245044590043142) (lf 9298077842039919706156) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11216124826914660876304) (lf 1022424877887946778) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 140751447654420) (lf 14564384969) (lf 14564384969)) (lf 3227943)) (node (node (lf 102815008776339) (lf 15301640246) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648923) (lf 1022424880303865918) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563297027211302) (lf 140748494503968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309929)) (node (node (lf 12013887651) (lf 15301738596) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 7010555458514021908492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 6936804530807277813808) (lf 7584211047) (lf 7584211047)) (lf 102263507337270))) (node (node (node (lf 598023) (lf 98966650126366) (lf 598023) (lf 598023)) (node (lf 103915728511141) (lf 140752723214348) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071971074416656526) (lf 936831191234035732) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17181958382)) (node (node (lf 5435957263) (lf 117659421818926) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 124809334456352) (lf 12550824099) (lf 12550824099)) (node (lf 6510321741) (lf 891795194289324054) (lf 6510321741) (lf 6510321741)) (lf 3473717)) (node (node (lf 6241345549) (lf 112162668904506) (lf 6241345549) (lf 6241345549)) (node (lf 4094074925) (lf 1022438075651555408) (lf 4094074925) (lf 4094074925)) (node (lf 136904835916005) (lf 936849882931986464) (lf 136904835916005) (lf 136904835916005)) (lf 3449251)) (node (node (lf 8412526037914533249156) (lf 9371873843126332932172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 8560226075896518934540) (lf 5973286983) (lf 5973286983)) (node (lf 1144045712428351662) (lf 1153042462697816112) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1116994971095728186))) (node (node (node (lf 1646737) (lf 139648580960286) (lf 1646737) (lf 1646737)) (node (lf 26941189349415) (lf 140752723230734) (lf 26941189349415) (lf 26941189349415)) (node (lf 941365585509941392) (lf 120952453333012) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178761)) (node (node (lf 1812127763) (lf 1135002771931267118) (lf 1812127763) (lf 1812127763)) (node (lf 101167217918116) (lf 1022421580158320678) (lf 101167217918116) (lf 101167217918116)) (node (lf 1576329145255313438) (lf 7674701301061115166742) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 3293509)) (node (node (lf 2214846491) (lf 1026922976333529146) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 828739301008375820) (lf 69823216705591) (lf 69823216705591)) (node (lf 614443) (lf 140750642249760) (lf 614443) (lf 614443)) (lf 125353386082309)) (node (node (lf 2751782949) (lf 113257214640206) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 6493929531958414721038) (lf 15638077641) (lf 15638077641)) (node (lf 8389566565) (lf 8560226102284798001212) (lf 8389566565) (lf 8389566565)) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 117656804655190) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9150621013826612281444) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 936826793187606542) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956185305) (lf 1153049062720471132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95117487743115) (lf 810742497369554988) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 1022418280549646358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839052823) (lf 990895278289027092) (lf 5839052823) (lf 5839052823)) (lf 3277079)) (node (node (lf 3825410071) (lf 7600977391653600460852) (lf 3825410071) (lf 3825410071)) (node (lf 136351858458776) (lf 1022431476971077688) (lf 136351858458776) (lf 136351858458776)) (node (lf 107598678076773038304280612) (lf 8117414153830718210074) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163)) (node (node (lf 105014031999119) (lf 14362083414) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 846753699786391564) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 8560136017098110894116) (lf 7315693613) (lf 7315693613)) (lf 918829990421299246))) (node (node (node (lf 1105927) (lf 1144039658604183652) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 124803965255692) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1153024868229808142) (lf 5436465223) (lf 5436465223)) (lf 14020088513050138345532)) (node (node (lf 96217938911371) (lf 1035922479812231212) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318457409704) (lf 1022438072027676698) (lf 97318457409704) (lf 97318457409704)) (node (lf 136903762043033) (lf 140753058463764) (lf 136903762043033) (lf 136903762043033)) (lf 3457325)) (node (node (lf 12550660251) (lf 112156629106742) (lf 12550660251) (lf 12550660251)) (node (lf 855787295844221098) (lf 1022425980218163268) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1071984270166999206) (lf 936839987327189024) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 15435956326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 6936804511016068513804) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735143) (lf 8117423173124600873008) (lf 8523735143) (lf 8523735143)) (lf 8926265398))) (node (node (node (lf 598057) (lf 1035914782559354910) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 124804099473422) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412365) (lf 936833390257324052) (lf 53331750412365) (lf 53331750412365)) (lf 141304359002361)) (node (node (lf 3288604689) (lf 136351119769646) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 1022413883442593828) (lf 33538930286629) (lf 33538930286629)) (node (lf 2072797) (lf 1044917583901622294) (lf 2072797) (lf 2072797)) (lf 3522871)) (node (node (lf 6241394709) (lf 125356808634426) (lf 6241394709) (lf 6241394709)) (node (lf 103916399665325) (lf 1044959922616074328) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117020816129425608) (lf 855787287454646304) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391869)) (node (node (lf 88858040197222780681601030) (lf 1135019264605683788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 1153042460281896972) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510795824) (lf 1153024871048380472) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 13825531982))) (node (node (node (lf 7379454317793767374980) (lf 927828392173748254) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 124805575901204) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912656949392) (lf 792724797103849492) (lf 114912656949392) (lf 114912656949392)) (lf 3293449)) (node (node (lf 97866870866067) (lf 9150620984139798331438) (lf 97866870866067) (lf 97866870866067)) (node (lf 34638441930775) (lf 1022431475763118118) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510321697) (lf 1153035863883120662) (lf 6510321697) (lf 6510321697)) (lf 3260743)) (node (node (lf 34636831121423) (lf 9150611983537613340730) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638307647519) (lf 936825693675880460) (lf 34638307647519) (lf 34638307647519)) (node (lf 1941707) (lf 990906273405468704) (lf 1941707) (lf 1941707)) (lf 963857190736281630)) (node (node (lf 3288670245) (lf 1035941171509903438) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 7969669057857863204878) (lf 13893214411) (lf 13893214411)) (node (lf 8121147495) (lf 1153042463503122492) (lf 8121147495) (lf 8121147495)) (lf 112159112298572))))) (node (node (node (node (node (lf 155655) (lf 1135019265209892940) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 1035945569556414550) (lf 7046897705) (lf 7046897705)) (node (lf 1695947) (lf 6789095451536813932558) (lf 1695947) (lf 1695947)) (node (lf 7986798679) (lf 1153030369411907652) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403029131) (lf 1134993975838244894) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 124807320944660) (lf 105015240155307) (lf 105015240155307)) (node (lf 1802436) (lf 855780690384781332) (lf 1802436) (lf 1802436)) (lf 3244303)) (node (node (lf 84023517438318590189256710) (lf 837768493180338228) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 1022418282294476848) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287299617) (lf 846761396367786010) (lf 53332287299617) (lf 53332287299617)) (lf 3260753)) (node (node (lf 2080595991) (lf 13691125836) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866527) (lf 6936651388628737638412) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859787) (lf 140752253059104) (lf 1859787) (lf 1859787)) (lf 11543830572))) (node (node (node (lf 1597587) (lf 125353251864672) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 9298276031209849946212) (lf 11611234467) (lf 11611234467)) (node (lf 130306960662733) (lf 1153011674090078222) (lf 130306960662733) (lf 130306960662733)) (lf 140754200363192)) (node (node (lf 918828891447050372) (lf 113261241024556) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 1022438071759241238) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430027926) (lf 140750239547412) (lf 14430027926) (lf 14430027926)) (lf 3277089)) (node (node (lf 5972959257) (lf 1026919678603984948) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 1022424880169648188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8707908163813707907236) (lf 1153042461221421082) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359079)) (node (node (lf 855771350710796430) (lf 15301640288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369543875) (lf 1044912086343483404) (lf 15369543875) (lf 15369543875)) (node (lf 15906676941) (lf 1153018272770555942) (lf 15906676941) (lf 15906676941)) (lf 12080685108))) (node (node (node (lf 1171591) (lf 1135033558861054054) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 1022420478901846028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 1153035863346249742) (lf 114912858300559) (lf 114912858300559)) (lf 140754468831452)) (node (node (lf 7600842263877932630150) (lf 11677384750) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 124806918242336) (lf 1466419) (lf 1466419)) (node (lf 1802442) (lf 7674539171474529533974) (lf 1802442) (lf 1802442)) (lf 3457327)) (node (node (lf 2214813709) (lf 125351037239350) (lf 2214813709) (lf 2214813709)) (node (lf 1548349) (lf 140752723673156) (lf 1548349) (lf 1548349)) (node (lf 66527500755045) (lf 936845484885409824) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 125905692565667) (lf 16912449648) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 7674692288364302270476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 7674737344151785357360) (lf 7449731119) (lf 7449731119)) (lf 12483338298))) (node (node (node (lf 1646727) (lf 113260301500446) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 1022424877082640398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 91262015504404) (lf 62128917192721) (lf 62128917192721)) (lf 17249059064)) (node (node (lf 14026940559) (lf 8412634127599762243630) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 1022431475628900388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523620431) (lf 6936768487716607623190) (lf 8523620431) (lf 8523620431)) (lf 3359035)) (node (node (lf 6241296397) (lf 7600977394952135344186) (lf 6241296397) (lf 6241296397)) (node (lf 138551150198964) (lf 639588114242846732) (lf 138551150198964) (lf 138551150198964)) (node (lf 1117020815994978472) (lf 1044938474622779424) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359103)) (node (node (lf 127005338427555) (lf 9150621000632472748108) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 792711602964168718) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 7674701321951836094524) (lf 811059) (lf 811059)) (lf 1106016)))) (node (node (node (node (lf 548875) (lf 113258623926350) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 1144039658134208608) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1153006176531857422) (lf 1679437) (lf 1679437)) (node (lf 66528306077785) (lf 1153049061244076102) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476787339) (lf 9150620975343705309214) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 124809065988116) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106587159) (lf 846777889042399252) (lf 48934106587159) (lf 48934106587159)) (lf 3195157)) (node (node (lf 711652314142883974) (lf 12080382004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94300641405253634983526424) (lf 1022438073504071728) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1876195) (lf 990876586591125530) (lf 1876195) (lf 1876195)) (lf 3211609)) (node (node (lf 34636696838159) (lf 117661569302606) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044446) (lf 6936669403027247153164) (lf 139650796044446) (lf 139650796044446)) (node (lf 1941613) (lf 7010555471708161441828) (lf 1941613) (lf 1941613)) (lf 94566926385196))) (node (node (node (lf 106501) (lf 138547391594592) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 9298276032309361573990) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 7010555459613533536270) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1024123)) (node (node (lf 81604190059559036492267526) (lf 138550008840236) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91882494582086001678942224) (lf 1022408385213284378) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900403601495359512) (lf 972891874627551252) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309861)) (node (node (lf 14564139161) (lf 13825065014) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 1022438074309378108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 846766893925957664) (lf 57731273252903) (lf 57731273252903)) (lf 3539303)) (node (node (lf 11208532131) (lf 16912449632) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 6494001588452941152268) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 1153024869840420902) (lf 15906480301) (lf 15906480301)) (lf 1116991672560844852))) (node (node (node (lf 139271) (lf 94568603549726) (lf 139271) (lf 139271)) (node (lf 103915460059301) (lf 1022435872064864268) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656582) (lf 82465519747092) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2089087)) (node (node (lf 1140973581) (lf 837765194645454894) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 124807857881120) (lf 12550840499) (lf 12550840499)) (node (lf 1654938) (lf 828744798566613014) (lf 1654938) (lf 1654938)) (lf 3260721)) (node (node (lf 4093861909) (lf 139646433230902) (lf 4093861909) (lf 4093861909)) (node (lf 4094124077) (lf 1044959921408114758) (lf 4094124077) (lf 4094124077)) (node (lf 62129454227529) (lf 140749299908640) (lf 62129454227529) (lf 62129454227529)) (lf 3252619)) (node (node (lf 125906229502117) (lf 927853679867445324) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1153029266142167052) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 8560226095687728234544) (lf 17114718415) (lf 17114718415)) (lf 102263641866298))) (node (node (node (lf 1646725) (lf 10604118046) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 1022435872199081998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 104457765650452) (lf 114912858317001) (lf 114912858317001)) (lf 3416479)) (node (node (lf 936845489248256140) (lf 963865985285799982) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447589) (lf 1022413883576811558) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839118367) (lf 7674674279463350894614) (lf 5839118367) (lf 5839118367)) (lf 3522875)) (node (node (lf 18144022454295) (lf 927843784262795322) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564735) (lf 76967961591820) (lf 1564735) (lf 1564735)) (node (lf 909387) (lf 140750239547424) (lf 909387) (lf 909387)) (lf 3473791)) (node (node (lf 1035923583082487942) (lf 9298122896727891165262) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 5682272792713718054926) (lf 14564270277) (lf 14564270277)) (node (lf 8389599349) (lf 7674737350748855124028) (lf 8389599349) (lf 8389599349)) (lf 16644087928)))) (node (node (node (node (lf 1204357) (lf 1117005965339246599) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 138546787516512) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 846754799298019342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13872496543863466033208) (lf 1153042464845299792) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7453250302387237781643) (lf 7527055302971760164908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1022401787874983958) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426915254343) (lf 140749836845076) (lf 65426915254343) (lf 65426915254343)) (lf 3162391)) (node (node (lf 963857191810515078) (lf 136351522422836) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136901614280857) (lf 1022421581366280248) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 1153018271965249562) (lf 1876069) (lf 1876069)) (lf 3342681)) (node (node (lf 87421577519247) (lf 136353267253326) (lf 87421577519247) (lf 87421577519247)) (node (lf 13356277955) (lf 747674506507845644) (lf 13356277955) (lf 13356277955)) (node (lf 7584194605) (lf 7674674287159932289060) (lf 7584194605) (lf 7584194605)) (lf 837765197128482862))) (node (node (node (lf 1155205) (lf 1117018059967332357) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 124803965157388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1153022669206519822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 14020088513050675347548)) (node (node (lf 96217938927759) (lf 927836087681400876) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526761) (lf 1022425977399590938) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711885015) (lf 140751984590868) (lf 16711885015) (lf 16711885015)) (lf 3260711)) (node (node (lf 10671579283) (lf 917558) (lf 10671579283) (lf 10671579283)) (node (lf 103916399583387) (lf 1022431477373730878) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608413863) (lf 792724797103849504) (lf 128108608413863) (lf 128108608413863)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 136354743648356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 7674638245168773726220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523751535) (lf 8560118009296671146032) (lf 8523751535) (lf 8523751535)) (lf 1089590))) (node (node (node (lf 204817) (lf 10603642910) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 124804099375118) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416623758) (lf 84664543035412) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17181958334)) (node (node (lf 2214731789) (lf 11677728814) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 127558583386144) (lf 12550824083) (lf 12550824083)) (node (lf 8389402717) (lf 936831191234117654) (lf 8389402717) (lf 8389402717)) (lf 3408183)) (node (node (lf 6241624091) (lf 113262180548666) (lf 6241624091) (lf 6241624091)) (node (lf 68723570810925) (lf 1044959922079203408) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835915977) (lf 990893079265738784) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 963882476886474828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 1153035863212032012) (lf 7047028807) (lf 7047028807)) (node (lf 62129454063665) (lf 1153049059767681072) (lf 62129454063665) (lf 62129454063665)) (lf 1116994970222804999))) (node (node (node (lf 1384601) (lf 7600977379558972555294) (lf 1384601) (lf 1384601)) (node (lf 34637904994347) (lf 124804636262420) (lf 34637904994347) (lf 34637904994347)) (node (lf 941365585509941392) (lf 127550328406036) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211529)) (node (node (lf 10403111059) (lf 1144009971320225838) (lf 10403111059) (lf 10403111059)) (node (lf 103366241173668) (lf 1022424878693253158) (lf 103366241173668) (lf 103366241173668)) (node (lf 12913288357932064948254) (lf 8560145016600784257046) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3342661)) (node (node (lf 18144022421519) (lf 102262098362426) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638576082975) (lf 846753699786293260) (lf 34638576082975) (lf 34638576082975)) (node (lf 109412288176133264657432618) (lf 936857579513495584) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 126452897726469)) (node (node (lf 3288670247) (lf 1135020364117311566) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 6789077437138304417806) (lf 15638143177) (lf 15638143177)) (node (lf 8389566517) (lf 1153035866433257532) (lf 8389566517) (lf 8389566517)) (lf 17046741118)))) (node (node (node (node (lf 1204363) (lf 1035945570965700694) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 9298194966416557129828) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 972855590743441422) (lf 112713566560397) (lf 112713566560397)) (lf 141303956185273)) (node (node (lf 112711552835723) (lf 11543167020) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 1022420479572934678) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 1044938474622779412) (lf 119311441649815) (lf 119311441649815)) (lf 3293463)) (node (node (lf 2214797333) (lf 918833286473154612) (lf 2214797333) (lf 2214797333)) (node (lf 1116994424494424216) (lf 1022435875017654328) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 130307766132933) (lf 1153024869035114522) (lf 130307766132933) (lf 130307766132933)) (lf 3408225)) (node (node (lf 87421510402190) (lf 14362214486) (lf 87421510402190) (lf 87421510402190)) (node (lf 11953832472922519257092) (lf 855760899175350284) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389501005) (lf 7674728330355460833316) (lf 8389501005) (lf 8389501005)) (lf 963865986695086126))) (node (node (node (lf 122887) (lf 1144039658738401380) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 1022407284762116108) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 1153025967741452302) (lf 44535523106831) (lf 44535523106831)) (lf 114852565098911132447113276)) (node (node (lf 113811198697611) (lf 98967723868206) (lf 113811198697611) (lf 113811198697611)) (node (lf 797232803100295312) (lf 1044959918455324698) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711885001) (lf 693636808134836246) (lf 16711885001) (lf 16711885001)) (lf 3522861)) (node (node (lf 12550627475) (lf 1135019264605519926) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221082) (lf 1022431477776384068) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1044962122311188646) (lf 1044926379994693664) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375473)) (node (node (lf 88255274378863047984037892) (lf 136354877866086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 7674674273965792755724) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 1153025970023153712) (lf 7449927759) (lf 7449927759)) (lf 9060483126))) (node (node (node (lf 79791760605869320014184452) (lf 102265185058846) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 1022407284896333838) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434573) (lf 990876586591076372) (lf 62127843434573) (lf 62127843434573)) (lf 141304291885304)) (node (node (lf 5436088337) (lf 138550143057966) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 1022418281489170468) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353229) (lf 140747554947094) (lf 16980353229) (lf 16980353229)) (lf 3211577)) (node (node (lf 4093911053) (lf 126456320278586) (lf 4093911053) (lf 4093911053)) (node (lf 139100906021045) (lf 140752723837016) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117020816129425576) (lf 882808885621522464) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 1144026463994642508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 1153049057351761932) (lf 5973352521) (lf 5973352521)) (node (lf 974965) (lf 7674701319752812838968) (lf 974965) (lf 974965)) (lf 14362386518))) (node (node (node (lf 1138699) (lf 963857188119035934) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 124805710135316) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836805) (lf 846767993437601812) (lf 14832836805) (lf 14832836805)) (lf 3326217)) (node (node (lf 10182836929063844724740) (lf 9298194936729743179822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 1022435873809694758) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288977) (lf 1153040261929697302) (lf 6510288977) (lf 6510288977)) (lf 3342663)) (node (node (lf 2214846479) (lf 113263388508236) (lf 2214846479) (lf 2214846479)) (node (lf 69823216672815) (lf 990868890009632780) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941675) (lf 1044949469739221024) (lf 1941675) (lf 1941675)) (lf 86870344859678)) (node (node (lf 3825541157) (lf 1135020364117442638) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 8117243010447808053262) (lf 13758980291) (lf 13758980291)) (node (lf 8121147447) (lf 8117504245614475083838) (lf 8121147447) (lf 8121147447)) (lf 112159246516300))))))
set_option maxRecDepth 524288 in
private def p23417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x393a0f4c04b03d107ae02581ea83db012c0f641f1809607c21e4c04d07910f3602683cc878f01341e343c5809a0f121e5c04d079507be02581ee83a700e40e940a7806e029a052c037014906de28a81b68737144c1cd40c7808e031a065c0470195150628885408223012408841138092044a08bc049022d045602481148193011c06440c3808e030a062c047018902a601b80a8821f012408745258a1e1492294c50f0a5114fe288853e8a7b144429e453b8a2214ea0e8c03903a1075601c81d483af00e40eb43ad80760eb2715c62f1c55149e28785268a57143c2954f23808e3c8a74ac04b1d29399601d8e649de703841e98ef29e5f030c0478f2d81221632795c9c711be0a9c4574f298792144c2f64f27970a313c0a68cbe9e4b16242f64f2381ce111c790c09101893c7e023804b053d090e2ce81bb048527be78f84e709c627ba78fc9f709da280a78ecd17028e2eea68dcc97028a346a78dc4b70c5123fe2e285bd11fd3b8e01184091dc52e4e0a2815917253c663128627025e0c6278bc3fd08a93afe43981a9135d3ac63178eb08dcf14342e086090dcd1d762848ebf0eb91b9e0ed85328ca318bc32846738ce61b9a78ac6c505053c4e2fa85990c7318bc31c46d58daa1af63a386bc9e2305345554f0f807238d2786cd0318d205345cc463b8c5e18ea713c2231c4d3c2e63c814d17513c26125858c9e0f31e4737cba9029a344a328c6391cde1942381c7470e053c165c78b9d029a341a5c7c14502b22e3a758ceb10dcd3c0e21b87d89e030b642f64eff8c66088c1b883268e4b0b9439287470da93bf636386ec9df707d45814ef9896e128277bc7470e493bd642f8381125119e63a7867900bd3bce2358ed19da2017a76cc05f1db206f2778c5f50b32142c17a82f303720d1c28e86390e471c8c3aa87609ddf127c0d24eed8e1a1a5e3ab86969dd73bac450834d11353bae1a8835712093ba602f86790e9e1b341594edf9dbe1a6a347c7590d1d1a2e368871d0d153b9e07981069dcb04b40874ee387921162770c76d0db31d5436c474b8eaa1d2c2f447118e9e1c42341c7570d053b7e3a786a49db73b6c4b14edd8e5a1bb2340c7590d013b6e1ba89389053209c414807c9db31ab433b4ed78dd21b5a76ac4b30cf7017c33d87129da33b4433c4ed38e223b463a78704907f011c151483d907a20fc03e4ecf81ce01f2766c12f00f93b2e25b84a29d93173c32d4ec785ae0b541ff4eb98c163ae2762c4dd0c8d39ce076807c8ddf1bcc37746db8db61cb63a3872c8ecf18cc1ba8e728ca31d9c37386310ca217941934ec39c761d6a760c07b05893afe3af871e9cef143473b4bb584822ed275ec0e501893aee2c384cc9d73040c18343b1876214c271cc4d50b46026471c4eb78802136c2664eb39d660d0c26682d505ae3a4a75ac67b00bd3ace2c584cc8dc31d3c370473b842a1592372c71d0dc919ce33986ba8aef1cec2bb4e9185aa0b5c74884ce8cdf19bc3ae4eb18ce61d6c31c4eaf81821152756c3ab085d3aae1c28ea98ba2196a753c141081a133a752c23502820d0a751c0f7022d0b061c3865a857b0b0403982bc9d4304f42674e9f8b8a18c4302837f0ca13a76204840500553a6e31886010b7a194229ac50d0a693a6628885cb07861502741c3fd1d053a5e10782090a493a56288851503d51cde33987370aed3a4e2068e91881600aa1ffc40307fe00aa747c3610b5a09a2145c28b05853a36395876c9d17144c28a802a8e031d1c3804e898bb63a1e3ae875f0e813a16710873e8d83165c73c85db0d821da439f4e838b5e3982740c5b71cff18c43284ca78a1e16942924bcd9ade329c0ac8bcc9cfb143c2d48e608d9339bc3b346718ce21b22362c6c50e571d543954e7b84460a0a73cc21f054e0a0a18ec31d0aed39de1d885349ceb03a41614e73859a0c9a738c223059a0cba737c7690eb51b1e3a386c69cdb07a42e681ec8cf71cf433d4e6b872e0f1a6bdc039041206bc0ea40a3806e096c0514d79859e0cf21eac3d51af20f4c6bd4d4d9cd635041038d4c9cd7080c1028d5887ab0f541ef8d769cd314dc1f58e568a73144429c858c9ccf01341cc83fd078939962878513075935ce105820904d135c66b88d7307b235fa731cacf07a62b426b8c3e107ba35c2730c2290b19397e09783f71cb934ce2e583fd0b1934ae6958d3f03ea34ca695c1fb040234aa72bc04b1cad3976025820d00f9396e1c585d1071d396611285af0802163272bc1ed00520f2272acd890bae3602729c25b0589394628885ec9c9f09847214e4d85ee0c62725ce43014a16bc1344e498666050a723c61f064201e42b24e4587ea187c2b24e43806e028a356c7590d593906104804b035e07b2002c0e901d6351a000c00f000a000402f83b30cea1be63ab86f89c7f174c22c4e3d826e04ec0154e3b8ed21b9a23cc631059a18141978e290ca111ce239807508f138e622e83fb082d38de06082a0848f168c1234e35859e0bda291c50f0a4538ce31e856b064d38c620384c69c5f073c716c50f075614aa715c5f70b420d5c31c4e25865217847124e298ed61ba63af86e8848f02641234e2785960c9a712c32b0ad618e239cc407099d0c763af873886370c7403b831a9c470b341964e218ed21d9a70fc4dd098d157e0388077058915762ae807b0abd) (q (ReplayFast.packedGroup 6 0x17d42fb8e7f0ede1c741ad904911ce11942ec854309c623b44618899039e14a2824c3472092412e27188c2a0930b3c17986231dce2362473c8e71182411e2878f7ea08b12dc2c988cd89ae18f42718353119938be2d78e2e91d3138c2738e3111d13e862d48fa0a0873a142ec50418dce076c81fc72f0dba0c1a81ec47308fa039c22c503b825640e608980f981f217b281bc08501c6390c05285e7018640d61fe85d3202540ce37f868ca06319fc336443981e603fa218c4390afa10c2817c42d08421632816c5a90a490c7e095820d063d19fe34b867f020a07740b68273018540ae2bf858b08693fe61fb8ff888af1bfc350445188a2115a814c5c90cb50abe33b86d1055d409e2b2902580ee130a811c3f507e601ec03c862506414086076847ca03f01c4261501d81d611ea7e0c0771f81406e082801103b9406610b82c29e6b100479a4f178b9e3c5a80bc5d10712196280ac5790b0610d2809c5af1f59404603d807308f5403e07b8ee49d13164c744500d87ae19e2805c0ed08f6402603d82c2a00f16b4326500583fe00cc020811d1d69400e07d85eca00306c40ea4fff841207a27fec5210acd3fee24f81129ff3188c2b24ff780e6158238dc6890e353fd604380a49fe7020405945e7810a038c06245e38bc6179c7f8ce7f1fdf38a41934fed84220752744ce890c6d3f2e74e8fca9fd705dc08d8fe101ea1a1c34d81069fd30e34060838e9fcf1bdc30a4d639be6140c6b14fe586a6257a7f1c0d301a2351a7f0c08301613f7e06f80d518252d2e1ef8b5695ff2d2c57f852f16b93f7603c807b06413f660398fd89fb703f40154fd980e20c827ebc079064138961f28e249fab06b40de4fd384ae074a7e8c34b06aa228222ec98708ba26527e7c22906813f3634786989f97172c2c64fc9830630627e3c34505ae045a7e2c2011d693f0e2f7863a9f8301c41614fbf845e0d127dec5c511e53c96792833c9f7716b41b0864892e303dc088496b92e211744b54fb98b960f0c29d4fb787ee159a7dac1bb0bf214727d9c34d0e993ec6112826c9f5f08941504fad844a1632459c59f11653eae19a85ec9f531b3437083129ee7172c7b94fa78b3e276a7d2c08500553e8e2d086368de317dc3784fa1839e1492459c5a111653a3674686e69f3f18240ed86e70db71b6c1814f9d8a1a18243a54235846a0d027cdc5430a793e661ac85f70c7519f633e875a9f2f17bc7794f958b1609b27c9c2cd06513e4609681149f1f01d41d64f8d80e211f27c5c13306513e2616782f29f0f073c7c2c5a90a553e0e2e9858c9f030ccc1c74f7f859e17b27bec76b0cde18da7bdc5990bea18da7bcc08f01953dde1148d789eeb02247214f738786113a7b8c5551dcd3dbe70f857d1d893db62e486549ed33a5c7b481e88d931b2431c4f6b836207427b4c1af0a493d9e1cb83c49ecb18e476183289ec717241f483f70a753d862e485410a763d7e10785669ebb083c0f446f186b218fa1ddc4bb077612821cfc39f0de2017a7adc5a50c8d0ea62d383a90a453d662d285229eaf02340614f558cde1d427a9c0f71ea304ac0874f4f843615827a6c5f10a8e18527a5c21b0ac93d2610b83189e8f03ec7a2c2d90042050a7a1c08d01953d066c48d830c22356a79fc1cf05e13cf626d83ab090112f625e86289d5b169c7564ebd811a3af279dc08d01893ce62be86469e6f03dc0a14f3589b6131a799c5d10ca93cbe2e886589de7134c778c59f0c6d3b9e2d383ab0a453b8e11183530c7e3b0c1954e7981ce0322738c5ab09be191a729cc2502f23002725c2190ac1392607b810e9c8f08642b24e338b9e1952713c0e5019111462c184509c4b0e5c1e4431d863a1ca2711c0451de52e4e3178ef0971f18bc7194769808e3cba3afc01b1dc51b0615386c08eb300dc72547578c5e38921d8c60707611d5610b8e4688f30dd423c475382ba2e4a3a7c15b171d1d363198e268e93010477347478b7639e23a2c3711ce11cf60438e488e6b03a4729432b8c660caa28dc50b0a3514c62868530837f00cc0df41c1806607020dec03303790e8601a83a0873f00d41cf409b805e026a083c041020d04260208108820b010408240ff806203fa057c03f015d02ce01f80b2816300fc05840b5807e02d20efc04303bd078602181e083bb010c0ee41c38066070a0f1c04303c51cce3198e22876b01141da43b7808a0eda1d9c04507650ee602283b88a67143429947218ebe1c8233ec7690cf91c9e3b487268d6f1cf435b47078e7a1cca367c73d0d9d1a2639e86888dfb1cf438346fb8e7a1bf235ac74f0d691a6e3a7869a8de71d3c37d46dd8de61b7235fc6f30d7d15de3a385768e3b1d1c3a246f78eaa1d4a369c7550da51bc637886f68e2f1bc438b470b8de21c2a37fc6f10dfd1c6638e87348da31c7436846b98e3a1ae2357c71d0d5d19ae3ac866a8d631d5c38c467f8eae1ac22f4c74d0bd119f63a485e880bf19fc02f46778cfa017a33ac67700bd19b633a805e802719b4009466b8cd6004a193c633064d0cbe319832e865318cc194432d8c660cb231bc62f0c6d18fe317863e8c7b18bc31e451d8a161472790c0471e413b960248ee49d7b011c75e4e6d809639b2051c0e901453a5e2878e969cd701347354e8f84523a3a751c0491d4539a61078e689c8b086c7224f31810e) (ReplayFast.packedGroup 6 0x141c55c431fa1860c7a86fc58921bd3bd677a896512760dcc43a4ef59dea0dd41bd8856a1cb256c871c3751265438653e8adf162a0b8c54149fd8b02161c22790b3160e2c8c58e8b1b0bae140c4fe4a6d81a229b286fc26f1fda09b286ec5d715a1436e1ce8484a1b317ac17950cb823203cc0824efb8a1e14444db89b5136715244d94aeba1962d141ec8b5695b72b6c77d8aea9fab0b8c7ea50d781c6021406150d18b1217ac287851521a209a27f6c50f0a2a3fb286acac91556053c53d50d389be0eb2868c2f303a9433e1c4865a94fb433c54282dd14f9433e16f82e115c13f5e288850f04363f5c2b150cd8852029256dc20103f62b6a865c3e107ba2cfa76cc1ad1db12ace559815b029229e2559ca85028a2aca864c0d701be2932863ca47218d42de072828f0585291e85b8a4702b22a1285bc15b216d431e5648a7b218b059451e50c38036018405250a98b02161c22790a8a1831a4407f50bf842e0c8285ecb570a0e2d7285dc085018d42e66b981eca16f057c51b50b585ee0c6a859d0b3162207dc58150b3840a07ec57750b182b62cc2857d0ad15a613fc56850ad8a0614045a950ab951e141c5464e238d3a041a4fec43d006214444fe8ac315de047c71150a98a222a4c5468a8114fe175c54589fd887a14bc4fe50a7959a051455a50a595a2051455c50a38bae2c3a821c591208542862a289c4937f15144df4a0b8a1e144450547c58a1e14543e24a0b941628242a68a109417151c2a48a0aa13f0c2c499509d885e007c0524aad95622ab41708a78a137146456650998236041a191c12f0645425e0228041154502e605c8454a12b06a443750938a2214540f6509189ba35ea847c50f0a2a08540ea508d955629e40ac8a3aa11739c47324b5f96be2d6c2838ad8a10f108c1f683aca1070bfc54c508187e6407c23d4ffb8076121a770c3ed01d6109423e4d7b8b0e131a624c76b0dd20ca261bc62109052946528815d02c228da616cc2d15aa29465288159152130b66168a3d02ba28da616c16102ce29ea613c679211129d60758474909b13b443d467b827619ea422c4f313d91f5e2c085870092011c02684a708b2207427688108f8b084c0ea470f88521c1e075847c8cf704dc74545378b5a3b12296cac715820b8453d44af84360c6218fc0871d150836076847a80ab16dc2fd8e7e800f01040038c0080a719ec25640518af215fc150400794ea01140218c43185a083429b80070c4a189c24f903a800f29d40228c4301f2001c2588c48800f014428b8007008630b418f8c3714ea0114621820d01f214dc625852d00aa014c30885530e0e1c4c2579083022501460038043185a0c7c61b80451886083429b8c4b1af6309c387805118911ec60d982d88e1f29d40228c4301f212c234acd7b210218b62d48522841b010c6168a75041a07b40d985ec80a3184402844b1825a3fea106c043185a39046138045188601ec03b820d1892127c1e48027022508360218c2d041a30dc1078c4b000e12a4308862d00a31ec41708bec800f010c61680451886040453a8695000e127c2f68c49058e06cc167805103da07c4107820d1e66312c61b86110f8a1f5c42688450c0a0dd41838ee11d3501460228c43000e127c2588c24800f010c61680451886001c845812b025a421c61b8c490a6e1844625400785b6001c028908b21062fb4387868f01fd422e53a9038a107014402a812d184a312428084b28d2b0b6c0218c2d008a310c003805114ea18345f680ff0d2a1c5c2578e69207204ac096862c895f0114621805100aa122c24f84af1891205e20384548fe318443f844b1808a310c53a85ed091631242808043185a0f0c29b90831eda312c2588611186e0c7c1748c3d02b62fb2258c04f00a2015442684b1102e1c4427990898d4a06aa843c07900ee395a842c20d03d9420e29b8624a10306bc0e8507f81d2390a83ec1d51af6085429e507b85aa08cc19e4f5d8a823d7429d50798a56085429148e388ca11844714235828208d228dc5f10a35069e0248047034d417e09e8e9120bd41de1a190758b16133a839c6051cfd41c6242842b09050ec628683b0a0df173c160506d8c6e3d567aa8612804b00940f4506b875e116c22750698ec61c742ec506780e2043a748c4cf081a3a42832c5cf0e720ce432d506387861282830c5430bb1417e750813d0b160d1282ec54d0c25416e26f864ca0b313743264d338a2234ca82bc6ef0ee239fa82ac13d0e71414e73f8571064d41461f883aca09f1554315504d8b2a1762825c543054a176a821c5b70bf615348218e7ea0931004822c40b07593f9e0818cde912f225c46b4e2f839e16a413448978b26225c26b86370bde2372476c7210e81239e7f3876c918b153428e88c50c29146e2a6851a918b1c843a84897912e3bcc2c985f70bea230446588bf059e2364461c50f0bd9230626b83530c79225e44b85931186135c31b85f50bee231479e88c0919b151428d48c38b2623a42c984d706b618dc2fa88d111b238bc44a4897896e164c44b88cc913317dc1a68638912f22641b784b70b26230c473904b112e134c31e83471af20d6c1148894912f225c474c4d70c79225e1b783471af20d6c114889691cf12dc26d88e89187164c2fb84d70c6d226625b88e9208a12dc2c985b709a211fc31e86370bbe))) (q (ReplayFast.packedGroup 6 0xb92176c2ed0bd93786334865690ff128c0cc884da38a133a422c3c30b963d72325c6670c951d2e6f186451bc115b6318856c8dd71bac278884c8dd7211443f45e98b6e164c36445738dd615ca2b6c56d0bd21d2c37785738eda414a2b6c5730ad945760d281a1011a031a3a6d15d0e99476661e817f1ad10fae1f584a4a3af0d9c6ee51d5828204fc745500980ea402272cc5d11cb1474e6c38cbb02b22f728e0d1c1068947461c48ec8a39f05945c551cda30e3d7229dc5c90a753eb62d690911f59472e2d2852aa39300ec01c852aa19f17448674d5f973a35842098d5ea38f100421a51c59d26470e2c385eca38308a41b64e9385a23a4a8dfd1430bd90d061a28341059e0db21d0c519074146f60a68ba4a377174c22a51b9809601342a046b78b1609aa0eec1dd0d6e1a728dbc1db0e8d46d6712844e8a6716d42a485fd0a6515be2b784168a4f169c2934f01804e00a478051b3a006050a8d8c4071d5d46be2e984070b1923b62c8854d0bb1146e28d88ed0bb134660a28d18a2e714f48b985408d8b0a0c3628532a35b1b1c38e82830bb63e6e0ec8f9aa357150c7d0516985a245a28d4c5c90a7945a61139168a34f15f42c5826ea34b00e401b8266a347008c0138142985f05fc61749e38b2a16444f145a382fe354a122c0990b4609125e4cc9d179205646b24cd99a06061c6664c1f99b2064460f51a1982e0644668519f82ca059c6b24c219842064466d4bf982f605fc5fc4bf797ee333c0c88c1497ef05ec0bf8bf6a33b46640b2919b989e06445f2519996d206445c2507584520b3c1ae83429eef0d747bb4a2ba0ea3a441a14a239446151c5154a2f8a9a28ba8cbc5850cb53efe1c28fbe918b16444625195811202928c9c15b02be2dd28c8d0ef010e09ba8c7c0e9015146362dd85daa317155429e518980be1c2c2345187809a0f0401551858b06133a39fc0eb22691c9e393873ea307152451051818092011c0d242c581da0b1283cd0790aca148a8bfc5a904aa149429583f11c8d45f683a8e9106893abe2e98eaea2f708bc1c18344a2f32f2c68f9177810e029a8bac7370e7d45ce1f58566a2e3150c2ed5077827a41da8b7c5990bea1472749c2d31d26133a8b6c40d005545ae20584c6a2d307140db4269845209a2473c54d11ce015278ac1db1e2a45928adc75b0ae2456a8b3c3eb078938ae010822721dd1afe1ab821f054e38ac12186bf0ec91b263648e7e8db718240ed86db22c93ece44c8ec31f6545962a286e6a2c70b2c1a58f8aa1eb0c2c2ff86149f9714447e54f7d8b263df2844c17d211143ae0ff90f4873f0f441cf50d18af64342613c045184d3ca60268f28a0af181482b44f5810613d2820c57b21d53fe610d8ff8a04f0fdc81345e38c1241022b6c56d0bc51b062dd86c0a2bf0b348af51618b923d72839c5b720e545361f1914c88af035422b510781aa441a881c3dd22053f560fa8fd4863f00dc18f4f4d8bfa3d328abc0e922ad446e071911aa223084c8884ffd842a3ff2884c3f12211146e2c8851aa1bf15ec86f43b18b7e0ec27f9c0cf1fe53f4e1088fd29fc703547f14fdf81c23f7a459c59311651d2608c87488e8b18cc3a24735842e1cd287fc08521fd023e072808e800f00fc00350bb81c642ea82dc5ab20b53d9e1f28f669cd70f9473542a38ba60304151505786ea415c3b3515f84420dd41934f7d9efa41ca8a1c2d32285323e0ac8c8ea2bb1bbc3b2863aa2b738ec193464986c619222b5c5690ad63fc28acc401098d3b3610b8ecca2af084412b82c4a2ab065c79d515383f614640d681bea2a30394063808f1e5902ce00780b2a29f085c7e08320a29b04a430884b2a29703a489a514981ca3d5a8a3c0eb08523fd28a2c5790b0a09a2367c6cf0d4d024e04a80930b19450e168802a9fff00a40e941af835e3ffa8a0c4cf027e00aa89fc2cd060e3b5c1934e9d85a20b4c74e513d81ca1da289dce870bb944e61f383c6a1130344844501f80ea407a89bc5a50c9923362c888cca26b021c7215133844611e24f7c9ef143544c61e2910b079138b62d38e2ca25b09442c650cd806a0f6475a4d1587d201f222bc083220d09c607590cc84cf099c2bf8270876f115c1db471b990a2c242f680fb0e36345284cd12d213144be0978320a25b3b7c0d5512b87ee130a0e8c1d10c5a0752894c42b01491c6e0a28d4289eb035422084fb01621c6c27a51278dca1a7a892c081019e02c2891c0f9022144861f483c4a23f03dc089511d810a038c052511b8bce0e0c85d46598b9e19623acc0870eb14036022900c803b005c00e807ca23306c416c5117802a006c03e42eb85d617b288ac3d3087a11a2889c07100e60ba418c439f808a0e541cf511185d60752887c21b0ac544360bd9098a217172c29e40898112022c2c651098a420eb2883c43f016144160c18fe0a2070e5429783b4a203066c7ab4971825a25c287fc0e31c8543f6223844d0b1943ee1f9847ca1f30e240f450f786c6401a7fec3f11ff943d6372830c838307d40d681c0a1e712dc2424c278df63ad400183b285130374613408f811e0a2406350f1806a0f6c75a474f8e9e2db40a48b76a1df09a413780e9014943b631082f2a1d71624287851521be029403980e903aa09a2554c4991551269e4d38545135143a60468e8a9fd703447f550e79576) (q (ReplayFast.packedGroup 6 0xbc62a18ee70ad9091e4e485930bde263426c8ef10ec61c0435e871d1362119417888b106b6026420b84190a3a15d41ce85430ada091c0dc852885e30bc44c6451d8ade1762178c5ef09b23bc43b086f70da61d8c77b853312ca17fc39190430c2a246c18482cf06ba0bc479f81b90a3a26ea391c5ef0a8615b482585a91c5e246c29282c906b2471231dd16f0e463dea299c133136214cc3068e390cc604cc4e68353064a38bc8184533826638e44e689c90b260d4c2f784d70c761d8c38e860d0cc60c9429981311d6e1ce44c68473133611946fb876d20960da2299c1331c7227344e4859306a617bc26b863b0eb638ec3b086f70ec61c7416685ff0e660ca411085331162270c82586130eda12a4255899b20c62692825c5431f4215b271cc4dd0266412c45889b122221bb4380915f131a38e4718899aa2bf18343338e70a22304cc82588b104420d3c39990f582621c52825c4dd0b5a18343338646a0630c6c8eb4fb58a1e47ba1d0c3dd07413d360ac919e89eb062c27a49e38b26278a77fc1b122213b7602190308e4b16747da81bb0e4928962a38a249d37457407281a49c7f170c76e91f09c5f0c2c48d447587e611d2493c5490a8e249a2d2c5a5239138160608e3e91db3b0c2e148e7859a0dcc7c5476d8b7211842ec464b8b6a176230bc12d0be703e408745c3859a3bfa2b6c9bb0a9a27222b4c223064d14de2dc846111d90b9e70f857d0c9904ce17381330c9e18342f942e78c2e13441ba82e700aa192c2ff8e7f0ad20b3429b84070ada271a29bc3750bfe0b9c73f85c30a6e266230bce310c2d192e2f789c68c2f0dd42ff82e71cfe170c02a899485cf1834173864f026617ce26e864a85cf14dc1734305844e07a2173c30513460b9c3b586e922be22bc3b686f7026617fc2f985f113723e847a685430612186425589ae8be70c144d1876b0dd2457c45782e70eda1bdc09985ff135e12ac30b83091e9a26e474d89c6860b0b9c3b586e922be22bc3b686f70db204cc1ba85ff059a17cc2f889b91f423d342a183090c320c142548101094517ce306864f0cc60b9c3b586e922be22bc3fa87f30eda1bdc09983750bfe0c942f983091e9a26e44738613095238bc4228e05240a1572717c76d0dee184c25487f50fe621fc1c748e78a9a271a2f9c6f70bfe18542a18fa11372239c4e342e78ed61ba48af876d0dee1b641ba85ff059a246418585f321ea0c1418181fb05cd23fe1cb83ac916b165445a456d8c6e1d6c2678e211c7639fc09891f2891f3e848258e2e85cf1db437b86170ed61ba4369834b22c63fc4172856d05ce23fc247869f0e9141761d684868a6f0d4c29b50438be643d27a6c1cf05f13a6e2f8905c93a3118423289d0923b119448e4771a23a067a2cdc3ef090d14762f8859b0a3919262d686488e97174c3a541338c1a04cc3278663068e14dc1ba83250ee20e3c422cebf1add1dc67a68407068e0dd416685ff208614dc099832506ce1ce409883290dde1dc402a8e7f1d36138c4d18845018238fc1e189bc9e9b410c27383470a6e04cc4cc48ff835a3d32422c8ff108a0b44728504382660d1c29b89ae93f739ac24245378bfe17bc3b341338c9e183409985f113f6199c29b8363208622aa29bc60d0c9e199c4fd81330be614dc44d43b18a920ec24fdc1330be20d1c327860d0442415c2db85c30cce15cc4fd904389ba3d6a3a5c0c1053d1c5626e84c88ae713747184133868e0dd416685ff0ae61bdc36c86d31fe2193c30683250e2a0b6c18590f505ce0b94099831b0c2e0c1418181fb01e604640d684ab0952120c268874b06ca0e3c11c816d2086041a38ac4dd24320dd4327860d2436199c7388ec51eb616b445588ad0e2a229290dd219121e0d8c454521989ba08841a384c7080e415c2e18239064a48641b250438d3e3d3635c86af03be3d340df471588ca410a099c3470bfe0dd4166856d0ae61bdc36c86d31fe20c2c87a82e705ca185c182830303f603cc08c83e3091e06b425687150e1a1ae434b81df020e16f409952198fb61f742638587081a102c8df52178786129a79ccf3909951d9e16683750ad618e43b3920ea42b328463c814902be318c7fa8b8284b3089414f4249849209642c6521382a62ea2899c5c5226548167289205094148468c28654a41f15ac36447678eb615c471d87668d83076c360520d844648327bec4d11ef9220e2a48882a41b0c9c761863e8a37153428d52098af24822905c5930c6d482680a843707da11ea903c3bd073548161688e93078238f28afc34f22bd480e11090568a6715242ff872b0dee14cc17d8614a40347d439c51ff81f2045a8fec54923f71d1476e86e69efb16dc7be51f99c820a728fbcec3064d47d61e19063201e129a8f9c571065d47c60ed85329c5338a402a51ef8a2215745b24ff186f217141118ff09893024c0a1413382660dec6248e7ea3db0a9c2ed42a18182174c757858b054147ae2e18990a3d3196c2c184c6987305fc61c51e78b8e0fec39b516d8b0a09b2504d16b22da131a4eec223065922662a68a088e9b0d343a6467d859619f444c492193ba27dc22f8a16923f248448f51e5a02e476a8f1c1b10bd9478626385830ca92486491845f1241477e0539177011613328eec13d0991476e32b8e5b0ca946ce26384c90b0e10348d951c58372) (ReplayFast.packedGroup 6 0x7c457a839121160ccc5198a2d0de2424483a84cd139a246c3b187610bea0b2439686d9060e3e7437385350936150c4d284b70c551bc628882730a2a07c457f8aee899b143c4dd8587212241d44e6891b0b321bc426884cca11716242f585150a260d0c09c81350ff21fdc0154b5f962a2b1c0ad8a82944b28945b24b3380f201ec18c4affa3062722516cb33145a2bfc287851307ca434c84584830c42199a57fcb3324522d7c2889237247a0fb41f789c321ba2bfc28389b0a47b2ccc516850f0a26434c84584830c42091a91bd22916be2d2c91d50dda4722d225a5d237159d28b64e68b33145a0fbc23f922916be17ac288866516ca2d8c51284b71e522c1426b8a14945b2d7c3328b650c4a289686e850f0a2227145128a2c87c72d2c1f183e116a52d2e5a58b5ca47714444e150878a1e144c843523996ae14bc57e5237958614bc56b4b05960a2d9291ac3dd07c62d02919c12f0c420c82914c5110a2a42125a8c3c716792c16582852f16a145ee4e5917a966748a484887c505de19945998a9502b62b62918d20f139148be10b82c4a45342443329228a45b188418d4aed96ca2d1c28c8aeca457426c56b522996be143c5b28b4715da14644dd49cb826a04e47454247848e272a913c41711c148964b283531399105e20b893aa44704ac00e8f509faf25941b8893a96bf26c47eb86230c3e143c2888b5f07ea3d3a58bcb17244305640a38a78a43f06a443a45638a1e144410d8562a0e341c41d6456387e2158a11eca3d158a08f45604b179e2229ea571c06d00d20aea543cae3162e0b84543521d8406037415a521b884a0eb290cc5110a26127c1e4509ba1362b0290bc0e300f9428e8518b60916306ec4584ff78a1e144403a8ff6a1bb144486e520f8a1e14444dd85451385460e47082a71161437686e854d0a8a28c286ec50f0a22460c5144b138bae2c4a36ac50f0a2a095410881d28bf32b5c86e8ac485cb0b2c2fc82210376090c36a82e4a4030fbc24151f5959a29240a38ab4a3af18a41fb8e4aa1d303dc87451c18a1e14442ae820f0c5246fe1fb8560a3170fcc23d5063a0c6344c0aa8ba8a0c7052c0b08b949ed33da463c816117053da60ae8f689d9f0fcc7674f6982ce2ea2778cd870a06385a715cdd11b4208f45eb433fa3820cfa52aca55152a056456c45258b5215542924e0d896e1892513c59f0bde15248348ef09423311c2218e0c940f17bc51349ff880e46fa4edcbd71a46053465a49238b9246e2449ceaf233e381243ed16b1c7a1322416c35922cd0eee1f484b1093e009c1e2413f8776258409f882c8b63462c2d8482d939220b409e87390e2a285c27389fe905b20b42038e1f112613ac50b482d905a2214273887c905b13ac27989f48c0316a40e38e2a827f25841dd8a07027e3da22dec049009a129a09fc86f139213ac27989f51e6a1ce44168141105604fc7458f7f12460d644ed859f0b7a47d450845bd924617dc49b85bd0c02418a7b4ca07077627244cf84f110dd281e1dd89c912c204f44d584e70e7226521ddd1d707760e1c4b048efa31616a42aa8f68877725848eb920110de101c49b83851356139470f8f35099e0ce484a8e330cd217b428a851103e22b0c47783bb1cca43ca477c8ef03b6281a902ce8b0bd9475e8eb8ec9240326ac43784e9132947ce79a847ca3df191433451d792c2471609e8fba9a2b013468a4f5b880e3d6c90040b380be19e437f868701660ed281fd03f0a690a0e2e08282a38717143284de38636378a5e2c159178946fe2e78458a33f0f9c1e446078bc218e22dfc6070b7d46162c3840d237d45ce8e184cea2df1d6c31e4eb19d620cb27f7c6ef0eca18f2328c65122de17847f7516f9cfe177c32851678b2618e2829c60520a5458e2f0832c9dfb150429e839922cd0a0e1b885c303b63bf4141515f842a074a8adc089014539de1d384868b7f16fc73b511188160e6a836c4d90b3e1bc2831c3810d91412e043802aa08715ac907915b0c7140c60d0808d0349406e01c82f4817311c405c4f9b9d8615a23a3c5bb0b2618dc3b186c7054e1d1c7cd8e88a00f15342a389bc9f77461432d4f839d863c4a7aecdc50a323652123c24712753d6e2e583c3242e065c22c4ef7870224e276cc37906fe24a249fc133127d10be2d7842e9c7303a47fa488f8a8a223a717c3bf1eb91d9e30287669a6704f483a4b93835e072c8b94a278bfa164c2a4906c8e4b15242a28a26889f173c2274723811a3cda380c44f0da70fa41e446bd811a050a35ac4071c09198632e8e328be30fb481e422d845a46ba2bac1f51db115be34d86b5203515b604080ae8a3b096c8a5441987de00ec02380e51d990d861b0900685e32e6c0b38c6a848f091c4e6853312ca1064717891b0592137430682f11376199c7ad441989ba0d7c173431d863a1b9a20bc1db13850bc62f885170c1a15b417888b10cce3eea178c3550e49091e2f786350a66259430689c90cc2164c12382f1116208a42d784190c6e105c3b1899b0e5a34cc4e1854923e23ed481a88e08833135c4d844179392164c2f786370ec21b4c3b1871d13920bc445885930e461db44d842f186b60bc2117c22f1f050bc64e485930bde18e43b086f7048e17fc178861309523cf44dd87610dee091c1789043123617bc2ff8615061214cc4b282cf1725)))) (q (q (ReplayFast.packedGroup 6 0x2924090856d0e7a03c407b8aa102f62c5484c456d85662c2c56680dd003a2c64853812102da06640d58aa10d4603cc58a869722190aee17d88c685670aec15943cf82b22b3215dcacd214e056c28e8b268547007458c820303fe2c2c5198ae4851b007458c850f0a2a0b6c17082df15ca2c9c13081d683eb145428980372095078e105828d1d29007656690a7003a05640ae8a49228e2d0a083c28f2201007600e86ad006217ac28a8513167e041c9148af70086078c0fa8b0b03ee2b3408f83cf166a0aec139827d14ce011c151856d006e038c042802b155e030a2b6d1f5054707d4585922915ee00c4021801d0d5a078c0fb8acd023e2cfc08383cf166a0aec13e8a6704e6440407182a285772cfc15d81071dd10f3e0fb804304f63ba415dcaef168d07d656682a3079e299c10b801d0d5a48a457b81e30086041c018850f0a2a3f4c0748ae503ea15b412d851d05762ad41398083159a047c0b886790d0e02ba2b6c5150a1e3f4c572922915ee00743568b271faa08e483f8087029e2ad21e7cacd0566270c0ad8b2685672b34151c1591491078e59f850f0a2a038406a80db1616299c52489c31fa628945938ae504723f52083c3cf020d0076914801c820f143c28886cb167d007600e8aa1023203cc34c810702f62b32083cb15020d0076342812b003a2cd415982a3161620fc2b68a4903c6299c0ce828f0186007c087456d85462c2c10b812b0bd6143c28a8fd30e6a39320f1c685003a2cd415982a31616298c1e7812b217e2bdc0218031019e15b40b6811509762d0409181e294c720fc10b812b0092488c03e816d033a00dc5668a6714922b842b6483f8a22144c03a80e501da03a45338b3f14923fcc21d843f16a10a8e5798af703ee010c018883f054619d241fc50f0a220f3c5318f4f16890ace00e8b3502562bdc02180310a1e144413982b3161607dc13e8a67033a043c00f80c300ea03340738acd167e047c33a86cb87be2bac5a08623221d0ace139801d166a0acc10b8af70062160428886550eaa2a1c91982c3168a2d04066812315e90ace13983910332429a00ecaf7003a09cc41f827b14ce2c2c0729018803b2bdc365801d161607dc5928b3f01c22d1c1598aef8a1e14442eb8aef16892c965a38af7003a2c2c0fb8043006214447228b4514c60a8c33a8af381ba2b32151c11f159900761b78581003a196c164401d803a2d1a0f1caf30ce9007610b836f02562bdc02186b3006214443aa8a87168a0c6491981fb1682048c33a80cd164a2cfc91782c3003a3ddc59e852f03c60dd44af401d8b12144428983e7003a0f1c151810e964b037c5664af383f62bcc5a24b15891614442898495093a2d043698b3c95eb010c0fd867495e7143c2888b4715df187c2ae4ae181a2035c5338a49033a0a3c04280cd01852a1e2878511079e298c7258b4494c70f3c91a83d724322cf2519c5eb0daa0bcc7f64a2d84c243fa512c08520fd270e04280a291630dd4465483f8a221454139828103e22bda3d9c0d101ba298a378d1c10c4d1b662a390a0868b2cc40b7817114b10b2616490910f650b26164836f068a1bc44709091127616042c485eb053a21d41b989650db20cf2378c3450de20b241b788e1107e16042c485111c823fb414e483fa1221bc4519893b05921624287857b0a2214544e182fb107e2b8457990b9116120fe378883f21220d9a4e1d0910de228cc41f8a2d06ce2c5241fc34511c21fdc41f434592760b241b785890bd60dc41be887512ca1fe43fb83448de324ec164836f145a16242f5901b0de20dc41be887512ca1fe41a2c9cb06891bc6470909105920dbc2c085890a221bc4720829d0cca28924ddc5db1d0e459a378ca2d0bd60bd2164c93b0592424437886d98a1e26ec4e68599054a0d1c78987630e3a272428889c3241e1b62512ca2d0a1e1444543855d14492a1e287851123ae189a53ec5110a2a082c0f6483f9f3a012c41f4417882e2b1a41fc5810b120e0c41f8f9c8f6729f459442c985922bbc2f58a2d150e1ecc59c891a95df1bc454382c90b12160478f85eb145a1ecc7ce887524622bd419989b103522c945554a9b95362bba7cec5eb22f52ca63328b288f67406c3d94b39945a17ac05e82f496632a640c18a5c817b16242c08f1f0bd6144428a85131c820a7c14e838f017a06740cd8fda965328b43138a24950f2a1c592c131155b17ac8b94a8785b60b2437885810b12143c2888515150e39040eb829d04c24244378836706664232543c2db21221bc45168a87155a2bfe199836695eb16042c4829d14fa2ce2164c2c911c12a6e17f8a9a955f067407e4a7d8a22145410781ec8de348ec3788a7d164922c648d88b113752a7e0d489b094fb28b42f582f3123628b42888a7d15e639048704a7d945a2c5416d850f0a2a0bfc54f8af5155e01dc0ea8a7c95eb0b6c5168b150a1e144428a851301ee29f484781d5166201ec2978b290e720f1a557c10f03322acc56446f18de24244519c91b06b22732378ca2d21b11b662da85da8937151431d4417a1062b0a164c5110a2a09cc0f882c9071a489c57a42c984e616242f5849b05920d0c288851503e2105c5578ac3028e2904266c25b0579126e288851504e607c43fc87f7082e272c1c88af4859309cc28892270a22270c30485c1048e143c4dd851504e6) (q (ReplayFast.packedGroup 6 0xf8c20c86cb0a26143c001840f00be0ee41d6807900ea00f428382af024e0c242c085870dc244740528453003e01fc21f8031028a19e40298ab714b61a1c2458499220e2a5c0b68110887f049c2878a8b14f2295c21f84570d0e1a3438886790e1612b42598033102611ac24b860f11890ee601e82af024e007484387f1151a00c4029405f803a421c1578693223a4322001c01d0906421c15786d90906007484383e30a0e1b2c001805f1516421c21e8a8c80bf120c00e908707c6106428386cb007a0abc093803100be1c2c3bb83b90856014c76a87f10c1a11b42a48480877300748438a4d222a292a1dac031005e28da01ed2290f21000e1578127003a421c01d850f07721c4c3f884690e0a1c2c38884b3007a000c5458031028a017c55b803f212e43a453440038de6403400183b50a8e20923f8c01d210e12445a44713803a421c15786d9819a1a4c864808522510ee609384ad0e1a1be436c80df01ba1a4c5a48b0d0772078c91c46d9895a1c4c45d8c2716911b2e00e8483210e0abc28785110a2639ac1f28e2508760eb4245840f08561dd48648127117614b652681591519141e1578127003a120c843850f0a22144c5ab90bd01be141c73583e51c4a10ec1d6848b081e22ea283c507106e294a283cb4f008a0abc00e8483210e2d5c06f90bd024e0f8c54980310a59106600e8483210e0f8c157850f0a261b2c42184190a0e2d745ab8a53217a037c2158a93075a00c41f28b4f008a14b6029852d03ea051455f4507803a120c4218419055e1b2c84383e30a1e144c36c8b1f163a2914541850701be10ac01883ad07ca2c6c022805309322a740a281f515611b6600e8483210e1b6442184190c560abc36583e30fe2120c00e9087055e24045a98a8f149e037c37088bd028a439a480c483003a421c1578611135a141c8558a4d0dc2429236cc62b0a1e14440188a8f0c221b623f8c01d09061064315803f0fe2293c5668a6e917b120c157801d00be1c5c8a68a8f149e05143708aba90871624287857b0a2214540f98843040a081c10081fb160e2b7c57881d30daa42e2421c1f30a22145459181f903da2c0a20cc419106f0abc0ac8a9288330abc20c8159150510663ba862b0eee1064547477782b20aba3bac2af003a120c84390ac8db3210c36c88368aa3154455e8145152115460a5815d14f1152e5aa815d151900f601e850f0aa2151c2a5877500bd154601e850f0a2220d43bb855100bd22ee1ef84691da612b222bc17108ad1b3e36782ac907f037406b8a428f2301140218af88d97049c0928b1e8d27037c536452d96ba2aa45a744818a1e14444f289e70a9a2782157cad9107e007452e82af07e21a8c29686cb090114b630f85628903007456c883f14ba143c15783f10a2215845638ac504062b440708a7b024200c4289850f07e20eb4023803b0b0e15ec28a820f042a2b0c560852d00861204569847f086a021401580f101fe1a443498eb521d6398c17f9219153112060218ac501c229ec01884a907be12045508574855f1b2c15744198c2226b2157cad715a20f8453d8901147a036c15787910242048c563841915a51e465578ac103c62b0c0d68ad7040200cc01d8f1103c62b0c07280470a2a144c04690e900562a640788edd0602041c56542af95a2240451e80db14f62b5c1f08aaf15820804019804700761624287857b0a22145456285f9047a09ac45d8791117a1b6452490e915320464157827302ce059456a8ac908fe1914315836d05b60c542ba81eb1585240653d80470076038c0428a230232240454c4a23808e144c28a803b010a00ac0718a7b15a22b5c5578ac10402288c0708ac5156a0a3c19e8901a1d22aac0a8912915a90cf65658ac103c62b0c0d680f1010a038c53d85890bd62a6407e83010a3a19fc56482f7067a1aac1718fd5069e240255ac0470a26145401d80850056038c53d85eb2176030c88e842b15aa2ad407e851d02d22b2255ac5810b0e144408691b49447447456b8aaf158208040198ad107c22b8433c87050cea1a3c02385130a2a00ec042802b01e229ec2878511081e10ac56a848301fe14b4310841921222ad42fc8a2309ae11b2570c50f0a2601140208acf15320f9490c9070955f161c2bd86cb155e2b5453d8a63086a05a487f826115912abe56b8aaf158e1b2c23f8ad30c5618445198ab58bf22712557c6cb04261f141778a7b155e120c55a8acd8856447255ad0c515912abe023803b0b0e143c2bd851307de11fc09783ad242e10d2365c6cb14f52a8628785150472457c11e4a89941626b228dc5910a352a1e2c0858708a9299e28785110ac1298e287851324020eb2524cb17147928965b28b1316b527b6287851307da486a41fc0ab003a16042c3851114f61b2c22a8ad11cd611045678d7b08fe2b4c85784a1092227b2370c50f0a26021c2158f8f225107d602480f703e91b2e287851307da421c1d68ad5084a059c51e46a38a1e1444725456d8c3a1572240c50f0a260fc483843cf808e3e92159c26b06d90a8e90c8480803b0074544428d8a22144c8cf401d8b02007458c812105460acc58583cf149200dc1468acd214e03740ae80871686451c59f85030ada2cd432d8181059206ac3eb86a51d161b8407b830d05fa2a822b6cacd02b62c9c1598b0b01ba007458c90a7079e) (ReplayFast.packedGroup 6 0x36847048b590bb2104411d917487c717ec01d85ef1f2e1d8437b8613095212121e7c7950f1e3e5c2db846520d10ee601c803b0a8614a43f443b78a9220ca1c2c4db1ff5090e1218436802f005c3fb433d89ba121a00bc017219e1de200bc015002e05b419e8eab02850cf6035816d0fc60d1431a8037002e00ec7548385021e1edc0d48f2702061f7c879833c874331cc5d1814d1a190e562c9863c868b1fcc1a1c4dd1ff50cf633491e48567061c5f842af9a5a0b8c6a842a39a123f24669424d98ea46f4687424387fa11ea0f1c35f1e1d07865bb8c6d028e316a0efc5990b421e320dfce4b0c4d06b628587370d76090a0cec19d1016138c407419d89ce13b440d4107878e129a07ac0f50efa13b43bd40f589e213cc406408381ce020a056c6cf0355028e1f288fe81070f9c225847680af39b47d781e8809f09347ba401d85c2327a009c01d1532028c00e85eb00ae06fc00e8057155603d42f580fd003a2aac0518037019a000c1ce850f0a2a067452e834501a6020c5628fd303ba2b049158a7d0026013414683e70946067c766841710b5004e001801d159e0e5456b804f00b200d45618b4b035a004c33586ff0d66440c05681de80af000c00e80a300ae078456840578146007402b8059019a143c28a80d501c22974562819d1fa6041c19e41e1873a451c24341bf95a2035452e80fd033b00dc28a8513079d028e02d80a3033a036c00e8ad0833b028c06c80cf003a297456282af003a07740f18b4b15ae2b3c0238a9907e60334001839d0a1e1444253849d140a207c84d8ecd1465028e00e8a3c80b7436c001401d80b6035c068801d0146432451a81dd03c6294c52082af149614bc0ce8a3900060abc5258395146e05ec24e83b70e91067606b80a3003a43240ee8a5301a228d40f18a41055e292c29781bf008e43a40ce41bf8006143c28880391066146451f419d81ae028c078ca3b028a28da051c01d01be028c34989c303c62cb457e80f1033a14542878fd315ce2a347ea82392295067606f80a3003a1a4c4e18b2d02922ae2078c0df0146000c28a801d0a1e3f4c573819d0a322d5c34981e315fa06b40238037010a3a2c07889c300ae016406685890bd6144435582a3154a19fc0f082ff166e2c7414787552202031c71983431fd1067606f8515003a143c7e980a315ce1a4c0f18afd035a011c01b80851d1603c44e1819d166e06fc35581e1154a0a8e0fa8ab283c3015c02c80cd060219fa0dfc1ad00b206fc11c907e833b00740518693008e00dc0428e8b019a17ac147819d220203f2051c01d14fa034405181e1054629a4001801d03ba29cc28a850f1fa6297c28c805b00b2298429782b30742154c39886ad245e08e48a943a18a2a143c7e985eb0c1a1cd485a42b394de29cc28785110c5629943088a1c83c3034405182a314d2000c00e81dd14e614542878fd314be146401b80cd0a220fcc0f08a5914fa298429788351d9a299417f895083c30fcc159800301a2028c1518a69072a00740ee8a730a2a143c7e98a5f0a3200dc0668049025a3b3403e8a650416298429781e10dea0e842078a7483c306b402d80590d721abc38c81e103820c2c2a942b381460a8c2c0858708b10a8e001801d03ba03440518a730a2a143c7e98a5f0a32033414683e70e1e0134001839d14e213f415180370a1e29642518ecd14ca29f453082ff128d0abe22582ae8147028c158d1471af50abe28885132271028e042801d01462aca0cec19d051e030a0eec3f50d45017e1ca83b2807b0774082401d81ba037c3d9883f161a021400e8271161d007606e815d1501000e01e82af05620074001847f14a205744f6850316a900f6157801d000611fc15983e308320f8c1dc857b003a000c23f8a630b0e10d415782b1023e00c402f840f007a152c0ae81f507c22c3c8518aa7040a11b40208ed088330ac400e800308fe0abc0ae8b6087c7000c00e83e30c46158a1f1c3b90af60074001847f14c6161c21a82af0562047c01883ef0a1e14442ae8ff70ac2187425b86f1042a38943c883e3007a057489a8b2115d22c045a6823905c20f4c2ba43e3855e0074001847f0a950ee602f82af01be037458642b1803a000c28785110562389425b855d003a000c28882b11c4a12dc157847f152213f44d68a0b15250ac6157801d000615ec23f8a630b0e2a2c1dc8435007a07d453b811b010e103c02f8a8101ba2a341e98a910a0a0f8c236870b0d521c2436881ab02da05dc52b80e3018643fc139823905610f8e02f80031502143c28885d7152a15b454943b9855e0074001847f056727b4528405f803a000c23f82af14a200f428e805f1522058c542405f803a000c23f82af02ba056c597403d803a000c23f8551055d000e00e800307e21a8c00e800307e2143c2888f4f003a120c00183f1055e143c28983ad0856434c2c485eb0af6291c533821505ea0aca001c0030832017c001803d03f61064157922914fe0564520403d800610641578a93007a1f1417790b0876b0394083405f807a143c28a8fd3245242ca01ed22915b5000e0018a8f055e00742418145157600f43708a4e807b000c1578159151d000e3ba8419003a120c84383e30d9600f415781270006103c02f83b9076a014c21f8491151510fe01e8127076a014c0ac849114950ee6241801d210e))) (q (ReplayFast.packedGroup 6 0xe611880bf012d00de232845f12dd00b60918495032212b4776874880330bf486540178af216141374015802a06ec00b87990f8e00e41548037005a005c00c806d03d200ec3f687f70f321edc166837100a60c2436d87eb2352187c7b640538076005c3cc81bb00731edc1a2803700720be41a38f830b8500ee00a87c6806f00540dd801700d200dc00c8039007601b402987970fa20f8c2948f8703d21ed43e58783057e1f4c153806b0faa15544af809903b62eba035c015002e014c3cb803b03761f447c3878300721f4c15385bb0a52150c1a285ef1d1213447fd4053837600ec0298f870fd1014e3c281df068a0d44122834506a2106400b801900da07a413a874100a61f041b885c30dde1d9431c85ef03c620e2029c02d00d601a4036806f0b760a9c2ed84110a8620f441c91a900a509d61a286e90cde170c31c85ef0f85091600a803900761fa4294855505061fb20efc345007200ec2c7852b03bd078e01c803b0a52150c1a285e10bde15a44e286ed0aaa1cb43e086e71081005601687f7002a06ec01c8e35002e0d743cc82750f09005600a81bb007238d400b835d15c61e643db87790fc60df40d48d450666078a00ac1bb00da005c00c81e9007238d41ae8ae300d200dc00a806f20de0e1c063847b0fc61e643ed87ed08c209145db81591a8d09de60982811a6d09165f38c7d0502321a0f5c21f069e091433985c283770d0c00b801900da06ec0f583570a8609dc4248807070a20ec2a28437108d09de0f587d904ee1e1400b87990f4e0d5c2a183850fda1afc3f443578fda10640f587a7068616ec3f987d90bee164c13b878506ae0a9c4dd4277802e01a403682c3068609dc22942798bee0d3490641eb88ae1f6c0f5841884eb0a9c3f641eb8fda0d1422f859500d201bc22b840f08ee1e9c01c803b0c5e17dc0f586390c6e09d420a8d9f05c632a213ac03700722df41718bac83d7117c2ca85c707f601a40378457081e11dc0dd8015002e031c00c806d0ec61d6c381871d0bba17642a18279088a29ac1d791e70a7609d40f58c2a84f3117c2ca8017003201b413c827d23ce07a457d44698bee482a22bc02d08ae1fda231c59306e23eca22bc7ed068a1e9c76484190b260dbc2e7801700d200540378fb30f8e41bc06191f3102d114e1b391a48507005c3cc8785054e0a0a21bc1e923510ede32385ad06c90a0e00b87990fd61f1c3db82230505014e02983b683c700dc786401d803a376c1718c94837700b43fb41ad83b616fa016c41908ae106401687ed002e01a403682c30b8a193c3188037007210dc3c2821f054e06b40f187c70f6e0e349018bb51b1d06b62d287e9002e01a403682c300721e9c0dd8d95035a0d546c641ad868e190c0d64437883200b400b806900da0b0c2e28037007216b48d28e8f04d60d1c3e3821d20ae1eda208c03900764724294858f22e106b62d28239002e00dc01c803b15c61e9c3f4859d037606b46c68d95175636441fc864508223c0a016c02d0fe5007616e801c870b00e401d852685570d340ce4277802e01a401b803900da16bc11482c304d506761bc8452805b005c0ce802d0eb638841c2879d1d3e1ee2016c19d1ff613443f685930b6e01ac034803900da01bc9058f7b0c7a17dc1a3802d0ede1c7413b8e2d10521eb478788c10fa109de00b803900761e7440087a90a523e1c2a191ed0f1100b601d819d0fda3fec2688f7b241617bc13b90f31e6a11a40164277807220147168838833b3fec26887ed0b2618d43278069006e00e401d806f081e11f40ce846508c6197c6d08bd704ee1d8c7cb8ef3077218f421b883904823e1c3c9427780d201bc3f6840f08fa00dc0ce84650c6a193c231865f17ae00ec7048411007236845ac85b71ff6134415585930c62005c38e85770bb217742a185190a5220e43d2827700a9118e0ce87ed0b6e3fec26882ab09c6005c01d90f308c50aae2328593002e00e401d876f0ed61c7433785d90bba0ee431e8543054a0d1c29491a50f4a0a9c3c6419d9ff613443f68593007611ac4d690f3005a1dac337906d1ef618f43d5882706b63e1c3c5402d9036180c00b87a10fda3a040ce82ab06f200b2235c0170f423fec26887ed0bde482c3ad8e211d3e1ef2234c4e30ff5118e3cf8e9f0f75115e1bf87b688a7088c8e1443f86a2194221bc5ef0bee1eba20cc0170f31105e08981a487c700e401d85a70a550f3e2db85da877317d477942ab89c613c43bf402da0aa1f3200bc017007600b487987df09c61f8a154c06b00da0c82016c02d070a1f62016c02d0fde0aa42a687ec855300b428b8385002e193c034806d00de159c23e8667006e00ec5ef8e0b0826386211dcf5b0e71014e2a387ea805b0ee41c280170c9e18c40348037007200ec037802d135a20e440285a50a56197c2c785a9138a11f411d8792805b0ee41c280170c9e01a401b802d007200ec03785fb079e1dcc41387fd0b4a14ac32f882f1ff615f42d4882b08fa17bc268878b0b6e3a247d182a505520aac3b08e2b0dee117c23186130c2a203c094805309e23abc3bf43cf802e17ec1dc83850c9e01a401b8039007601bc3f485a50a56197c7fd858f0b5211f426883cf100e1e2440185ef1f4616dc7448761054a1bdc71584ff0c250f3e3188037007200ec1e783e3109208ee2db846517ae) (q (ReplayFast.packedGroup 6 0x1f1e17f830e842f084410b82f881b7036c06b80df176d036e5cc80db1a8d033e3e387cb019d1f36232846110ed1f2e06d80d516d1033e5d080cf18391f1e06b80df01a22daa0c1cd13184a060c66f47a98eea1ea23e2c19119ad1f0e5c2816719b51f06623817719f91ef60ae8c448f77049408d8c508f7313f42818dcc8e071dd438147b79fc63f7c61847b58a9222623d9c77f0a9a274215dcc1303223332140cc7d1906321c14082ba8133026443343f1990e05746a2428198fa0a045f34275854e09d446543c787e20e5c0518555078d154616882d30a2e15441cd4243848611f23d7cc7118aa05dc5f5479b87ee146c72888c30ac11e1e3cd82a70f0d1bd610182ad023a1bd23d6c5cd23711eae1f891b90a2e0e5c1d38f5f0a811ea65f18c5702ee31323d3c2311e5a0a7a02bc0b70712015a31dc63b08ca1e9622f8990855b3ea415646bb91c61aec47247a181a63072006c00d06f70dec452400d854e003422f88d28c77262c31d898287cb01341f2807c8f3f1bfc72082f68f3b03bc03e47998c4219a23cbcf67090d1e5686780c68f2734040bb8c4a8f2322a415388d68f1f04b4089478d8e1e3b841f984848f1718ac26084b702251e2601e88e083f70fa424f812d098507e6021803f182107de0fc81fb040a07dc6d541fb83f2368c0fd8db683f307e410382031b491e160fd82071a711e0e69f81f91ab10c3608c82fd0032449c186474f83c2057c3a7477f938a119423089d282a7053c0a98b6e83c33c140f04779998a34240bb8c0a830b1de40c48173030a2fc23bcc2a302e205bc5fd400b84fa002a3bbc147028a2e0a3bac17505650ece22183b285671dd40c582b28eeb300c0c88cbe8ee721540d4890e80df0474037476187a610f41d9470988861c223aac441087a310a3a6c3a300551cf6139838a8e6f0fb423e4607a22200aa2d0cd8702a231e2193c3510442168430383268e63258c3a289388e33089428785a90b1914c62da86090a8a17648358530887f088421f47139c763884166837520a51c2e7468e9e8bb7011c2ed4709819e0eca382c3ed204114862908fff221119f62158ff48c5f18bc33e4703980a340c0bb8cc0846f08dc2c646e180421b8237fc1b303d9009e794802707911bee69185031a251bde60e8d3d04fa351a359c6b319bd1bd60908125189d1bce26e8f3886f711941bd46f181ca01f2375cc7918c6051c5c14237836a08dc370c01f05b1083e025820f00f91b6e2818cb48513049414446d98362075a351d0f301463be20f5c2a703d519ae3358b9f1aba0594637466b8d46056c33546bb91e6117c475437b88be22da034c06906f61aea120c2410a3222aa368c03712d625da01bc03712d211844b346cf9a2e348c2eb8d2880a3030402846cb92820dd44fc46bf92920dd450a46bb929e0dcc4bd46b98a06140470943eb87d61892359c50319f91abe357897b129e0dc447b46af8d5e233c1bf892a8d5f0de41ba88c88d5706c429546a98dd613ac27384e310f100a6260807c804f009c01482d8852b0a54791858c869b17dc1a687668d472f1464c469385a2074a195c22306f20caa346c5d31c6d1a2620585a48cff01c418c467b82b62ea2339c80910961194418466b98de057c5bc465198ce057c5b8464782ca2e6a2cdce9703d115be26e90f68a6f01e47c6451b842a086c17a427986e209e205dc0bb057209621dcc59b09050cf625b89ac860b0894182410585fa06ac76f8104815f02bc19e857311a50cf605788d70b72118428d839d067902be46b860d11be19a405788d31c6623842758851080e3a844658533118d02be29b87410cde0ee479a88d0807b3b6445888c6801b261c15388d0801707dc2b78687015e002c006803c8c630a9c8c6461582621ce2309c1c92091184604381428c1f084c18c40bd83de07c403d8029078d005600a80bc8bb7005476745c7802a272a2e2c015109916fe00a92048b4b00548c2459d802a34522cac01522f9163e00a887c8aef00548e64575802a28aa2b6c0151c79158e00a8a088aa7005443f4551802a461a2a5c01520bd151e00a8e928a4f005474e4517802a450a285c0152281141e00a8ecc8a0b005433d44b3802a3a4224cc0151f95125e00a8ec68903005475943ff802a0ffa236c0151cb911ae00a8e5e80570054015407d802a01f222bd1170285114e80f90fa888b00541f98e72886f394c0c7817d19bd041608e8104805b0f7c01642758b4209d213cc2cb04f10b961a482e48833160c77e43d18bee20b205cc3fd017106ee07381ba80bf0f4402f4039881200e220ac387238910462c1920887f716d478a43e38bee1d321cfc035073d0a26101828884af095c8a543b383220464079849d001e388a016c4ff00590e161c2887286af0d5c6b7819518490e1642f8351109d0d5e0c0817f187d0d161a2887509d2266a1a2c4eb09ce219a1a1c35b06b2226a188c35311cd0afe00a91d51d750aa625b848285070ce40a1427584420d448b18638848b03dc8338f5683c70da41b6833505e9003e34486fb0162003c1d941df82420b8418641bb88960312091c0f703321cf2084c07500e6159205fc3f32041026643484e110d5025e046875e80df07e417f8311224e0422036c4d909aa286a035cca102b22f2a034c88910b20dd4430405383323d4a01dc0331f89) (ReplayFast.packedGroup 6 0x1c6c8138d7b0c9e40e417dc19f05f61c0c180877e8e37186c7fa464d8f2a1ea230dd05b0cd10a0608887a904be1934334403f8f7a186c01f815b02c60a042eb8cb0807f07dc38d85d7007d186e3de87f10f8605a430d47bd8f7a1fbc0ad816319711fbe6fd815d193d1f0e6a185d71ac11ef66b38c7702d236123ddc57d1f291ee62bc916c8f531eec3d487b916de05ac63a47bb8f76057c0ad816316fd1eee5e4815d02c22dda3dcc1691e9a2e923d4cb9d1e9a31b23c2d0910cd11dfe3bf87851a4a051465c478582ba052c630477f8fe234440a88d848bcf1eec3c2441f87d20f2a127c1a90f690446127826104a619a480f85ad2122044432980890b1a029420f84868b373d8c3cb8f6085f70acc18082fa89eb04b481c4111a03e462c32790291006044481381a1194e179c41a81850f7a0bee6888d7f1b0a13d4611424f849e194c17d8669203e16b4848877f0b361ea47d68f210c33038430c80988f5319a484885ad203e0bec127877f0b360d841c546198ea61ea22cdc653033e0e24063822b1e59093e3349029204e0bec80f918b0b361dfc0d087b9049e2234064818510e218642a4886c8c3318643dec82910d51ee60d085ad04d608947bc88788eff04b41dc84c28b373aa41e6cfc12012130a17dc66905f616b487b909106c2194c04990030772050c2f684c30712387c88c8fc10d6d0bee3348849203e462c2d683612052409c409888b049e22348ae8f432346387c8e383cd0772121c82284c3038e166c09787c305f6209404c42fb8efe1ef417d88710a9221723bfc77f0bae15243dc89a88f8707dc1f887f105ba186c3e187ef05fa13ec499488da05217448fc488b8d6e387a409d02922fe387c1dc9049090d044680f812d0986204c1f787950cb6068c2c1909d0221200e79a8ff48c3707dc40182dc8c332e9c6c281551a210e668d4853b073214e22efc6190bbe186a43fc15d02c22e0243ec703013121e60c2809890ef36145d3816718ed216e0b38b9890b31fc46c28167174d02be05788d890a339dc01543498ba20a7a00ec82b006e0d2400e885086933bac1a488ae90a336346da82e11909213e496846512651f9e3ee84610fcd2136131912c8d6f15f435b484b993637bc6fa8cf118762f1c1eb87088a33366c6fa85191bd5211e40783ac88c7118c35d452f8b2616444dc412192be15144ae40b3924e1534492401d8bae007201fc03f1bce37d46d68dd91bde326c61d827b02420f5c29784430062034c059477f8efe26b237bc39b00550b8e30e912a85bb00fc3f88d7f0dee35546bb8c1d108e1e8469e803102420f5c29780b281ab03546328c6b05ba31b216fc2df05c6326c1708d9a909304b488f4847983a110c6bb42df85c60b7c16e8c7a803b00746ce48438b26165c45a47258e4a28bc50f4841931611944d742e39b2e32441718dd8807f0114021803f185120fe12a82bc8e770fdc39d483d9eb20fdc2b2483b806200d40178b7a8ff7074480087fa90730e7400182550422036e7b585ec81b3036c06c47858f0a313c08e8c6a906f1ec417d4835833e0614180482b923e118448e480b901626cc4db42c5a0220b122afc55f105520ce0c0817b19ed030e07286f1056e030c0648023012220be1e4844e840f07f410340e18566026206dc0dd01b5036606d80e101b22e82416ccb302b22f52412c181104920ae80f8ec1098520a628184fd1c29209e19c85ec903f2144153884e901346a43d88e508e071dd438188090bae1eda121c3f30485206e22883e90fd508f6915823d11550906001826714862c24588824115b90fc640f83f088c7206c22f892f1332242c2318956903f207c41285d7194605746ff4825994a0574701481f9ada175c6b543f187e236f23f1c7e30575206e468898b125a255423189088ef31184232897e8603206c446854911150bee17d8ddf19ea0bfc6d842fb860233bc17d8ce486030bf41808da8830b1de40c2481b8a9a223a3dec7af0f8a05fc3de47c58f8a3072409c3f301d63b2423d480f8a263c02405c54d137d20260bf8c0c900f201466b479581c602143ca85e68f6f05d43db4805999a175c66e48039a96175c6c247e980821fa2400c17f17dd1ff60d9802a8acb15942ae821523951f363e6886a8fd7173c22a8451080a0f223dbc17b198d0a8e02087ea831f03743db418585460614601818f197d1fc63f88c708f431e843db47f382ea33023ddc11f0f751f8e0bf87e28fa70cc42f647a181c21e820fec20503fa080c34a8d988db31fcc3e942078d2a081a0ebc6d903ae1fee28a85ec8fef243c23289088d2b07cc34a81f68fe70f641f08dc2840f07fc1038d928fe331a42eb8c768fdf35042eb8d58878b32440ac8bbe87330e641e247ed8fda326c0ac8bc68fdb0b74488854512251fae022804319c51fa6021803f17e51f7e7f6821123c607423e3c0410fbd0abe025820b00f907e65c28b9b0f8e2e5a06ac2af05be0b84697403b81aa313c6358c7718ca319c0fc811d07c200ec37187c681ab035406f8be48fc705ec5fa4437886e30fc6b7817719f11f7e01f8bf08fb70efc8b047b38f661ed63da89ac8fb335c40fc87830ce91e16090811f0232333a3c1c7850f051bc602386f08fab0334067804700f91f4e6e783dd1b811f4630e86688ef306143bc817d02f22fba3e5cec90cc9))))) (q (q (q (ReplayFast.packedGroup 6 0x197431090c3223a216441c84c505ea145c88f85eb2346163432981a4804b00fc00484db0cba430c2e28858801300fc0048025013506f626f866882a731c40b28ba080af1d3c0f08153239e315a012c03f001247ba008cb8d02b23162004c0111ca23d8c30e84c1235206cc00482af04160ae40f44009801200fc0088e510c3a46a40d9847f0c5a197426086210c1a0b1c2e489231ec61444268823909521eec133907d041240e47c4807d035e0334139901300ae278c2f390290a8e0dbc14b813101de116c01280d59d7e03541a98fef0651009616d82c71a9a009404180d997ee0ab415d408390be0d4c4394025a342085a004c03f0022394430e91a9036614ec32e85c912463d8c288847f0106002412e824b04160e6424c91af0049020e28885af1cce14e42198e6104560d9c28b83bf20220c12004c03f002214442609039068e394430e91a9036614ec23f862d0cba188430682c712463d8c268823913c6216416d835d05da1adc814854706de04c4041800908e60efc2b68ebf0c7a1d6c71d832901ab217c0d4895a801340a48d485c9124600241c581e5052e1e72004c0d902620dbc4f1819b21f211540f980cf078a179c41d864d105a0c4c36f86e50d5a070c0de854f001219da067c03706521bbc3b2863d1081020e2f3813113c620ec2548d4d01aa116c23990fb010610ec1df8073019a1f1c2b681e904e6085c8cd9199019e1a1433a8ff318460f7460d4217842e142438f86e90cde0ca431e8862842f221c44088610bea3d920fcc2dd0dae1c7c284886b133a3ae449940d5907603643f88d71019e19d40208806819f1a3c402403b82b6057c5be4011807e00ec008809b8cd201fe320905880233cd401f803b00220f2431082f305a61e2c24d82f9146606e43e184c1097e085c3788f8905b61974306847f0c5a134411c80bf0faa1fac06784c50492174432981a5028601fc04d81a5013220cc0d489a68137179c3f4883b1ae21f643c186770d021b940fc809b0dc6357a067c2f30a8e067c04c82b30fce1eda008cf35007e00ec86f847f0792126c3ef80170cb613d48d385ed0cba130431084bf0c1a18b411c80bf099e0ed419c90030fd600441c482b9056e115a008c0cf10761f0c0088463078a20b43f6864c80230354008449b9e6a00fc01d82810f72196c1b782670bda0b1c0dc87bb0cba130425f847f079218b426884a913c6133c0988339200616cc0e5879f0d22433c0cd85dd08b611cc3258531093619460ad815f06a619445b38b7304fa237a325c2c70c961b8e24d8353127227044dc88df0a8a076c69f449b92be258c24d895c8d23050c1c5822b011a0d222eec13106de066c077807d0f921a441a987f48b670ce488c43c98c3a409a04bc07b204900ee01f82390c8a025c12a825d04961f448168f350c8a19a4260860d0f321f44152834708fe20ec26880bf13c6216441c82db05ea0b1c2f587c320720f242c185b30ba2194c2e784cf1d36389c09880cf00223afc31e87630eb61c7471d85dd006e277435d40118bce34ac3ec868f0d5a004401d8c7087931e6417a85eb058e278c268865b0b1a0dbc26284070a8e011c0cf86910eea1dec3be84e10f01025e79a8096861f1c943da85930eba18f204bc03f0c8a11fc41d885d05b619a43e887990c1a12fc26080970a2617ac41483c905ea45cc23981cb223e036457585f9212e424c2f390b321523ad44fe86e302b20c3c51c82ff1481025e01f864510ba19a443b865b06de130425f860d08fe3e1c4f187990fa20d7416d834709a208e42f6903905da0b1c16982d10d6e133c098809708e614c616e87290e821bd419486ef0eca18f449c89c10a6226e237ac95f12ba14c4494464b85ba1c7c3a08509134e192c4d442dd8dd219bc194863d12c5025e26782dd102e025c0cd814285bb0364267813106de20ec20f839b05ba1a44015856d011a0e2c75f82730c7a1d6c71d83290da20f1437a86d88d231f2419486ef0eca18f43fa42dd8bce35343f88d7105ba050c04687c71d6a19d434888058d5a004607f801101e606f466542dd8fe235342f390cf033607c43ec82dd0d1e10e440248778af216142c082ed04d5217601f885b8c8a21661b38839907217ac2c091730666196a41cc5ed0fa60cd47dd40f1962e28f491080f0849f093c180482f8a26161c41745a98b5241e241ac2190de120a628985110b0e0f241a547bd8fe2216441285d70dff2e840b38d7c807f38c401f434b8b9e40f4227427f84f609fc608425196fa0584658411186960d644b1403f9052044430e87bd0c5a3d9c29d8ee708e640b40e681c70a1e17b47d084c10c4212fc41a82610f2a0944861807d013a214407d80f905ae1bfc0cf8349071600fa41ac7a90cba0d9c19a84c89053044430e87bd0c5a3e84816883922ae1ea2412cd4b10b631a228cc3530a31200e4018c8881c3067c07047098fa60d9a36cc6d9191230c45db8dc70e1233a2409c1810131200e0ae8dcc8fdf11944c247c384161bfa3dec111097e1dfe8b58f3520b91c6e281886a8e0721dc43f8cb902b22f6a326cc7b1a6205645d6459b93a227c44e8845f13b1038643e80e0850315ec2c4826c8223044414091370cd10a062cd8281203e462c08890270e0604b432687a90e360bee32782fa8e0704443268281203e462c08887a9203e) (q (ReplayFast.packedGroup 6 0x39bc375814502b22e52172cd0119d6175c67e418f831e1e8216cc065041103866e680e101a6311214fc7a513010a0e44189ac806f0dbc1c38389006d06d63d882d9036a0a7a01bc0370d7620ac1f1884084eb0a3c71340e181c23732126cbbb17be175c5eb423f80ce018c261423d991a32f42eb8cb482e305c461f42319c2e37542eb8e1c8307096c8c7416f830605bc6078177199107f62f6862705d23c620fcc5110a1e46fc512400d806e20ac2cd800d05ca0dea0b7c17102de30020ebc36d06d2411c7bf82cf0a22075a0f7cc8d0bae32f2012c025049907b66c08cb5028a348a0ebca250a3615820dec6cf003e051465a40d9828a323206ac34106d1029e646809b828a345a00fce551a9d00760ae81630296316a004c1bd014e07b400f81bd08fe029c1f9870f09a2116c04d8971026200742e7800909521f443cc85e70cb602640eb91a309b6101c23e9021108620a41a580cd01ce400c2f686d322620b1c40481d905b6173c334865b071609cc1b7860d01aa35340fc838501b21f8c11f919883af3aac19c8f89057a17b446181d7046208f2053c01f013600742b985cf0cd212fc32d80a7011a07bc07d828283df17b4728882e814f173c40b401f814e06f400f81ed8cba137c229401f837a029c1f9801d0136002400f84a90f961f4479a8389070e066c04c836f09a2116c098847d1052210c0398061200617b44ff813b03da0efc28b880883db07bc16382bd01521e4479581ed0d861c7c28481fd0ca209261948ec3118107f64af8929119646dc45041ed8dd219bc4608275114102a60f680a916e6057c64241ed9a862e640b28c68837b38c400e40a7803a026c20385cf08aa066c32d401fa1fe029c075801e814f43fc2e784551e2e1024053409b8e72007200fd1351c86007c04d40e199f637946d98c45019f047400540a982b2056c5d940978cba20e41b4407f833225c200ec07f003a4204004901f0152390c01191210c36002480f80a91c86100c00f913521fe026c8f780971d5a3edc29d80971f6e00247c8855f05f5026e3c7819e80ff007404d81bd013601fc0fe801d001235ec80f80970822462c32d8431205603841f783a305a20b3c334855f049207b41c585ab1e3e1e9c28b409b860a033c00e81fd013617243cb853b0a820c447ec846a860b00748f780cf0b9207f43cb8541003a14ec03f90291f2219a4321835f07160a5c28884870bda1eac0498618819f007404b923306260c1400e809703fa0024067883d0cd10c4e189801d23dd0c4e2438305803a0fbc261812f08fe025c0fe80090cd20c1489b80ce860b00741f781fd08fe0f24182916b07590c1633483ef1cca0c12188c2f91ffa121a11ac825046a05840ae8b7280ff01fc00e8097246600743348645012e07f418890270f2e17248148541219e43e40d782068623007433486451af607f418283b90efd0c161768ca684933d9c1d58f6083fb00741248009060a137c82d85ab203e0d940fe918b07de10d42618063092e0382182c01d0cd10b766a1817b19cd0926124807f803a19a403f87a88493216c6bd800906ca09243e9801d0012157c229902907920fc440987bc8493002420a8364848309041248b7d028e3172124c14502b22e42120cd0b174205346384235977205646454231a1c21dca067c0cf05e5007679a801c84130ffc3a686f681c335ec2f640cf8d260be200ec61d00120074053801f231e43fc8bb84730982044c070409986660da200ec4730cba130431084bf0c3a002416e8305003a1ea4268847f098a033c88f800901323aac1c491a3224214ec10483b5109608d41c242098412400c2f681430462023437083491c820be204cc009057a0264104ca470bf10266004911f200617b419c82091e86468c04c91210491082619c82bd033604ec07781b90b3a0f2c8d4880904120be20dcc2bd07361b644258f2b0f0e145c1a140cf9086033c75583890da21f34420884f06a63fbc18840cf90860af400681b9019e21020dcc2f30bda230c0eb8240819f0dbc09882c706721b441a980ce803b0c1416e84730cba188430e80090cb640a42bc85830b02174420f90030626134423f839b0bda148c00e884903723d0c04c8249909608d601d87c4837310548c090310ada145c0d88398803b0af412487e703720be400e907b046a142a1ccc83705be240a189c2dd0f510c1602b82dd8cba00241b4836d059e0b74199917285bb1974004836d06d20b3c32d85810bd90aee8708773042d0ab60a78d0e85470bcc17c85eb109909262cd863b134e15143f7400b85fe002a121c5d105861ee210bc511158e2b3c54c8ac31696127417f8944840f0b4417a41f783ee0a8c33c420182f61fca0fec2430861070e12e8f08807f081c0fe8d8b040236da012c75318be051c5bf4009807e0024012901f038606f47fa41c3807e00940de8009004a407c045c0a50116133a012c03f09b600240e18087004a187401f847f0c5a1974310878d218644747fa807301d2131486885ed2006085c3298339102e050c867884d05f2118c16f89051222146448c4217a052196c764841f228a06c437b41e5956643520e1c03f001211fc30e862d004a136c86184cf22e615f42c5808b0a8e43bc05280730ff50096260803f001209841298265004a136c0e141e18b022bfc32d41c3810e) (ReplayFast.packedGroup 6 0x17c0868049049a06f47d58087098a1bdc26e85ed05a20d9a01fc0a902da001423f8f35096e122c02f823d05ca03cc08c87490d321a3c07f82db049a44740b6848b047a0b943a486970d3a046401881bd1fea01cc0c782e500820c8c01f8081057102a600284b723de02a423181bc8153017c126408183de19b202fc4b723de0012000c08100022eec6e48dc500be30ca040cbdf1c1e382c02f8c4a800320ec054820505be000408f8b8319562fb402fc05f010240cc0584001800e19e4000866d0d0e1be4058805f18810e8e5e7815919550b7e656815917a108c61d68c8c83df43341ee8e18825b0ff422741099dde1142002c0050a4e12dc5b18ad91f6a13f454440c385be030a002c005021204b472484c8821307bc00284b70a4e4564118830507de3fd41d18e510211083e006820f1d3110767f58c4a83df149c29883f3060a0fbc20e901d03de1124253453187e61c1c1f745279af612dc002866723661f4c8f4424f849e0c3a290c5ef1d1104e65fc91a0826b04d409c428b84160a2a28cc1310ee907fe2cb863083bf07fc0ef4439823210e21d1c0fb0745085610a8520848b065c12245098b7a171227ac55b039910162029206893716ec8d64499839e2e4a24bc5b5144d117e4fc845f13bd11ae0bd817f17fd118e2f690030745002e228800b08aa013429343c580fa145c28d4349985e3512002c3c5000a35ec1a484b7096a001418d82e9046239447a543c5878a115e7708486878b00146bd83ef069317b4174922c866b0ccc1c64005800a1322188c451093e067a002c00522b20c44861916b23ba131c2d2824286270ccc1e24311800a0fba17ec2d1036d08d66df8ceb05fa36e2002c0050336023425b83111d92433c814879501c2031c0848234862312dc33340e181ce462a005ca870bd900160b68137027638c426391dd22b245ac2c38473096a0c440cc877f0bda16f44288517223206cc1b286b71fea059c2f3818f01c200146aa8d3d19ae002c60e40e181c2200c0ae8c5517d632440058c80862312dc8f48666807f1a5401f42d9866a171c2f642b99c160c446e242b7887a3722155ce2d041e3edc0db82d883a70984727807303a502ce39280b30a9a151448b8a3111fa0aac4af40b3856e152405988f912be0aac51042b7922e28a44be82ab11f50ab67408e85079d0a7e28985110b0e1604380429d8af215fc14e415785720adc03e401d853e0ab400e8c750292317a00ec01d02ae315a156c29f0692056c156429f853e31b400e8c9c853f0d246b281451a39059e3bc829e82ab14748e34025804a0c4c0aa8b8b02ce315a0aac15502a22dba128c2510dfe31c211ac2350e06175c3de825184a205640ae8bd283df07bc39f41cd839a40b221ac04d22160efc3fe4037806e344c0c38cde87af039c7ab403782ea00da089d0631b0e2f740a38d26801b0fdc83c855c8013003409680090caa044c2c080f887330fdc72342df82fe05ec600400d801238cc00686550b02195c1cc82df08660f5c80188270c2110ce214847287af0024719800d0f2a3db420f839902de0f5c4334431814e353a1ebc75503d90f363aa8a10878b0da41b3826105e9058e1e2816318f10f160ae83c487333cd41cc43b7935a27dc50389f28733003488e800d0732407c7fa819e873300240068f6d1c66195425f8795083e15e42c18581033e021c80182df1fea11fc86185ed00e61bdc1cd85171e321aac2b042df80124782006cf350019030e66f81911849003616f8f9100120b7c1db800d0cb23db405f881b051e0af48048fc1018500361eb847f001a114c0048f6d076e0b7c81383cd0abe3cbc147862d07310f5e00483ee876f00342298009001a3db4813824c85bf00340048f6d204e0b7a035c06b1ad10b7e004800d202e407c1e690fb049b093400f4243876e0d9a0dfc19b1e8506e60dc919d234106e65fc815f02b605fc5b3417782be056c5c140a987ba0f5c703403782f63322008c011028e05145ba400d9e6a002432a85810cae3ccc00680371efe0e2a03fc7af0f8a05640bb4037801a002432a85810862400c71985831eda107c7998037027617b426382d108fe181c03280610586090c3c380a8806f002432b8387001a19542c08431200612fc2c18f6d1ede17b4263809907920ba423f8f87037d00360048431001a19542c090030cae17b419c8f44801b10c4004865703360e1c32a8581200601fc71984730b0616142bc8f6d083e3ccc8f084d108fe17b488c86e10a563dbc57f9191006e0c24311800d037100de239803705bd08061008cd88863002417d4411869e0d4c45744098a2e0bda118c231003e057411e43998796102418087b3073110263c987cd1c31071e6bd9003205a071c42843f187e22f7a0bbcb8902ee2daa201c30107ff2f7c6c483f182b232f21f7cf6923a50936126815904790f2e6c487b31b01058e0b18ca0878b05a46b442df85be24341e2890a879316142bc826b10ee44621e2c4e1121d0eb60ac8bba827304e41d5c2d500550e8e043833502850e663e08d80870b01cc18c437b9b020d2e5eb815919690d260b4801d02a2341a188c5d71c110c1618883051976052c6314341828a056c68f41ef8b5e094c2c641bd803e1b3c0de814503dd0c4e3a98025029605845b64311860a05140ae8d26860b168468942fb8dd6))) (q (ReplayFast.packedGroup 6 0xfb60b389aa87d31abc6f443cb8afa160c2009194830f341c0c38cd0878b12542488cd487870d3c6848193197d0f0660b818b1a0d0b161628472876f059c22e43ad901626d480389c4870b2ccc29b838508f90b161628e5920150e6e03c807108f50d561cd86b906a90e6e35c8d828733164c7d3435589fe36021a7c187031a334a0c4cd13184a06246b7434b8256448a130c261134a13844cd42e585ca1c3a1a1c9af06b20d6c44e433d867a0d6c1a988a2867b22e41a78978864705846b4413392d2277c099893c80d301a44bd8861070224aa188c97511e244cc4a3406d80da277a187ca17142606f42a28a0c861b17dc1658eb08603058c6c3815b19750bf6200840708e50bee0758ff485cb0fb41f3839a85bf25b449f89e88587410404390de8573180c30289428567256c4d889ab115216dc110847912650abe05185f084a30b9c128428f9fa20d3c44d425184a20a3c240813d133a26c4278886a851f0944332895b135e0d4c1478dfc855703fc50c42518cca092e1258250852326bc1ac890e851f136479a898080170c5c005428b868622bc1aa8918850f1044450835b12c50a0e465835311bd098627384e3131d09567e08f4884a3361c2808e1a849f198c6fe424d935e0d6c454424b89f213f46c14211841226b20aac15512f1082e5448fb4841324cc299895a840b271449b830b1229078e4bd8533129d05560aa8a1a839b28644bb8133129506f64a68a130e1623d20dac9610a6624da0c1c92f0616242a0aac133129903962c38505099d0356166894a8163011c0268450815335bc2818e00811f0e1c32b402592f223d4899894c80170c5403e40018002002c28886d5096e0e6401290910b0219a432a402580060e743338fb515da3bea005c0251c62137400540818162325a012c081000200940c181bd011d009600580a9010200040de85ab049a05548ad802481530004040800b096e199c738818307dd0206005800109be060c32281bd0101023e0b3825080bf43944d8400d8d9625ba005c001097212d400686f10422011c07285070016023c06a9148801b02a402f84b70cd238cc000800b087606f4152848b06ae114424f83c3073200340e681b51c32362428e8ebf0a063da4290833c839b000425b845107860e641ab830105063b9c0f78183041102a602f84b70cd2002c0f187388017017c0de8001001604248c080e501820b0c41f82bd0416092c0478e3108fe10142a5856d05fa0d9a047c73900bd002e000805f037a023c00580e501820ed485b828b057a086474c84b7039a19a478389db0a061ddc3da8d288017000402f81bd08a20c4402683e915fe0264199800b1c6612e40ab838c80171994329800a811f096c266838306d1017e25c84b5000202a402f804704ea023c75e824e80bf02a400084b70cd206f402f851d03c63cd410241e38666031e72d8655071d017e05481bd1e6a12dc33486170186017a054c001097212d4054804701ca1bc42838211018e0ed48aa8e9b01ab055c0f140c7800212e425a80a9008e03941578835011e12dc33480c70cae068406a849f04ba055c29f85d522a1031e072828f018e024426740a9800212dc33484b9096a098428e82550cae46047d5836902ae0fbc1b4800108fe131405485d50385095625b86690002098428e83ef0002098404c8255066606f425b86690a3a3cd425484d108fe02a47c2839907960d2c10787b3076e11046254261800212dc33484b9096a067c0d1804904c23dfc1b4815724220e32130c7090345041e29e8106849f389c0ab80d4849b1744266901481ff03fc22f846113a9083e281834a841312dc23f823b102e0e641ab85790a46100a102c3570f9a0dea0f7cef109f613f46c041d7850e0a442c641bd80020fcc79a9020836b34046c4841d1a51063e2358c2082df164c89d8394801b16dc2da8890800b062c60c4001800a000425b91ee80030014000800d144a0fcc3878a54801b0014000847f0af6144425b800c82330b846ca40ff88ca117a04fcdb919d632341868dbe8003001425b91ef000a000425b809f01fe11fc26d8ff522ee01cc13282610a563eda07fc005013e000425b847f0232136c11d80fe82330fdc2b28ff90aba1cec2d481e281ff11cc04040a986ce16f4262813b01431544728409f896e00148f7809f05f612e4054911d0142000417d80a9013e0fdc002870f0e72017a050c5f302dd027e00083f7000a12dc17d870f01fe1dc423f84b907ee137c216800d03ae0984050809f1c5a083c2b380650342067c253911b07820f141b340ff8002001425b82fb021a07ec02484b907ee1c3c07f911d08a2059c0f640ff88fe0fdc26f842103ae0e6c13080a104a6027c15583c504120b541b340db843644ba01ec03d1fae1e22059c0e721f502c60ac8bc2810302040b38d808103059c1a5405f8f9a07b201fc519056605ec4004001800a0d1c25b803f00be020405480b109ba11fc23984051f7243ec07380cd00c205b41f9870f08b6134425489e30e7204dc09e856d00020c3c6c440019f7238cc21d848b000211242f682d1036a02cc1f84081800a017c25b803f07e61c3c22d8347095202a423980b109ba3ee42688080816311fc29482ed08e63ee487d807307e614a42d480da8153136c0024081849e0ffa01fc4b7000a11fc054803f03f6) (q (ReplayFast.packedGroup 6 0x586178815d02c22dd20fecbbd191e35420d3c549034d078e09e84b320ed02be46d80af11b9051e6b48bcb028e347a0e6cbdd1bfa059465d41c7801618a20dec2cd1f263b5c18340ff8a3646fa012cfa11209001e0128415000e15cc07f4007933a06f400389ad135626444d485b90762152479a872b02ce26043a1904c800f00940de80ff000e197486786250c52150c4ad865d0612195c1b7893311ae26a41668f9e837b009407f85731246137470f8e510b1e06cc20c41a7a3e21c9c0ff414d8cd2196207fc0ff082a009207fc9af12b6009407f83531e6a0e64867814d034e196c1b781bd0dde1d9431e84d109b2131c3ff8688834f433c1a98583034e131c37789ab09a207f20a6c2c7059a1efc0a641bd8ad20ca43d181310a8e05320d3c5830b02133c2f68131058e277446b40ff800e009407f84d1090503fe48790cf12b626bc46b80ff07c506768db89a882af04f40d3854a804b009409e81c680bf170c4994025804a001c26e848280a31444028822d0d6a0efc11f4025936200941b7805f12ee25cc3e789790b6e164c3018e7f0ede1dac38e866f07a2241c0ab83951ef60d1c19e8975091e3e1c0e7822b074e10220abc4d91e6a25a202fc9af135600941b783530b26117c3b586e90b6e0ae436485e1065219bc1558394804b017c01281e3135903561bc8e290655030679a8e31080e1ad48d88893009a14dc1f382e502ae0dac035405f804a26b40e68025135a017c4bc85ef018224ac4bc840304c638c43578f7c818325e4003823301a9017e01289ad02aa00944d680070bde0d4c0ce826301a9009601289b10cca0a2402f8de916760da41b382a1037a27bc20385d30182070c7d742a18572001c06a82a10b6e164c22f86c90ed61784374866f055a08ce1318232855b1d5c5c782ab8262134426442a184c60ffa14ec48d0bee18ba0dec30f235606f2131c0c11e6a1ce48d881370a6e105a0cec5b70b260ae420086c881ab0ae40ce897701aa23ca0cec2b305721abc73f876b0cde3c4c2c98897033a0a7479e8974829b03942f64025800e1444144866504c600943d685cd054218942a185570aaa002c05b82ab029a26aa155ca1b1db637a417485ec829b26c42c982b90b6e05342fa897521c610fc15688ab054a3eba150c28906ce017c6f440258cca098c28886af1bd20da41b382ef062e149481c802502620682131c665000e18a211fc56d0e7105362db82b90b261b248b384050ec61c741e785d9054a116c15040258d5e00940a6897b1432283c4a785930bea0b34758822311ed053615c82b3062216642fa86c8802300440a641138f96196207fc8d706e224ca003c3f1000d01562f78f551f85001e0e38055000e407c26e86671ce203fa036c7771e15015600389ad047e407c32f8055027a1ce475b918b00da13440f68921055617bc1cc85fb23d618dc3ad8e2104c639fa036c2bf00d903fe7fa83ee80db044c1e584ca80ab001c79a901f0116197c02a806d068e48540b2867a80db38c4268873902623cd422991b1135a1abc0e6842102a9015600384530cbe26b41ff89ef00da100c11985ef1f861d6c710837b01fe100402a42ed828a347a06ac0d51fe10b8e268839482af03040ab429d87320a740ce84d912d10ace2db8fbc853b0e6431e4289935e0d4c4ad41578ba6055c7d742818dde07f63b28394800f0fc400341c586ce0da416881c505e9001e00381c78e7207f2003c007097e3cd481081c71ede04f44d889af135607f44ad859323620d4c0ce88d6829b31ac5cd814d1a09098e1b7854a83fb26744d884ed1321001e00387150cca001c39c8f3508e607f413184610aea100a131cf35000e1ce4332847303fa133c2c384c1083a1a2438441fd808e0f32003c1c71ede071c0988007049a07f46b48f3522f2056465041fd800e04f41b44007827a071c0fe800702c7058c1808dfc800f071c0fe847f09a204c426084db000e098c140879b058e26bc4ad805f06a61122140c2810c4d098e42484c509b61344098842d223a06941b7838d044a3abc159828904c60b1c17b4007852235a46508159179610b4045911d00e6001a144c403089227ba003c00702da0a446dd8d69194237b46fb803107b20a2418c8ddc83fb0d9c0e381fd07de3cd426390c30d1107f60e382e309a20d9c1a38131026e136c18f81fd0f360bb416383c908ba089478f826b07ee0a740cd825888bb1abc22e41fd8c4e0c540fe431f85921f5c28242e386ce094c13282b39092021c23f813709b61314861831f223a16340d2838d235e0a642e69169083e181a0e3c13d09820b8c09884bf056619941738645027638c40e38811103a13b441841c7838e1dfa230cd690682328222fce8120e6180c4a144218b26108431e85e10bca1d6c7108e8111ee3b8c4bd445d88920092227c72d22c900960128a1a88930e64210442d85f610a422b44218c7a1d6c7108e3b065225ec4bb90731255100e4f78353046725cc201897a836f08cc16a81b6883b4604072903903410a06140862d04ce3bfc2f6408b9e6a3fd404540cf81a6033a208c581051a11621fbce6903660fda173c4dd05cd0f3602683cd102101b64f7806d09b2275c27689ce880b10044b9840389da25ba200c6cb0ece13b44a143ff9432280427689f487ef04ec09b858f08fe181a1f8c0091355) (ReplayFast.packedGroup 6 0x77400a40138a22016c25b800307e6160413880dd010a1d7a001c05b096e000c07f805b0a22144c3698007002600d431080e50092012c10b85030a5900d602d829f0006001c2c0865504c1004e001802700b617ac2878515155a021c0098aad00061444289805b0da6009c07f85eb0a2a189c18a9085160a26f40fc873504ae0bda009c62105e6074c17a400380b612dc001839d01fe2bac02d80350b0217ac28885130da60a7c0ea90c7185a03c44b886a900260b2432a80090cb618843228aff03d2026417a82391466072c84981f7042e42a449b86cd13fa487454d41d580b60a7c28885130da603fc00185810b1217ac2bd826b0c422ab40fa801303d21aa4164865d0012196c18981d500e607cc5af8ff5226a103c6b9839f126e2be417f8aa283ab17ac179850f0a2a424c0ea82ba84d7016c2c0865504d60b2207fc05b0bd6143c28880ff00b618742c08655059212dc135c29f0d5103fe07f80268283161c28a85130282142a131c2ef04d5093e033806108f9081e07b861082cb2f940b28b6883d307a4563811d153107a608d8125153907360d7820703d106267e6843882e70df41bb892a82d706240be8173181d057e40f886e829f1ee413387bb1cfa07520a4c85510e20c2c42b414788c2053c1568c78820f098c60b40dd885229d205ec2df13d50206000800880d702040a34027804e041c03580bd1d960374706410ba1e60f1c77c40dd821612ba05ec31b00d502b62ff82a0811f0e8c6ba406b80d6041c7b740818102484c68940818292057c5ca406b804e041c78d806b015a041c1b3808f05560202035c027020e3c6c08380dd011e01ac15580bc81bb07fc01381071e3601ae0568107010211846b4806b02c60a948a382b881ab037c8664081817a0b94040851d1bb9033e0e680cf02d605a45c140cf86462f2a040c0811ab502f66ad815b192d02b601380ad020e3c6a056c10702da0bc405690cf1eda38cc32b808f0332066c57f81ff19e630f46ee8dbb019e060c6d78443017a37c2056c2f1015a04f41b340ad85e204f408382f1026205b40ff8ddd1b7635a4101812501ba093c4d589b112b626bc4d6890f01aa164c18682210159093e6b482bf09fa0b2c12742f1820e0bc4047836703fe1182178c2f106ce0c04155c247054a41541554301820e0b92178c02705e207fc2de81e285e3041c23042e59a36356a165d14705810b0e64d8bc702b235820a7c341029e344a160c06b02ef05dc5d4816518f10ae636d815b05710afe6b482b98a0637da159c159196d0ab60a48c6282bb32346a7815d1ba90466038808a813f027c08c8c8c81d303a402791948557139c0c142a5935a427c4874289882622ea0fec1fd23260a246a842a18bfa254a14ec4cf01ca0f2a121c2431ac50a3e28184ff0741054e5d88c7f02b234ea09ac1351e49041e0138153020e0aa4333415389ba054a132c6a70355094e12982650b190a3627f8d48847f08fc668409d872e028c86184f50c020f9404e802a82a7041c332403b8076054a144c64718d508fe6298159170d05be848816e840b08140a4815b18b90816685814f18e1041e01381070297101c70f8ec90e720664119410d93f61282083c289021a009c32e8d7b0906121c1dc85ed09520b1c0a58131200647a41b783870ca606643d8880f047e041c1a380010a86271410285df0ea21ba4194813e8297009c241831b029600740008204851313740864279876e0fb20c1c183132d098e5f481451811043608686688487140427f8d60821b009c11984b71df20434241805b046e43cc2e4902905820664384880900ae10ac1e3423fa0b644dc4234237a1e639ac77c42339d9619a2113c4391f9a432a0b7c2290b5a1ee43dd858c809f03a4027902e822301cc33f40278466009c0b789a105ce089c32e811084671834013899f02de137417382270cce0024241422789ba1bcc09e8242804f001c2708007004e089c4cb84ab022205bc26e8f351c3e25fc17e8995076e13540048e10844f04440b7865d1edd05be0b7890d000e1384013890b02df05bc4d1800709ae044420a90cf12b223544cf859304f224c20b7c00709c2009c4cc8359004e044479a897f0b3e10541b38957132a00240b384731be62cac249829c829b0a9c0b74111804e098400340278ae6009a060c9bd03b6236a028c9230b9e101c2c68227099e1f6c2b64027804e1344718402780a2009c06089171232240c83791d1120a22fc1a985c31d863f0a060c14d004e001c79a811106ce1ce433480c0829b014401383870299054626b83530502170a013c0510466474483785cf0cb6198479a8739033627fc40b828d07ce0544013423380a23cd4837866106ce173c32d8739026e0b0c0cd89ff102e0f9c17d902104ce44642f6422d9fa20a3c48240519e6a01420ffc111120a0d4c48c40518ae6014439c813d000e19940ff84e3121907fe1b38111018106ce2ac83a882a3172c8dc8739080e066c22c83bf0ada17b411b81b30b6101462b9905500a1046608c8db8818335a42818df705f601aa028c96512360b2c00389cd09ae0d9c3fc92250cca27246fe8f990eb638ec39c84db026226344ee8329065a1194470836f0ae205bc06082a500a1052e0a881ff02ba052c62c41ff9a32324a0a8cd051aae0544635416182c2324c6ab81591781)))) (q (q (ReplayFast.packedGroup 6 0x1663348e32808b0d6c0a64043870e044a020ce25084604b201ccd6f02e23482019c089007100c60468138805f12dc180402d89ba00bc1b0802c805f0b9c26e8f3523be00b41af82a506360582016c4dd236500a625b800880333e6c31c400d9a9e036468b80191ba600341a0834b02ba3234118815b228e08e46dd8dd118661104281887b08a22214000808112e20c444448ceb066605ac6df885321120dfc34d90ca80330d2c006850110d500361bc8029001a30cc88e802d0d421c5c34e80191ba6353c0198ceb023601040ae80430a020174256402d806633ac0b6802e805300cc6758019092a374a00ccd4f005201146a7803319d60034619802d02da176c0978c8d1b7200c46df823500321a7c37281df02b605646ca8dbb145a2eea018c00d1866066c2184029801a30cc01680311ba2176c0978c8d1b72003461980e71a9e056c6dd802900b2035c5dd809b00660034619816d03363cc404f4029806633ac079800d1866353c01481451b7e066c68b40319a9e00cc675800d186600b40b680df191a03cc218819b1b7e00a46dc812f00621d2434e86fd0462038c1a7836a806732346a7800d1866065c04d40318916001a006c0651a2e353c0ae803119d606646df800d1ba61404003848b014e140409383df095a1c44844400d80ca345c0188ceb033236fc0248d4f02ba02ac646823102b6451c6dd8dd10a061104003865702120b640064031804e353c0188db9191a056c1748dba8063019468b8031004e0b6c0b68227191900c61848101004e353c0ae802d05fe08d46d38c8d046207340ad8293053236ec1059177098a094a017c749191900b60328d17005e353c0ae8033191a00c46e9812903e601cc0b685010fca00b40cb8c3301a206ac35286a70cf243c41ef8dc51ba2108c39b402d805e374c6a78501005a00cc1848235126500b6646802f1ba6019468b81990336353c675815d186600b4053402f80ee01ec0b68c8d005e33ac06a84c301ef122c01382db0311035625b8d4f00ca345c0ae80070a06029e6e89147046100be0328d17005e03dc258406581b2353a022c5031ba1010e214842b1ba203546e2402f9a9e00bc78e802f00e6019414e402f805e01cc6a78ff5046100be0ae8d4f00862eec2078dc9006607cc09280d7005e3744211839f1b8900be06b802f1b9201141e982b70a064622021c40f1b9200cc214842b1ba237146a7812501be07cc1cf40339a9e0de403980331fea029a019cdb90426086c1bc815d1bae00cc2158f5c806736e410d83790732084c6ca803300e601ec03b846d1b4e010c6a783a11ba2037c0f983410cea1ab41bb81c087430de403d870f02b90e666eb83e107ba37447708dc486f308c46a7437785b6009a1b5c59d1b910c4600391a3062244821a7c761222a30cc207911c869705b40bf8c33047208c21a0c11f19190b86079900505c2430219ecba90a022f62195c21f054e126a194c51f1e6a4142074c5c103b61b1204cc0f91dc9000e0748003013106260c48748864703e4085831f9ea218aa18ec5ef0bf617a2065c65d0c9102467bc8091019509fe2b5871322dd09de13f8276862744740614311902e11442e586d281cb35bc0bd8cf8810b0394042414d8b760532048c09103ed0c3e15388ca845f08bc1c842cb8596051a186c21d03ed0c2e8d181e0853739e414d8294860f03dc7248f5109790c0631482e985d207d217bc3d7018507760ee866a85e3039c79d404f8a1a088c18e40038006013a074c00301d1094e001825285d7000c81d405180060142162c00305890b96001834a85bf000c8ff42c9800631220e1c00303850aee0019038852b000c14a422f800608ba15cc0030be50ac60018e828127000c04942ad80063962155c00322790a860019034853f000c7bf408980060222135c00321f9097e001900284af000c17540f9800603e211cc003206d085e00190128417000c81741f980061da20fbc0030b1907d600185ec834f265c0d388d2821b40a4764810c83d3064c66741e58006209a0f0c40b099d07760c9823e81ff03fc33541d7870241ca0eacea3086d074e7ee8f4a830f307c0bf817b17f9041e0bf810682d7101c8dd416586a625820a0c18702ea05ec6614085810a0f0c0bd8cc4820b000c12e81d681ff06040ca8165182d03c63d7815b0f8903960c083c2800b00140c68181032a300a002c0e5000a3422072c17502fe302a06ec4b30a8e0d9a056c0031f55026612f918e812f0dbc0b54029823600a2042c175069d016e25d83ea809717ec0564035859e16fa014c1790209005622d86b2800735ec00a80030f09005600a878d14a90056001820b16b6140c56c401381da0fcc28340038006004c86382b103c9004e6bd80130c8a15ec762401380b612dc00185870026039402380610822136c23a401380b6005430e8621002603c42888513096e1b4c00185eb12e200d417a80290012025c0e59093042e42544d540298a22144c02d84b70da616042c382c90d52116402380e70282016c1f98369039600a201ac5110a26016c25b86d30b02161c0f082c90d521164023814106cd005600980f10006160432a82c900b612dc2c38015000e039427184e7008e104440640158b02195416485110a26016c25b86d307e6161c2f586a908b2011c1eb80e702820d9c005862705ea) (q (ReplayFast.packedGroup 6 0x37a468f81bf1e6626c2065c43b093e37c421e84431bee038461e405f994235a42808df900be30f40cb82ec811301846fb8441187a065c0a3405f8876110c1dd8df0805b0124044802d00be09cc6f080cb02120e2c14f831b054a07f2084c0cb009202240168de100be09cc1c5829f06660c6c152801081970124044802d1bc2017c139838b01960124044802d1bc20ccc334921081970124044808b1fb201c479a911d10d6032c14f807d054a39245fb40cb809202240168de10e7a017a044c0891d92017c1398049071641940fa40898092019202fc9ab00be235c755895a80bf017c2c988d7009221ac754836f06a60c948d981f509a20b1c31e8ec31f15017e46b8049135e042479940499356433c46b802700920a7c4ad4049822601241a382e68093009c02f86ed03ea1b1c867893306e2012432e80cb1eda0674454404992660dc416882d3135a38fc4d485c9009215dc454822b0b5a0d8c24c808904dd044e4d78223004e0d4c28481f5014e04c416384c7065a134414040359d4a00d207ec0fd00550066089801912c5044e867810082131974016401980322564084816d0c6a3ccc33480650c6a3ccc3348961021205b42e8873900523b2c12f830b063e0b2419490f28213433c42f40198c6a256c27089570032139442f410189ba006a07ac4eb126503ce0b4813881d3097c30840bb8ba602ea071cf771bc503762c2857f01ce07e202cc4b71f21006e8b584c9098e07d404a801b00b1010600d804081b3006c06e40138036004a06ac01b038d034e00d81348183006c0f140a180360282005c01b001502e600d82508163006c20440af8036181a055c01b088900d600d8034814f006c344409f8036165203fc01b0b1d01f600d857480ef006c2b140678036154a031c01b0a2d00ae00d802a809f006c03e404d8a06372a023d0cf082a011c00c899912ae234c497859300ba2642023c04720520dbc1c3838900a21724013895711a624bc166822321ea0cbc37680490ade229a024c597065501160228d46808f1054023805112ad011e0238051125d011e00d80470cba009c867804906c6018c026804f0a8615740e991fb1e7e04c42a3404f8cba18cc2da8fa1136e202c2c8804f07f2387a031c363015e3e840e781d305f101362a482cd0b6a088c0ed837123e247f42f1872f0262040433882850156067a024c051034e229a023c0511325006e2de801b00f616f43f08047009a012422884e10fb9018616581628037006c05880499e6a093a00dc04d0092006c252806100c601dc40e406389de1394408401b9e6a006a030c16d014d006e00d806300ce16f4261401b8036093c058401b8b7a006c014882109de205200dc06700c211dc02480470036029403f809f0ce5029e07a881909de208a04fc4eb09e6204204dc17b183101ee003886a80ef05b4026804713fe01dc272880c80ef13a42de84e10ef9019679a84b706463b2a02cc0fb0756050a028c57300310116281828c808711fc2514019804a010c4b08937138e0b3402288db06e201444da85f50b32059400c405180a23db4012804511b6271c49b804312c2173c02c85ef138a23bc7b889ab1166017202cc961126e236c1b882cd138e19a44778f7100b101460288e3280b322cc4568351003101460128937137a182402280c10086258446d837104460b344e3866900a2267c02c8165227d016621d8937093a18242e0837104460b3403285350e521cbc374866f0ce21b743a28327050a39ec18180d304060ad4345910480a317041198ef902020ebc0324045a02e0e243e540418a2e07d2012ce330296011401380511372009402c90cf11be24e42e780090082262c0f588af11de3e8439c89c10a8604c48fd40419272268c3058027219e237c11187f50b9e196c1b783fd017206cc005904f0c5627042a191fb01d204c479584cb00823e1a028c045004e433c46f89390fea173c012873903ea04c409d82d10a2e1d1471786ed089e2702022c5cf0cb60dbc86780250b26014402285f500ee231c26b86151dc501de2fa8593219e010c1668151050618547b240519c66052c00340458b26173c32d836f219e0094021804507fa0144166815111b201dc2d3830c80a3173c2c9865b06de433c463893506a623043ad8e3b0ad20b1c461404580a2231c2dd804480a3164c16680510ae216ec03b4051859a164c0a888d911a201dc01388c108ca08843b18051112901de14191f7118101761a988ed118101162c988c7126a213c01384d7118201143b1889f00a31c748308fa0804b016402e811307120dbc02189631252232c01288a100a2257403b807b12aa1194022407b9dce3dc42a186c112bd01de02184d712c50146153821f008624a44b185cf0bea0fec4af84d70e8d00960218113071200944aa85af00a20ff402188cb0b76258c2c9892912be01dc4ae81210bea4594394872b0e4219bc3a188cd241617641ce84d108b610ba03bc5cf0b5e0ff40fb822b0172010c3e4802703663e1c00581cf074a145c17a4025808601740898389119616ec4b185931252134c232807712be00942ec854302423e8401340258e861d04395866f22ca1b9c234895d0a86009203bc46509a6232c2dd85930b9e23bc4ae8f7b0ec61c742ec85430a761ce409d8137086a07d2032c60903b640fa02ec04312b5) (ReplayFast.packedGroup 6 0x13944d540518216010c003805112c205ec26b8937019e2722028c043000e01440ae410b82ca05ea021c043126d015679a810b00a5010e09f816902f6053c4e281c90bfe476c8f08f6d030e134401380970946010c0b284a91f0e0eb402a414f82d226ac4b0819100cb3b2c0c384b71e6a0ae40a780650a6e174420386a30e3206fa0c8c17b02d23cd44c3859f1356433c02e88da830f195c8ed8199242105a60bd8111139204fc4b081b5069a271448a802f02ca003a09fc325027d053e0e4838b1d9201920a2c02d048612dc0e84135826a35740ca8c16820340a47648657046e0402070c0e1195e14046384135830230e2090cce104fa2fea035c42700d503961da80dc81b705a419e404b82aa17bc4af804b142a1afc82140d59c92403c29b8354817b25541a980bc818b188c06d40a3826a039204dc2f7006d00e60ea8038810705bc0fb800e80a718ac00b8624806b064404d403181aa408c3144017818a18840188111014e0c5410f8257099e00d425180530cb63aa400b8e75228900d606280310222187c3108483014e051410f8257006a3e8479a84850442053c31080c50222187c01880a7028a087c01a82eb1e6a3e8424280a304ae133c0b581210c22020c024412182d6005c133865b076a020c03d818701ae056c1e2408389ca1384090808284431e3400b82ae82430144090421f85d2031201ac2cf006900c60888621018a120c26d80a7099e0a7c0b882e9062e053c2398051057200c400d421b851e0902033c067000d06fe0e08171048506b683a835d05f603720a8c19d037606fc0d6818a820304040a840d182020342109c1010521009608080248417040477b40d98202036205ec101017907fe08081fe838b04040e2415582020552101c101049907e6080834283ef040414541f3820214ba0f5c1011081020e080808283cf040439841e382020cfa0efc10115fd076e080922483a7040442241d1820237820e6c1011d7d07260808668838f040432f41c182020da20dfc101127106ee08088de836704044a641ab820227020d3c10112f106860808a02833b04044cc418b8202268a0c4c101139905ee08089c6818b05ec0628189066207d20c4c17b018a02b404f417b82020d9c062415f82020d9a074c01d01d21ea2062c101022203140ff86210906136c1c2814f8c42090c016804905ca01ec0a0803184be00c40a1411182021992062c07d020230dc3328111018a084c30f81f51d5606c47b5825503a219f40a740c580fa04040888665082a2ccc753862103ca07d4764865b1d560cec23d80c50af20954134875901fe057c4354005800a05b40bac23900ad05c60808286816345ac05883b903921dfa0b7c10106d9025e080809682d704044ac83531345057e0af804482d31404159404d861e2282022c0450a020132035c06b053504960d081248007000c02b41619c9615840e591448203040401380a71c3d05764ca84e1133d0566117838e82a33784331414d86ca08b4007414b804e006a0a2c25f099d025e1438096826b064c0c08cde825b33b40bd8d528257056c007412989420ef439c81278276010200cc01911950496042801a8243011c4ca411f869206540c08c12823b05fc682411b831605d460a41138b0a15e4131826c8213079c01540338ba600ca070c50309fe31ca06fc08d0376129204bc369001d00e604b80388037006c43784db10ca21ac26e84d101be042443384e101c20194434410989ba21cc26d88650b3e21ac06f85cf0e7204c432d81f506de0ce4163885f01060922070c86b08ca21cc4388669092e038206fc0df068a21aa06fc407098e037c435887509ba199408484e310d1042625b8739060e128a06fc86f10d621d4438857310e638c426884db01be21944348465092e08ec43640f7853e0c2c02040e19eda21b206fc4e310d50376069816f0cca0b0206bd19b02fe05ec5f040d38f72196c0fa833900ad034632f800e819f0dd4166860504fd031e00380c680b7016c0054093823a0b82019c0930065012602480068197065c39140b584a60a8a044c12b057101ae226829501ba09aa02fc16d004e0b6c24a8188801f01846fb8ca1001e33cc02f8d6902da140c07b807a80bf01846fb800f19e635a40bd871a801f017c00781470196476403d405f9ad214046fc800f19422124176400f801e37e46b481270916140405a8ded07b612b438886a500be01ac0448df701be22ec207911d23b206aa044c06b011237c41f3870700d6003c05a8429091101ae6b4800f1bf21404093848b016a37b41ed84ad0e1a1a0c0448df100be2f2c06b82891bee033c22580e722aa01aa067c05f187a476489240b59ad2003c6fc85010916017c05a840f01a2033c6fb40d1824e037c45d40b5811237c41cb8d69001e37e40938501091601846fb83df095a1c3405a911d058102d66b4800f1bf214048ec886b187a0344245805f0d061ac47f080b509ee347c139864f0332034c1f440cf884a108c0674089801e0ebc250400f9ad2003c08f8ca0801f35a40308df70a06037c044849f1be2122c02f8461019630f48ec800f04c9032e0cb82390581022624f8df107a6038202fc0890196001c02f80cb811235a4065850301c301846fb40cb9ad221ac0ba8ea31a3d022621d8d690112032c6fc850110d647640c0817509e6))) (q (q (ReplayFast.packedGroup 6 0x5c32b819900260afa010c08500060144074807f004202c2022c069010a000c0288067002e0be417981b1008901a6042800300a2136c0148053090a085417c801700cf000c8ed80670cad016e05580d6803f007c0ad823c80970844016804900f600ac02d8049005600b475181c9018500de031816d0096136c030845b038e01dc036813d006e11fc047850305b631e45d4841312aa2624299822719be065c0fd806908a20982036c07700c2071c025845b00da1bea03bc06100ee0184031804b09b604f47fa901f0086119400080bd01a101de0e384cf014e00da034c49f2222049a031c06300c200ac00d81c701323e04051406380c2006c26d81c705820264189404b80c201a40258051002207e4068404b809600ac04c8062809711fc4d684a909a2009c00380c102aa01dc267813b0142020c0aa8fe5009501de053802680d301a40158079000d01a61a38061098a01dc05684c50262116c03084db0952134400d89ad00d204cc0aa859f0bde18fc3ad8e3b0112012c03e8f9300860c744a7407d92f601f47b984f112e502264d681550107281c021407d92f613cc4b7404b80962524166895e80f300040214077935a3a84104406782da0032031c01b01ee021c04681b880c33cd422d82790b9e205c021802500061ce402dc25f0d7901567518fc6808b0b4c03b403f81ee014201bc0510022020a015c4cf005600dc20385830afa078400d8125007e08e413a8091052e011406c80551f7e044202ac40d00a207048b480fc808b050403e8fb102e100de00d8037005703e40f0840d0056101c7a88117021e3b9403c8055008a014403e801102dd0116206806305ea184c242403580ce00d45fd817f19a5004603080270022018418d804500360224030804506360044065801b00b606340c08d05048a3aac0e38d5a80b70184008805a8197006c06585a31869032e0ca818118290226096818103d10046030831b008a009c00d801103be02240fe80b917ed004600d80110472046c08e8c06818f24cc1be838111ae3aac12340b982323922055c0f3031d0226199823901c901860e4835d015608a46bc907500c20e0c06e8239011102ae1ae82291af241d41da80890706453c7c440898036030c0448f8880c3000c09e839080b7072402280e2806300a40e44013802640441cd8319006200340b680c305e200da018c0130736404418c80310caa3ccc811900b203a044a018c0130736404418c832108e6016c03080ab01da00c202dc0d300260e6c8088319064203ac8c5805b0172092c1ae80c680c316bc03080cb05de1ada069c0130736404418c84730866106c2139023041a013c07380c3001a044c32a80cb80c2044c1ae82170719018606e8fb10719004e00980cb00c2006c061844b089a111c811903c80c3004c07f816d019638cc0218385001a01841f38d3301770e3417e8e0480c3010c0b68385001a0c540658e33204211f4383811301ce067c76582fd035a04dc09d903d071a027c05d40138026032c07f8e3307fa11c4237800b020238cc013801b018600dc06f8f810171004e06580ff1c6604bc00983f300c211c4236800b0212041c1c680d30299041e06580ff1c6601841f984710016041c084812f0c1e11b40db807e82130e441508082820f03fc1f9806108e2002c1fe80cb1c660406213802702b1018606590fb00c2444c0fa40ff9e6a3f747ec847c81a708943a540cf99be140467f40cb802e072204fc09f1cad03260018110813f0efc0844097803604d4065823903b9014602881f4810b04440074051804e3d1c028406b87ea039c035847c80cf00d40c0819517e101460af8027003607fc03380510472041a033c15f00ad016629b82b880a3009c00d8175078101361b98932801b0144033805902220a7c15e804d0019016600d838300a20162033c051064a0166088809680a3006c0288003004a3cd40148473037e019a028c0030392025a022c045054a072402884e91c66060a028c247004e052427582a4808b009c0a44003800601f4002c0d903e9000e0f280ad1d56000c002865b11ae173c27488d2800b052c8cb8d788007001413990091f820af402881c90086011483a808504aa000c435802d013e084c08a8653007e050412e82aa800709cc00282bd008a41d412a808500a240247e081c90086000c04f801a800700141398051057a0114021865300b20324001801c8193020412d821a813f41d47e7809f010220d4315409f83c6061416b810e810b09cc00282bd008a41d402890091f82072402183871f9e0954040862b106a068a022c00504e6011483783871f823a6c08082ba808b07940224059a0120af480582b120410116056800504e601440e482bd1eee452412a8043020200243158219003639d407f4005800a07d419c833100f900160228157013e006c056800502023a8a022c0cf04e6011402c902903e1016616a81f4808b01640228085006a0482042c27702f205f413d8bf280b309cc0b680851d923d0a022c059019e05b4028827304021f8c86b8f4307ae3b24199833903920b7406981f7040643b40224059819e05b402882730192072402c811f005a042c022411f82da0b7a085c2fd03ca133a064c16d023e3b2406480710571033e20a801a80a348440f28656806b064c01a4043827e010c4cf80510036) (ReplayFast.packedGroup 5 0x72c1ec8467002a31e40498d34804304f40e084c5026e04ec4248007004e008419a819b020a3abc07782530b9a0a6420f9169015d008605481a5016e00f200fc0190c9e044401383010025007601380190c9e044401780128033006400e801f0026000476581990219007e00e800300320194016401d8026007400f80ad1de9007e00980190222007a00ec0130032044400e801f805e009a00ec01b1f022a7c6b740198032062400c813100260d1c00181c104be007c00d8ea30d7a050c0e68095004206840d981a7003a182c08181bd19a607641c58e5b020a0962010c01f003613940c5401f8006004c0408131004a0124867819d0376079c376872d0e3a054402981ab0a8615540f9876c8033007c0108013000602042c9834711d21d6c71d87630e3a04c4011836f0052006c1c58273003213947c989308053000c2c9834711d21d6c71d87630e3a04c40128029125e3e4c4ab40298b2600a2011c00304be004c04080230cae011c014c76d0a86014a011c01b1d461af401a4021803e164c009834711d21d6c71d8131022224ec4d2802100460cdc09e80550036487c7f340238b260d1c474875b127638ec0e0896500ba3e4c39988e11dea087413084070ba6070c346402182620d1c1b783331f26259200fc07b003a26c4098801300060204499834712b63e4c377876505c6120a00ec9b1000605cc0268018802f006c10581d280273cd400e8013003e005c01d8ff522ee447403880cd004212140118137013a3be488f800701c2056c60e8cd71aee0f541d940238076006c05c80f080430074009801f002e00ec88e84b7109200a4010813d003603240614021803a004c01d8087007e001c0ed84e302d5005e009801d0042451c0118029002d008e00e8021228e004c00f8023098a12140208045000605c2022c0170025010606e82670f7201440e782ae804738e401d8705017e1212010c4830052008200fc061003e00860888162803f0074030845b0026044400b8e390042007c7fa807300e20c648bb8087018a07d4242835501f603dc04e84a1000d00860308111003a004c00b8ff500ea44748bb84c508b63c6c0b381eb08a211542e583591c4a1fdc7c381610c4d0076009801d00ae1e3410280610222051a00bc11102ed004e02280850006014405380610026008c267808d024e021c00d809707160b0c09c82ad00b1004e042800300a2011405384cf0082468c024801300c2005c12182c3057e002405a86530289005e042800300a2011401080a7099e01048d190cf0092004c17c81af004a05b43068271058a1ee40a981fd0caa196c023819909c201bc11f4013810a)) (q (ReplayFast.packedGroup 4 0x2400d81a909ca00548a380010016030c05180df00d603fc7a089a0801700140098009000e012c00d81a9002a002c72480d51e6e0e6c2138032802b0d540318d808017006c1eb809b06ae39241c98e3307350026028801300120014003804b06aa002c26d812908e5002e00280130012012c0038355228e036c6c18c7900be033c88f8f350a6d00260038005006e00048a380091b0232d4040812a80030014003803705820dec0008f3508a500260038005006e04ec8a384db1b0232d4052815b203e000406840078016001424180090096001c02480110002080c0684009800a005c00a80090002058a00bc0310ccd0026004866708ae07ba005c00b002b0fbc009c0050391002e005801b000a08e400981c906ae048c061401382c6002c11c801b000a199c001820700b5002e00281c906090016009800500260d1c00c864f0222002c00d8f81002e005426883950eb638840eb80f4802b006c1f78239055200e2005c0190c9e04440098027003a001c00a801f07de07bc1f9873f01d60d7400581c500fd005600e80190c9e004c00f84bf002a212409d813d026e136c0e080bf016611cc87d81a500e60cd405d8225013e1d2a00ac01f097e11fc260801d1092001c01380190c9e0444009813d03820084045800b009e023c1bd820f1ab6) (ReplayFast.packedGroup 2 0x86001400080110006199c00480070056002c1998203001d002e003801b0012001400080030cce0d5c11c80c71799002600380050002000c00d84eb048d001e0008027000a00440b6800d02ad000600281c900020014025800700120d5401b81ec8013000417e84ce8003001402580070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23417 : (runProg 6 (evenMask 217) (s23417,get4 s23417 0) p23417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h80 h91 h96 h106 h109 h111 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s23417 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4490,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R Z5798 u112 112) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6916 u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u57 Z3010 57),(R Z7786 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z5036 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R Z6122 u74 74),Z1146,Z1146⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z7101 u74 74),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,Z3373⟩,⟨⟨Z493,(R Z5313 u91 91),Z493,Z493⟩,⟨Z1358,Z6434,Z1358,Z1358⟩,⟨(R u47 Z2461 47),(R Z7292 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3675⟩,⟨⟨(R u47 Z715 47),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1572,(R Z6746 u74 74),Z1572,Z1572⟩,⟨(R u117 Z2742 117),(R (R Z7478 u64 64) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4608 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5856,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,(R Z6942 u80 80),Z1959,Z1959⟩,Z3097⟩,⟨⟨Z270,(R (R Z5102 u32 32) u96 96),Z270,Z270⟩,⟨Z1179,Z6202,Z1179,Z1179⟩,⟨(R (R (R Z2236 u105 105) u111 111) u123 123),(R (R Z7136 u64 64) u74 74),(R (R (R Z2236 u105 105) u111 111) u123 123),(R (R (R Z2236 u105 105) u111 111) u123 123)⟩,Z3430⟩,⟨⟨(R u4 Z560 4),(R Z5366 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6518,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2602,(R Z7369 u64 64),Z2602,Z2602⟩,Z3776⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5622 u32 32) u96 96),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1735,(R Z6787 u80 80),Z1735,Z1735⟩,⟨(R u53 Z2762 53),(R Z7556 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4694 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z5978,Z1093,Z1093⟩,⟨(R u47 Z1986 47),(R Z7015 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z3198⟩,⟨⟨Z327,Z5196,Z327,Z327⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6294 u80 80),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2284 106),Z7176,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3536⟩,⟨⟨(R u109 Z645 109),(R (R Z5457 u91 91) u112 112),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1497 u125 125),Z6610,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2665 u123 123),(R Z7423 u80 80),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3827⟩,⟨⟨Z888,(R (R Z5645 u32 32) u96 96),Z888,Z888⟩,⟨Z1805,Z6835,Z1805,Z1805⟩,⟨(R u53 Z2819 53),Z7661,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4972 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1119,Z6050,Z1119,Z1119⟩,⟨Z2038,(R Z7066 u74 74),Z2038,Z2038⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u4 Z353 4),(R (R Z5246 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,Z6362,Z1302,Z1302⟩,⟨(R u47 Z2406 47),Z7218,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3583⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1535,Z6694,Z1535,Z1535⟩,⟨(R Z2715 u120 120),(R Z7447 u80 80),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3876⟩,⟨⟨Z941,Z5693,Z941,Z941⟩,⟨(R u4 Z1837 4),(R Z6884 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2918 57),Z7701,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4436 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4512,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z999 68),(R Z5838 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z6922,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z3014 57),(R Z7807 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z5041 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,(R Z6138 u74 74),Z1158,Z1158⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7112 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,Z3386⟩,⟨⟨Z518,(R (R Z5340 u32 32) u96 96),Z518,Z518⟩,⟨Z1394,Z6454,Z1394,Z1394⟩,⟨(R Z2480 u64 64),(R Z7298 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3694⟩,⟨⟨Z719,(R (R Z5595 u32 32) u96 96),Z719,Z719⟩,⟨Z1599,Z6758,Z1599,Z1599⟩,⟨(R u117 Z2748 117),(R (R Z7488 u64 64) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4652 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z5861,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z6964,Z1965,Z1965⟩,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1195,Z6226,Z1195,Z1195⟩,⟨Z2242,(R Z7146 u74 74),Z2242,Z2242⟩,Z3475⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,Z6542,Z1470,Z1470⟩,⟨(R Z2610 u122 122),(R Z7397 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3786⟩,⟨⟨(R u14 Z762 14),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1750,(R (R Z6792 u64 64) u80 80),Z1750,Z1750⟩,⟨(R u117 Z2786 117),Z7582,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4266⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4714 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,Z5998,Z1103,Z1103⟩,⟨Z2009,(R Z7030 u64 64),Z2009,Z2009⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z332,(R (R Z5215 u91 91) u112 112),Z332,Z332⟩,⟨(R u57 Z1239 57),(R Z6310 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R Z7187 u64 64),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,Z3543⟩,⟨⟨(R u14 Z655 14),(R (R Z5489 u91 91) u112 112),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1505,Z6630,Z1505,Z1505⟩,⟨Z2671,(R Z7429 u80 80),Z2671,Z2671⟩,Z3833⟩,⟨⟨Z899,(R (R (R Z5649 u32 32) u96 96) u120 120),Z899,Z899⟩,⟨Z1815,Z6844,Z1815,Z1815⟩,⟨(R u117 Z2843 117),(R Z7672 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4982 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,Z6074,Z1124,Z1124⟩,⟨Z2052,(R (R Z7070 u74 74) u80 80),Z2052,Z2052⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z372 68),Z5259,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,Z6386,Z1315,Z1315⟩,⟨(R u47 Z2410 47),Z7232,(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3591⟩,⟨⟨(R u14 Z671 14),(R Z5525 u112 112),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6716 u80 80),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z7452 u64 64) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3881⟩,⟨⟨(R Z964 u91 91),Z5705,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),(R Z6891 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2929 57),(R Z7740 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4446 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4528 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R Z5843 u112 112) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R Z6933 u80 80),Z1931,Z1931⟩,⟨Z3072,Z7833,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z214 65),Z5050,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,(R Z6154 u74 74),Z1164,Z1164⟩,⟨(R u47 Z2194 47),(R Z7122 u74 74),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3417⟩,⟨⟨Z541,(R (R Z5346 u32 32) u96 96),Z541,Z541⟩,⟨(R Z1419 u32 32),Z6486,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7305 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3727⟩,⟨⟨(R u47 Z723 47),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6773,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2754 53),Z7504,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4672 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z5867,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z6976,Z1972,Z1972⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z303,(R (R Z5126 u32 32) u96 96),Z303,Z303⟩,⟨(R Z1206 u32 32),Z6250,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2267,(R Z7159 u74 74),Z2267,Z2267⟩,Z3498⟩,⟨⟨Z599,(R (R (R Z5434 u32 32) u91 91) u96 96),Z599,Z599⟩,⟨Z1474,Z6562,Z1474,Z1474⟩,⟨Z2634,(R Z7405 u80 80),Z2634,Z2634⟩,Z3794⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6808,Z1782,Z1782⟩,⟨(R Z2805 u120 120),Z7599,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z4303⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4924 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1108,Z6014,Z1108,Z1108⟩,⟨(R Z2025 u111 111),(R Z7042 u74 74),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R Z5235 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R Z6326 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2348,(R Z7192 u80 80),Z2348,Z2348⟩,Z3550⟩,⟨⟨(R u14 Z659 14),(R Z5494 u91 91),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1509,(R Z6650 u64 64),Z1509,Z1509⟩,⟨Z2681,(R Z7434 u80 80),Z2681,Z2681⟩,Z3859⟩,⟨⟨Z911,Z5657,Z911,Z911⟩,⟨(R u4 Z1822 4),(R Z6868 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2847 117),(R Z7677 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4988 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,Z6086,Z1128,Z1128⟩,⟨Z2060,(R (R Z7076 u74 74) u80 80),Z2060,Z2060⟩,Z3339⟩,⟨⟨Z387,(R Z5292 u112 112),Z387,Z387⟩,⟨(R Z1336 u122 122),Z6406,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u47 Z2420 47),Z7251,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3613⟩,⟨⟨Z707,(R Z5538 u120 120),Z707,Z707⟩,⟨Z1564,(R Z6735 u74 74),Z1564,Z1564⟩,⟨(R u53 Z2729 53),(R Z7462 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3886⟩,⟨⟨(R Z969 u91 91),(R Z5732 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),(R Z6902 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2948 57),(R Z7753 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4459 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4552,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z5849 u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1950,(R Z6937 u80 80),Z1950,Z1950⟩,⟨(R Z3077 u64 64),(R Z7842 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u14 Z248 14),Z5064,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1173,(R Z6174 u80 80),Z1173,Z1173⟩,⟨Z2198,(R Z7128 u74 74),Z2198,Z2198⟩,Z3424⟩,⟨⟨(R u4 Z548 4),(R (R Z5350 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6502,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2576,Z7349,Z2576,Z2576⟩,Z3750⟩,⟨⟨Z743,(R (R Z5606 u32 32) u96 96),Z743,Z743⟩,⟨(R u65 Z1698 65),(R Z6781 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2758 53),Z7520,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4682,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z5962,Z1076,Z1076⟩,⟨Z1976,Z6992,Z1976,Z1976⟩,(R Z3180 u64 64)⟩,⟨⟨Z316,(R Z5176 u112 112),Z316,Z316⟩,⟨Z1211,Z6270,Z1211,Z1211⟩,⟨(R u106 Z2272 106),(R Z7168 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3505⟩,⟨⟨Z639,(R (R (R Z5441 u32 32) u91 91) u96 96),Z639,Z639⟩,⟨Z1485,Z6594,Z1485,Z1485⟩,⟨Z2658,(R Z7412 u80 80),Z2658,Z2658⟩,Z3803⟩,⟨⟨Z864,(R (R Z5641 u32 32) u96 96),Z864,Z864⟩,⟨Z1790,Z6825,Z1790,Z1790⟩,⟨(R u53 Z2809 53),(R Z7642 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4959 u91 91) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,Z6034,Z1115,Z1115⟩,⟨(R Z2029 u111 111),(R Z7057 u74 74),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u4 Z346 4),(R (R Z5241 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R (R Z6346 u64 64) u80 80),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u14 Z2368 14),(R Z7197 u80 80),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3575⟩,⟨⟨(R u14 Z663 14),(R (R Z5512 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u14 Z1519 14),(R Z6669 u64 64),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2706,(R Z7442 u80 80),Z2706,Z2706⟩,Z3868⟩,⟨⟨Z917,(R Z5687 u112 112),Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z6877 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2880 u64 64),Z7691,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5003,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,(R Z6106 u74 74),Z1132,Z1132⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z7081 u64 64) u74 74) u80 80),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),Z5298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6422,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u47 Z2455 47),(R Z7264 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3642⟩,⟨⟨Z711,(R Z5570 u112 112),Z711,Z711⟩,⟨Z1568,(R Z6739 u74 74),Z1568,Z1568⟩,⟨(R u117 Z2737 117),(R Z7469 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),(R Z5737 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z6907,Z1871,Z1871⟩,⟨(R u57 Z2955 57),(R Z7762 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4468 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4498 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R Z5800 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z6917 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z3011 57),Z7792,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z5037 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z6126 u74 74),Z1151,Z1151⟩,⟨(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u122 122),(R Z7107 u74 74),(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u122 122),(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u122 122)⟩,Z3382⟩,⟨⟨Z512,(R (R (R Z5314 u32 32) u91 91) u96 96),Z512,Z512⟩,⟨Z1363,Z6442,Z1363,Z1363⟩,⟨(R u47 Z2463 47),(R Z7295 u80 80),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3684⟩,⟨⟨Z716,(R (R Z5592 u32 32) u96 96),Z716,Z716⟩,⟨Z1593,(R (R Z6747 u64 64) u74 74),Z1593,Z1593⟩,⟨(R u117 Z2744 117),(R (R Z7482 u64 64) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z5858 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R Z6944 u80 80),Z1961,Z1961⟩,Z3098⟩,⟨⟨(R Z275 u78 78),(R Z5108 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,Z6206,Z1181,Z1181⟩,⟨(R (R (R Z2238 u105 105) u111 111) u123 123),(R Z7139 u74 74),(R (R (R Z2238 u105 105) u111 111) u123 123),(R (R (R Z2238 u105 105) u111 111) u123 123)⟩,Z3469⟩,⟨⟨(R u4 Z561 4),(R (R Z5399 u112 112) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1446 u96 96),Z6526,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2607 u122 122),(R Z7387 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3778⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z5623 u32 32) u96 96),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u106 Z1743 106),(R Z6788 u80 80),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2763 53),Z7567,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4697,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z5982,Z1098,Z1098⟩,⟨(R u47 Z1995 47),(R Z7021 u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3199⟩,⟨⟨Z328,Z5199,Z328,Z328⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6298 u80 80),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2293 u112 112),Z7178,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3538⟩,⟨⟨(R Z646 u78 78),(R (R Z5474 u91 91) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1498 u125 125),Z6614,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2666,(R Z7424 u80 80),Z2666,Z2666⟩,Z3828⟩,⟨⟨Z890,(R (R Z5646 u32 32) u96 96),Z890,Z890⟩,⟨Z1808,(R Z6838 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2820 53),Z7665,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4977,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,Z6054,Z1121,Z1121⟩,⟨Z2042,(R (R Z7067 u64 64) u74 74),Z2042,Z2042⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u68 Z361 68),Z5247,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,Z6366,Z1305,Z1305⟩,⟨(R u47 Z2407 47),Z7220,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3585⟩,⟨⟨(R u14 Z668 14),(R (R Z5519 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1544,(R Z6698 u64 64),Z1544,Z1544⟩,⟨Z2716,(R Z7448 u80 80),Z2716,Z2716⟩,Z3877⟩,⟨⟨Z942,Z5696,Z942,Z942⟩,⟨(R u4 Z1838 4),(R Z6885 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2920 57),(R Z7704 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4518,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R (R Z5839 u112 112) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6923,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z3015 57),(R Z7817 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z208 65),Z5042,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,(R Z6142 u74 74),Z1160,Z1160⟩,⟨Z2189,(R Z7114 u74 74),Z2189,Z2189⟩,Z3388⟩,⟨⟨Z526,(R (R Z5341 u32 32) u96 96),Z526,Z526⟩,⟨Z1398,Z6462,Z1398,Z1398⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7301 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3696⟩,⟨⟨(R u47 Z720 47),(R (R Z5596 u32 32) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6764 u80 80),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2751 117),Z7501,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4658 u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R Z5864 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z6965,Z1968,Z1968⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z281,(R (R Z5121 u32 32) u96 96),Z281,Z281⟩,⟨Z1198,(R Z6234 u80 80),Z1198,Z1198⟩,⟨Z2248,(R (R Z7151 u64 64) u74 74),Z2248,Z2248⟩,Z3488⟩,⟨⟨(R u68 Z580 68),(R (R Z5424 u91 91) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z6545,Z1471,Z1471⟩,⟨(R Z2611 u122 122),(R Z7398 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3787⟩,⟨⟨(R Z783 u32 32),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u106 Z1755 106),Z6794,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2787 117),Z7586,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4720 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,Z6002,Z1104,Z1104⟩,⟨Z2010,(R Z7036 u64 64),Z2010,Z2010⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z333,(R (R Z5222 u32 32) u96 96),Z333,Z333⟩,⟨(R u57 Z1242 57),(R Z6314 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7188 u80 80),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3546⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u14 Z1506 14),Z6634,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2675,(R Z7430 u80 80),Z2675,Z2675⟩,Z3837⟩,⟨⟨Z901,(R (R Z5651 u32 32) u96 96),Z901,Z901⟩,⟨Z1816,(R Z6847 u64 64),Z1816,Z1816⟩,⟨(R u117 Z2844 117),Z7673,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z6077,Z1125,Z1125⟩,⟨Z2055,(R (R Z7071 u74 74) u80 80),Z2055,Z2055⟩,Z3319⟩,⟨⟨(R u68 Z373 68),(R Z5261 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,Z6394,Z1316,Z1316⟩,⟨(R u47 Z2411 47),(R Z7237 u64 64),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3593⟩,⟨⟨(R u14 Z672 14),(R Z5528 u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1551 u78 78),Z6725,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u53 Z2725 53),(R Z7455 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3882⟩,⟨⟨Z966,Z5707,Z966,Z966⟩,⟨(R u68 Z1854 68),(R Z6895 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2943 121),Z7742,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4529,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z5845 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z6934 u80 80),Z1937,Z1937⟩,⟨(R Z3073 u64 64),(R Z7836 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z5052 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1166,(R Z6162 u74 74),Z1166,Z1166⟩,⟨(R u47 Z2195 47),(R Z7124 u74 74),(R u47 Z2195 47),(R u47 Z2195 47)⟩,Z3418⟩,⟨⟨(R Z543 u91 91),(R (R Z5347 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1420 u32 32),(R Z6490 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7306 u64 64) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3729⟩,⟨⟨(R u47 Z724 47),(R (R Z5603 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1605 u91 91),Z6775,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u53 Z2755 53),Z7510,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4178⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4674,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z5903,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z6981 u64 64),Z1973,Z1973⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z304,(R Z5134 u120 120),Z304,Z304⟩,⟨(R Z1207 u32 32),Z6254,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2268 u42 42),(R Z7161 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3500⟩,⟨⟨(R u14 Z602 14),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1476,(R Z6566 u64 64),Z1476,Z1476⟩,⟨Z2635,(R Z7409 u80 80),Z2635,Z2635⟩,Z3797⟩,⟨⟨(R u65 Z851 65),(R (R Z5638 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6819,Z1787,Z1787⟩,⟨Z2806,Z7619,Z2806,Z2806⟩,Z4310⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4930 u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1110,Z6022,Z1110,Z1110⟩,⟨Z2026,(R Z7043 u74 74),Z2026,Z2026⟩,Z3246⟩,⟨⟨(R u4 Z340 4),(R (R Z5236 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z6330 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2362,(R Z7193 u80 80),Z2362,Z2362⟩,Z3566⟩,⟨⟨(R u14 Z660 14),(R Z5502 u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1510 14),Z6654,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2690,(R Z7435 u80 80),Z2690,Z2690⟩,Z3860⟩,⟨⟨Z913,Z5660,Z913,Z913⟩,⟨(R u4 Z1825 4),Z6870,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2848 117),(R Z7681 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4989 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z6094,Z1129,Z1129⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7077 u74 74) u80 80),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R (R Z5294 u112 112) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6410,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u47 Z2421 47),(R Z7256 u64 64),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3620⟩,⟨⟨Z708,(R Z5552 u112 112),Z708,Z708⟩,⟨Z1565,(R Z6736 u74 74),Z1565,Z1565⟩,⟨(R u53 Z2732 53),(R Z7466 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z3947 u112 112)⟩,⟨⟨Z970,(R Z5733 u112 112),Z970,Z970⟩,⟨(R u68 Z1862 68),Z6904,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2950 57),Z7754,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4594 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z5852 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,(R Z6938 u80 80),Z1952,Z1952⟩,⟨(R Z3078 u64 64),(R Z7845 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z251,(R (R Z5075 u32 32) u96 96),Z251,Z251⟩,⟨Z1175,Z6186,Z1175,Z1175⟩,⟨Z2204,(R Z7131 u74 74),Z2204,Z2204⟩,Z3425⟩,⟨⟨(R u4 Z551 4),(R (R Z5351 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6506,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2581,(R Z7352 u64 64),Z2581,Z2581⟩,Z3754⟩,⟨⟨Z745,(R (R Z5607 u32 32) u96 96),Z745,Z745⟩,⟨(R Z1706 u105 105),(R Z6782 u80 80),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2759 53),Z7525,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4686,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,Z5966,Z1082,Z1082⟩,⟨Z1977,Z6995,Z1977,Z1977⟩,(R Z3181 u64 64)⟩,⟨⟨Z317,(R Z5179 u120 120),Z317,Z317⟩,⟨(R Z1229 u96 96),Z6274,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2276,(R (R Z7169 u64 64) u74 74),Z2276,Z2276⟩,Z3527⟩,⟨⟨(R u109 Z640 109),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1490,(R Z6598 u64 64),Z1490,Z1490⟩,⟨(R Z2660 u123 123),(R Z7413 u80 80),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3806⟩,⟨⟨Z882,(R (R Z5642 u32 32) u96 96),Z882,Z882⟩,⟨Z1796,(R Z6828 u64 64),Z1796,Z1796⟩,⟨(R u53 Z2810 53),(R Z7651 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4960 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,Z6038,Z1116,Z1116⟩,⟨Z2030,(R Z7058 u74 74),Z2030,Z2030⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,Z6350,Z1288,Z1288⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z7198 u80 80),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3577⟩,⟨⟨(R u14 Z664 14),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u14 Z1520 14),(R Z6670 u64 64),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2707,(R (R Z7443 u64 64) u80 80),Z2707,Z2707⟩,Z3873⟩,⟨⟨Z935,(R (R Z5689 u112 112) u120 120),Z935,Z935⟩,⟨(R u4 Z1833 4),Z6879,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2881 u64 64),Z7695,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5005 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R (R Z6110 u74 74) u80 80),Z1134,Z1134⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7089 u74 74),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3355⟩,⟨⟨(R u65 Z430 65),Z5300,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,Z6425,Z1346,Z1346⟩,⟨(R u47 Z2456 47),Z7279,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3645⟩,⟨⟨(R u47 Z712 47),(R Z5571 u112 112),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1569,(R Z6740 u74 74),Z1569,Z1569⟩,⟨(R u117 Z2738 117),(R Z7474 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4080⟩,⟨⟨(R u4 Z980 4),(R Z5739 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),Z6908,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z3000 57),Z7764,(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4502,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z5802,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z6920,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3012 57),(R Z7796 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z5038 u112 112) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R Z6130 u74 74),Z1155,Z1155⟩,⟨(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122),(R Z7108 u74 74),(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122),(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122)⟩,Z3384⟩,⟨⟨Z514,(R (R Z5327 u32 32) u96 96),Z514,Z514⟩,⟨Z1364,(R Z6446 u64 64),Z1364,Z1364⟩,⟨Z2469,(R Z7296 u80 80),Z2469,Z2469⟩,Z3691⟩,⟨⟨Z717,(R (R Z5593 u32 32) u96 96),Z717,Z717⟩,⟨Z1594,(R Z6749 u80 80),Z1594,Z1594⟩,⟨(R u117 Z2745 117),(R Z7484 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4649 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z5859 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,(R (R Z6945 u64 64) u80 80),Z1963,Z1963⟩,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z276 u78 78),(R (R Z5115 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,Z6210,Z1182,Z1182⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7143 u74 74),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3471⟩,⟨⟨(R u4 Z563 4),Z5403,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z6534,Z1447,Z1447⟩,⟨(R Z2608 u122 122),Z7393,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3780⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z5624 u32 32) u96 96),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1744,(R Z6789 u80 80),Z1744,Z1744⟩,⟨(R u117 Z2784 117),Z7576,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4230⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4699,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,Z5986,Z1100,Z1100⟩,⟨Z2000,Z7023,Z2000,Z2000⟩,Z3200⟩,⟨⟨Z329,Z5202,Z329,Z329⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6302 u80 80),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u109 Z2330 109),Z7179,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3539⟩,⟨⟨(R u14 Z653 14),(R Z5476 u91 91),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1499 u125 125),Z6622,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2667,(R Z7425 u80 80),Z2667,Z2667⟩,Z3829⟩,⟨⟨Z895,(R (R (R Z5647 u32 32) u96 96) u120 120),Z895,Z895⟩,⟨Z1813,Z6839,Z1813,Z1813⟩,⟨(R u53 Z2821 53),(R Z7666 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4979 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1122,Z6058,Z1122,Z1122⟩,⟨Z2044,(R (R Z7068 u74 74) u80 80),Z2044,Z2044⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z366 68),(R Z5251 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,Z6370,Z1310,Z1310⟩,⟨(R u47 Z2408 47),Z7221,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3586⟩,⟨⟨(R u14 Z669 14),(R (R Z5520 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6710 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2717 u120 120),(R Z7449 u80 80),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3879⟩,⟨⟨Z950,(R Z5698 u120 120),Z950,Z950⟩,⟨(R u68 Z1848 68),(R (R Z6886 u74 74) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2922 57),Z7719,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4520,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z5841 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6930,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z3052,(R Z7822 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z212 65),Z5044,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R Z6146 u74 74),Z1161,Z1161⟩,⟨(R u47 Z2190 47),(R (R Z7117 u64 64) u74 74),(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3390⟩,⟨⟨Z532,(R (R Z5343 u32 32) u96 96),Z532,Z532⟩,⟨(R Z1415 u32 32),Z6470,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7302 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3725⟩,⟨⟨(R u47 Z721 47),(R (R Z5597 u32 32) u96 96),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6768,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7502,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z4166⟩⟩,⟨⟨⟨Z35,(R (R Z4660 u112 112) u120 120),Z35,Z35⟩,⟨(R u117 Z1062 117),(R Z5865 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,(R Z6970 u64 64),Z1970,Z1970⟩,(R Z3104 u122 122)⟩,⟨⟨Z291,(R (R (R Z5123 u32 32) u96 96) u120 120),Z291,Z291⟩,⟨(R Z1203 u32 32),Z6238,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2264 u42 42),(R (R Z7157 u64 64) u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3489⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z6546,Z1472,Z1472⟩,⟨Z2613,(R Z7400 u80 80),Z2613,Z2613⟩,Z3789⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z6800,Z1761,Z1761⟩,⟨(R u117 Z2788 117),Z7591,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4727,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,Z6006,Z1105,Z1105⟩,⟨Z2013,(R Z7037 u74 74),Z2013,Z2013⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z334,Z5226,Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z6318 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7190 u80 80),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3547⟩,⟨⟨(R u14 Z657 14),(R (R Z5492 u91 91) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1507,Z6638,Z1507,Z1507⟩,⟨Z2677,(R Z7432 u80 80),Z2677,Z2677⟩,Z3841⟩,⟨⟨Z903,(R (R Z5652 u32 32) u96 96),Z903,Z903⟩,⟨Z1817,(R Z6855 u64 64),Z1817,Z1817⟩,⟨(R u117 Z2845 117),Z7674,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4986 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,Z6078,Z1126,Z1126⟩,⟨Z2056,(R (R Z7072 u74 74) u80 80),Z2056,Z2056⟩,Z3327⟩,⟨⟨(R u68 Z379 68),Z5279,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,(R Z6398 u64 64),Z1319,Z1319⟩,⟨(R u47 Z2418 47),Z7239,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3594⟩,⟨⟨Z705,Z5530,Z705,Z705⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6732 u74 74),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u53 Z2726 53),(R Z7459 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3883⟩,⟨⟨(R Z967 u91 91),(R Z5718 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z6900 u64 64) u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z7747 u64 64),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,(R (R (R Z4454 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4540 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z5846 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R Z6935 u80 80),Z1942,Z1942⟩,⟨(R Z3074 u64 64),Z7838,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z5060 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1169,(R (R Z6166 u64 64) u74 74),Z1169,Z1169⟩,⟨(R u47 Z2196 47),(R Z7126 u74 74),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3420⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1435,Z6494,Z1435,Z1435⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7333,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3730⟩,⟨⟨(R u47 Z725 47),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u1 Z1663 1),(R Z6778 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2756 53),(R Z7511 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4182⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4676,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z5954,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z6983,Z1974,Z1974⟩,Z3158⟩,⟨⟨Z306,Z5136,Z306,Z306⟩,⟨(R Z1208 u32 32),Z6262,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2270 106),(R (R Z7162 u64 64) u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3501⟩,⟨⟨Z637,(R (R (R Z5437 u32 32) u91 91) u96 96),Z637,Z637⟩,⟨Z1479,Z6570,Z1479,Z1479⟩,⟨Z2639,(R (R Z7410 u64 64) u80 80),Z2639,Z2639⟩,Z3799⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6820,Z1788,Z1788⟩,⟨(R u53 Z2807 53),Z7633,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4939 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1113,(R Z6026 u64 64),Z1113,Z1113⟩,⟨(R Z2027 u111 111),(R Z7047 u74 74),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u4 Z341 4),(R (R Z5238 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z6334 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u14 Z2363 14),(R Z7195 u80 80),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3568⟩,⟨⟨(R u14 Z661 14),(R (R Z5509 u32 32) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u14 Z1517 14),Z6658,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2694,(R Z7438 u80 80),Z2694,Z2694⟩,Z3861⟩,⟨⟨Z914,Z5662,Z914,Z914⟩,⟨(R u4 Z1827 4),Z6872,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2857 u120 120),(R Z7684 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4410⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4990 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1130,(R Z6098 u64 64),Z1130,Z1130⟩,⟨(R Z2078 u112 112),(R (R Z7078 u74 74) u80 80),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3351⟩,⟨⟨(R u1 Z398 1),(R Z5296 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6414,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u47 (R Z2425 u45 45) 47),Z7259,(R u47 (R Z2425 u45 45) 47),(R u47 (R Z2425 u45 45) 47)⟩,Z3639⟩,⟨⟨(R u47 Z709 47),(R Z5566 u112 112),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1566,(R Z6737 u74 74),Z1566,Z1566⟩,⟨(R u53 Z2735 53),(R (R Z7467 u64 64) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3950⟩,⟨⟨(R u4 Z973 4),(R (R Z5734 u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z6905,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2951 57),Z7757,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4596 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5854,Z1023,Z1023⟩,⟨Z1954,(R Z6940 u80 80),Z1954,Z1954⟩,⟨Z3095,(R Z7851 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z257,(R Z5081 u112 112),Z257,Z257⟩,⟨Z1177,Z6190,Z1177,Z1177⟩,⟨(R u47 Z2207 47),(R Z7133 u74 74),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3427⟩,⟨⟨(R u4 Z554 4),Z5352,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6510,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2582,Z7358,Z2582,Z2582⟩,Z3756⟩,⟨⟨Z748,(R (R (R Z5618 u32 32) u96 96) u112 112),Z748,Z748⟩,⟨Z1712,(R Z6783 u80 80),Z1712,Z1712⟩,⟨(R u53 Z2760 53),Z7529,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4206⟩⟩,⟨⟨⟨Z88,Z4690,Z88,Z88⟩,⟨Z1088,(R Z5970 u80 80),Z1088,Z1088⟩,⟨(R u47 Z1982 47),(R Z7000 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R Z3182 u64 64)⟩,⟨⟨Z321,(R Z5183 u120 120),Z321,Z321⟩,⟨(R (R Z1230 u96 96) u120 120),Z6278,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2278,(R (R Z7172 u64 64) u74 74),Z2278,Z2278⟩,Z3531⟩,⟨⟨(R u109 Z641 109),(R (R Z5447 u91 91) u112 112),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1495 u125 125),Z6602,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2661 u123 123),(R Z7417 u80 80),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3823⟩,⟨⟨Z885,(R (R (R Z5643 u32 32) u96 96) u120 120),Z885,Z885⟩,⟨Z1802,Z6829,Z1802,Z1802⟩,⟨(R u53 Z2817 53),Z7656,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4961 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,(R Z6042 u80 80),Z1117,Z1117⟩,⟨Z2032,(R Z7062 u74 74),Z2032,Z2032⟩,Z3291⟩,⟨⟨(R u4 Z351 4),(R (R Z5244 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,Z6354,Z1299,Z1299⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7200 u80 80),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3579⟩,⟨⟨(R u14 Z665 14),(R (R Z5515 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1531,Z6682,Z1531,Z1531⟩,⟨(R Z2713 u120 120),(R Z7444 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3874⟩,⟨⟨Z938,(R Z5691 u112 112),Z938,Z938⟩,⟨(R u4 Z1834 4),(R Z6880 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2883 u64 64),(R Z7696 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5008 u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z6114 u74 74),Z1135,Z1135⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7095 u74 74),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3357⟩,⟨⟨(R (R Z436 u74 74) u105 105),Z5304,(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨Z1347,Z6426,Z1347,Z1347⟩,⟨(R u47 Z2458 47),(R Z7282 u64 64),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3647⟩,⟨⟨Z713,Z5574,Z713,Z713⟩,⟨Z1570,(R Z6742 u74 74),Z1570,Z1570⟩,⟨(R u117 Z2740 117),(R Z7475 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4088⟩,⟨⟨(R u4 Z982 4),(R Z5743 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6912,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3001 57),(R Z7765 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4486 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z5807 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6921,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u57 Z3013 57),(R Z7802 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z5040 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,(R Z6134 u74 74),Z1157,Z1157⟩,⟨(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u122 122),(R Z7109 u74 74),(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u122 122),(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u122 122)⟩,Z3385⟩,⟨⟨Z515,(R Z5333 u112 112),Z515,Z515⟩,⟨Z1367,Z6450,Z1367,Z1367⟩,⟨Z2472,(R Z7297 u80 80),Z2472,Z2472⟩,Z3692⟩,⟨⟨(R u47 Z718 47),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1595,Z6754,Z1595,Z1595⟩,⟨(R u117 Z2747 117),(R (R Z7485 u64 64) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4650 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5860,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1964,(R Z6958 u64 64),Z1964,Z1964⟩,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z279 u78 78),(R (R Z5116 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1186,Z6218,Z1186,Z1186⟩,⟨(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R Z7144 u64 64) u74 74),(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R (R Z2241 u105 105) u111 111) u123 123)⟩,Z3472⟩,⟨⟨(R u4 Z564 4),(R Z5404 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,Z6538,Z1469,Z1469⟩,⟨Z2609,(R Z7394 u64 64),Z2609,Z2609⟩,Z3784⟩,⟨⟨(R Z757 u111 111),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u106 Z1746 106),(R Z6791 u80 80),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2785 117),(R Z7577 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4702,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,Z5990,Z1101,Z1101⟩,⟨Z2007,(R Z7026 u64 64),Z2007,Z2007⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z330,(R (R (R Z5209 u32 32) u91 91) u96 96),Z330,Z330⟩,⟨Z1235,(R Z6306 u80 80),Z1235,Z1235⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z7182,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,Z3540⟩,⟨⟨(R u14 Z654 14),(R (R Z5488 u91 91) u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1500,(R Z6626 u64 64),Z1500,Z1500⟩,⟨Z2668,(R Z7428 u80 80),Z2668,Z2668⟩,Z3830⟩,⟨⟨Z897,(R (R (R Z5648 u32 32) u96 96) u120 120),Z897,Z897⟩,⟨Z1814,Z6842,Z1814,Z1814⟩,⟨(R u53 Z2822 53),Z7667,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4980 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,Z6070,Z1123,Z1123⟩,⟨Z2050,(R (R Z7069 u74 74) u80 80),Z2050,Z2050⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z367 68),Z5252,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,Z6378,Z1311,Z1311⟩,⟨(R u47 Z2409 47),Z7228,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3589⟩,⟨⟨(R u14 Z670 14),Z5521,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6713 u74 74),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2718 u120 120),(R Z7451 u80 80),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3880⟩,⟨⟨Z956,Z5699,Z956,Z956⟩,⟨(R u68 Z1851 68),(R Z6889 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2927 57),Z7735,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4526 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z5842 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z6931 u64 64),Z1924,Z1924⟩,⟨Z3066,(R Z7832 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u65 Z213 65),Z5048,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R Z6150 u74 74),Z1163,Z1163⟩,⟨Z2193,(R Z7118 u74 74),Z2193,Z2193⟩,Z3413⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1418,Z6478,Z1418,Z1418⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7303 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3726⟩,⟨⟨Z722,(R (R Z5599 u32 32) u96 96),Z722,Z722⟩,⟨(R (R Z1602 u91 91) u96 96),Z6769,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2753,Z7503,Z2753,Z2753⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4666 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z5866,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z6973,Z1971,Z1971⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z302,(R (R Z5125 u32 32) u96 96),Z302,Z302⟩,⟨Z1205,Z6242,Z1205,Z1205⟩,⟨(R Z2266 u42 42),(R Z7158 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3495⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z6554,Z1473,Z1473⟩,⟨Z2623,(R Z7401 u80 80),Z2623,Z2623⟩,Z3792⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,⟨(R u117 Z2789 117),(R Z7596 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4302⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4908 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1107,Z6010,Z1107,Z1107⟩,⟨(R Z2024 u111 111),(R (R Z7038 u74 74) u80 80),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3211⟩,⟨⟨(R u4 Z335 4),(R Z5228 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z6322 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z7191 u80 80),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,Z3548⟩,⟨⟨(R u14 Z658 14),(R (R Z5493 u91 91) u112 112),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1508 14),Z6646,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2678,(R (R Z7433 u64 64) u80 80),Z2678,Z2678⟩,Z3854⟩,⟨⟨Z908,(R Z5656 u112 112),Z908,Z908⟩,⟨Z1818,(R Z6862 u64 64),Z1818,Z1818⟩,⟨(R u117 Z2846 117),Z7676,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,Z6082,Z1127,Z1127⟩,⟨Z2057,(R (R Z7073 u74 74) u80 80),Z2057,Z2057⟩,Z3331⟩,⟨⟨(R Z384 u80 80),(R Z5281 u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1325,Z6402,Z1325,Z1325⟩,⟨(R u47 Z2419 47),Z7242,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3596⟩,⟨⟨Z706,(R Z5535 u112 112),Z706,Z706⟩,⟨Z1553,(R (R Z6733 u74 74) u80 80),Z1553,Z1553⟩,⟨(R u53 Z2728 53),(R (R Z7460 u64 64) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3884⟩,⟨⟨(R Z968 u91 91),Z5723,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),Z6901,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2947 57),Z7748,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4458 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z5848 u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1948,(R Z6936 u80 80),Z1948,Z1948⟩,⟨(R Z3075 u64 64),(R Z7839 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z225,Z5061,Z225,Z225⟩,⟨Z1172,Z6170,Z1172,Z1172⟩,⟨Z2197,(R (R Z7127 u64 64) u74 74),Z2197,Z2197⟩,Z3422⟩,⟨⟨(R Z545 u91 91),(R (R Z5349 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1436,Z6498,Z1436,Z1436⟩,⟨Z2560,(R Z7342 u64 64),Z2560,Z2560⟩,Z3732⟩,⟨⟨Z742,(R (R Z5605 u32 32) u96 96),Z742,Z742⟩,⟨(R u65 Z1689 65),(R Z6780 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2757 53),Z7516,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4681,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z5958 u74 74),Z1070,Z1070⟩,⟨Z1975,(R Z6991 u64 64),Z1975,Z1975⟩,(R Z3179 u64 64)⟩,⟨⟨Z315,(R Z5141 u112 112),Z315,Z315⟩,⟨Z1209,Z6266,Z1209,Z1209⟩,⟨(R u106 Z2271 106),(R (R Z7166 u64 64) u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3503⟩,⟨⟨(R u109 Z638 109),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1481,Z6578,Z1481,Z1481⟩,⟨Z2649,(R Z7411 u80 80),Z2649,Z2649⟩,Z3801⟩,⟨⟨Z859,(R (R Z5640 u32 32) u96 96),Z859,Z859⟩,⟨Z1789,Z6823,Z1789,Z1789⟩,⟨(R u53 Z2808 53),Z7641,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R Z6030 u74 74),Z1114,Z1114⟩,⟨(R Z2028 u111 111),(R (R Z7053 u74 74) u80 80),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z6342 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u14 Z2364 14),(R Z7196 u80 80),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3574⟩,⟨⟨(R u14 Z662 14),(R (R Z5510 u32 32) u96 96),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1518,Z6666,Z1518,Z1518⟩,⟨Z2700,(R Z7440 u80 80),Z2700,Z2700⟩,Z3866⟩,⟨⟨Z915,(R Z5673 u112 112),Z915,Z915⟩,⟨(R u4 Z1828 4),(R Z6873 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2878,(R Z7687 u64 64),Z2878,Z2878⟩,Z4411⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4991,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1131,(R Z6102 u74 74),Z1131,Z1131⟩,⟨(R Z2079 u120 120),(R (R Z7080 u74 74) u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R Z5297 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1339 u74 74) u122 122),Z6418,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u47 Z2426 47),Z7263,(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3641⟩,⟨⟨Z710,(R (R Z5568 u112 112) u120 120),Z710,Z710⟩,⟨Z1567,(R Z6738 u74 74),Z1567,Z1567⟩,⟨(R u53 Z2736 53),(R Z7468 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3954⟩,⟨⟨(R u4 Z976 4),(R Z5736 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z6906,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2953 57),(R Z7758 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4466 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4602,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z5855,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,(R Z6941 u80 80),Z1957,Z1957⟩,Z3096⟩,⟨⟨Z264,(R (R (R Z5089 u32 32) u91 91) u96 96),Z264,Z264⟩,⟨Z1178,Z6194,Z1178,Z1178⟩,⟨Z2224,(R Z7135 u74 74),Z2224,Z2224⟩,Z3428⟩,⟨⟨(R u4 Z557 4),(R Z5356 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u91 91),Z6514,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2598,(R Z7361 u64 64),Z2598,Z2598⟩,Z3759⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R Z1734 u42 42),(R Z6784 u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2761 53),Z7540,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4692,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z5974,Z1090,Z1090⟩,⟨Z1984,(R Z7008 u64 64),Z1984,Z1984⟩,Z3183⟩,⟨⟨Z323,(R (R Z5195 u32 32) u96 96),Z323,Z323⟩,⟨(R Z1231 u120 120),Z6286,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2282 106),(R Z7173 u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3534⟩,⟨⟨(R u109 Z644 109),(R Z5452 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1496 u125 125),Z6606,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2663 u123 123),(R Z7421 u80 80),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3826⟩,⟨⟨Z887,(R (R Z5644 u32 32) u96 96),Z887,Z887⟩,⟨Z1803,Z6833,Z1803,Z1803⟩,⟨(R u53 Z2818 53),(R Z7659 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4966 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,Z6046,Z1118,Z1118⟩,⟨Z2033,(R Z7064 u74 74),Z2033,Z2033⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u4 Z352 4),(R (R Z5245 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,Z6358,Z1300,Z1300⟩,⟨(R u106 Z2391 106),(R (R Z7201 u64 64) u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3582⟩,⟨⟨(R u14 Z666 14),(R (R Z5516 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1533,(R Z6686 u64 64),Z1533,Z1533⟩,⟨(R Z2714 u120 120),(R Z7445 u80 80),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3875⟩,⟨⟨Z940,(R Z5692 u112 112),Z940,Z940⟩,⟨(R u4 Z1836 4),(R Z6883 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2914 57),Z7699,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z5022 u112 112),Z175,Z175⟩,⟨Z1137,(R Z6118 u74 74),Z1137,Z1137⟩,⟨(R u106 Z2173 106),(R Z7097 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3359⟩,⟨⟨(R Z464 u42 42),Z5305,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1349,Z6430,Z1349,Z1349⟩,⟨(R u47 Z2459 47),(R Z7286 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3651⟩,⟨⟨(R u47 Z714 47),(R (R Z5587 u32 32) u96 96),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1571,(R Z6744 u74 74),Z1571,Z1571⟩,⟨(R u117 Z2741 117),(R Z7477 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4094 u112 112)⟩,⟨⟨(R u4 Z984 4),(R Z5748 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z6913,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3003 57),Z7783,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4488 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23417 ok23417)
