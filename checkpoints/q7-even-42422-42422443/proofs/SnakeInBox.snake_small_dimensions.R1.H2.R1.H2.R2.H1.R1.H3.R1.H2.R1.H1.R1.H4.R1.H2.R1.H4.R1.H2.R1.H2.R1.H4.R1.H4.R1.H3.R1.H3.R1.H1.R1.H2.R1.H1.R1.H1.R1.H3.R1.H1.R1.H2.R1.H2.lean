import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s18369 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 139646903238740) (lf 548875) (lf 548875)) (node (lf 16174686353) (lf 1080981565829988436) (lf 16174686353) (lf 16174686353)) (node (lf 139653010940110) (lf 7674593222366639472676) (lf 139653010940110) (lf 139653010940110)) (lf 3162407)) (node (node (lf 13624369291) (lf 16643981364) (lf 13624369291) (lf 13624369291)) (node (lf 1026932878649892996) (lf 1022418280549646358) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136904835916005) (lf 3391851)) (node (node (lf 3825410071) (lf 139652339056726) (lf 3825410071) (lf 3825410071)) (node (lf 8707854107422429315212) (lf 1022425980218163268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523735119) (lf 15033171975)) (node (node (lf 15637749927) (lf 8322187316) (lf 15637749927) (lf 15637749927)) (node (lf 1531272257522401300) (lf 8560117990604973473806) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 17114783975) (lf 112159112134710))) (node (node (node (lf 7158066364012550996100) (lf 139646903238746) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638307680279) (lf 1117018059967332442) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709890961569) (lf 107763951239216) (lf 123709890961569) (lf 123709890961569)) (lf 3391803)) (node (node (lf 5435957263) (lf 13690830906) (lf 5435957263) (lf 5435957263)) (node (lf 5973286983) (lf 1044959918455324698) (lf 5973286983) (lf 5973286983)) (lf 9150666052578913616040) (lf 3424633)) (node (node (lf 14564139161) (lf 15301836900) (lf 14564139161) (lf 14564139161)) (node (lf 122609439662223) (lf 16846094424) (lf 122609439662223) (lf 122609439662223)) (lf 13577312605488510992464) (lf 17046741118)) (node (node (lf 1450149) (lf 123151745237046) (lf 1450149) (lf 1450149)) (node (lf 122609976533143) (lf 87970862596116) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521933496) (lf 8926167098))) (node (node (node (lf 1368199) (lf 126452763689062) (lf 1368199) (lf 1368199)) (node (lf 94905178124557991190806554) (lf 1022407284762116108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 108864805060676) (lf 57731139018789) (lf 57731139018789)) (lf 3408207)) (node (node (lf 14027202705) (lf 123158993305676) (lf 14027202705) (lf 14027202705)) (node (lf 15638077641) (lf 16845635616) (lf 15638077641) (lf 15638077641)) (lf 1941675) (lf 3506559)) (node (node (lf 15100813465) (lf 1008901980485533742) (lf 15100813465) (lf 15100813465)) (node (lf 101553901350691461164236816) (lf 990883186882166796) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 811091) (lf 1035923580733145134)) (node (node (lf 91277957943849737030778894) (lf 1117019159478976566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103972048137830297584074776) (lf 96767089967126) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902529086) (lf 1035940073407561804))) (node (node (node (lf 1384593) (lf 11677630510) (lf 1384593) (lf 1384593)) (node (lf 1450145) (lf 138003608616974) (lf 1450145) (lf 1450145)) (node (lf 128108608413863) (lf 14765719640) (lf 128108608413863) (lf 128108608413863)) (lf 3490139)) (node (node (lf 7748434236364146507923) (lf 14362001492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12249124496039062568972) (lf 1022418282294476848) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7315693645) (lf 442375)) (node (node (lf 1035920284480454790) (lf 9371972905825460846638) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8855378520966094717072) (lf 81373390077966) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9224480056518695862450) (lf 123154362794036)) (node (node (lf 62125695688721) (lf 1144037459110920250) (lf 62125695688721) (lf 62125695688721)) (node (lf 1558312547387064346) (lf 122060555894810) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3260681) (lf 113258758373454)))) (node (node (node (node (lf 1335429) (lf 1117010363385823237) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 1144039658134208596) (lf 3959873587) (lf 3959873587)) (node (lf 53332287299617) (lf 127554355527716) (lf 53332287299617) (lf 53332287299617)) (lf 3260721)) (node (node (lf 918813498284261508) (lf 13690830902) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 98531217785703672605851654) (lf 138003608682518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803301) (lf 3375473)) (node (node (lf 5972893717) (lf 16107044954) (lf 5972893717) (lf 5972893717)) (node (lf 43435743043599) (lf 1044959921408114758) (lf 43435743043599) (lf 43435743043599)) (lf 17114734831) (lf 15435874311)) (node (node (lf 15637815465) (lf 1026943867054456884) (lf 15637815465) (lf 15637815465)) (node (lf 47834326425623) (lf 104463134605326) (lf 47834326425623) (lf 47834326425623)) (lf 66528440164409) (lf 8926216246))) (node (node (node (lf 303109) (lf 123153624596485) (lf 303109) (lf 303109)) (node (lf 93696104730988573316399126) (lf 139646433460314) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8302034753247350751392) (lf 990910677089189936) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522875)) (node (node (lf 3288604689) (lf 737338) (lf 3288604689) (lf 3288604689)) (node (lf 7047028805) (lf 1022408385615937568) (lf 7047028805) (lf 7047028805)) (lf 892971) (lf 3375485)) (node (node (lf 10403070090) (lf 15436054630) (lf 10403070090) (lf 10403070090)) (node (lf 8781650092566125297806) (lf 2056412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507191877809) (lf 95666437537838)) (node (node (lf 1351821) (lf 1144027563506122806) (lf 1351821) (lf 1351821)) (node (lf 9076798002144061571222) (lf 96766955749396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1121530463204868280) (lf 125351036928005))) (node (node (node (lf 598033) (lf 1144046255204073477) (lf 598033) (lf 598033)) (node (lf 69823216705583) (lf 1022431474018287628) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134568224772871192612) (lf 14765555780) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375445)) (node (node (lf 1812127763) (lf 13691224140) (lf 1812127763) (lf 1812127763)) (node (lf 6107537483) (lf 1022425978070679588) (lf 6107537483) (lf 6107537483)) (lf 1958059) (lf 113258757996549)) (node (node (lf 11208532131) (lf 8265069182209072152622) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353743) (lf 990899679556829196) (lf 132506252353743) (lf 132506252353743)) (lf 2023669) (lf 95666572329006)) (node (node (lf 131403519221903) (lf 112158508154938) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709622509721) (lf 14765178902) (lf 123709622509721) (lf 123709622509721)) (lf 140203773386943) (lf 1144026464464650316))) (node (node (node (lf 1646761) (lf 125356003328046) (lf 1646761) (lf 1646761)) (node (lf 13356277955) (lf 1022405086275698708) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266394278) (lf 3408225)) (node (node (lf 10000416900) (lf 15435874388) (lf 10000416900) (lf 10000416900)) (node (lf 121509793849485) (lf 1022435874480783408) (lf 121509793849485) (lf 121509793849485)) (lf 1974509) (lf 13690830853)) (node (node (lf 3288670247) (lf 8321941556) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 84671925010446) (lf 1728595) (lf 1728595)) (lf 8121147495) (lf 126452763508788)) (node (node (lf 1450159) (lf 112158508220492) (lf 1450159) (lf 1450159)) (node (lf 15034196172) (lf 990882088712699936) (lf 15034196172) (lf 15034196172)) (lf 3260687) (lf 125351037140997)))) (node (node (node (node (lf 1335431) (lf 125351037190149) (lf 1335431) (lf 1335431)) (node (lf 1387139475112869908) (lf 1035945568885227606) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1585320401054597152) (lf 990896382766727206) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424565)) (node (node (lf 783705509597364358) (lf 737334) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7896134315035445444742) (lf 1022405086678351898) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835899561) (lf 3359091)) (node (node (lf 10805780631) (lf 126458870415456) (lf 10805780631) (lf 10805780631)) (node (lf 12322920480632667160590) (lf 124809469624400) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16040911055) (lf 16107044871)) (node (node (lf 3959775243) (lf 1117018059967332404) (lf 3959775243) (lf 3959775243)) (node (lf 122610110882003) (lf 118756785979406) (lf 122610110882003) (lf 122610110882003)) (lf 1693419988264353848) (lf 136348368306230))) (node (node (node (lf 1351813) (lf 1117018059967332359) (lf 1351813) (lf 1351813)) (node (lf 11511308765289750265880) (lf 9371981942711529554020) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1013430876934635680) (lf 127555160834096) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195205)) (node (node (lf 10805715087) (lf 16107044922) (lf 10805715087) (lf 10805715087)) (node (lf 13490512069) (lf 1022425977802244128) (lf 13490512069) (lf 13490512069)) (lf 811083) (lf 3473789)) (node (node (lf 10403070090) (lf 139654083887216) (lf 10403070090) (lf 10403070090)) (node (lf 53331750412365) (lf 7231790286609372577804) (lf 53331750412365) (lf 53331750412365)) (lf 1085498367919587536) (lf 927837185984806917)) (node (node (lf 26941189349415) (lf 117653784674358) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777753) (lf 108861583835156) (lf 1777753) (lf 1777753)) (lf 1007675) (lf 131950321729594))) (node (node (node (lf 1253511) (lf 1144050653720461432) (lf 1253511) (lf 1253511)) (node (lf 17047216302) (lf 15234859020) (lf 17047216302) (lf 17047216302)) (node (lf 9003074085041039229092) (lf 999917877820325958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359063)) (node (node (lf 10403094675) (lf 13825163342) (lf 10403094675) (lf 10403094675)) (node (lf 13758980291) (lf 1022418281623388198) (lf 13758980291) (lf 13758980291)) (lf 2056363) (lf 11677319173)) (node (node (lf 1026913085091496068) (lf 95665833803822) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 132505178579145) (lf 118756651761676) (lf 132505178579145) (lf 132505178579145)) (lf 2007219) (lf 3892740101)) (node (node (lf 131403384938639) (lf 6040485946) (lf 131403384938639) (lf 131403384938639)) (node (lf 136904298930329) (lf 101165404979226) (lf 136904298930329) (lf 136904298930329)) (lf 1148555359906676926) (lf 113255738097669))) (node (node (node (lf 9597722763) (lf 11677958190) (lf 9597722763) (lf 9597722763)) (node (lf 55531042054213) (lf 1022431474555158548) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243941) (lf 3424613)) (node (node (lf 118207768879251) (lf 17046683732) (lf 118207768879251) (lf 118207768879251)) (node (lf 130306155323533) (lf 15235153968) (lf 130306155323533) (lf 130306155323533)) (lf 1957999) (lf 688133)) (node (node (lf 3825541157) (lf 131948912001076) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 7305658328797149446158) (lf 14430134467) (lf 14430134467)) (lf 8523800663) (lf 8321925125)) (node (node (lf 11879702673) (lf 1008918475039309900) (lf 11879702673) (lf 11879702673)) (node (lf 15034196172) (lf 990899680899006496) (lf 15034196172) (lf 15034196172)) (lf 3293463) (lf 126452763508820)))) (node (node (node (node (lf 1597579) (lf 136348368306266) (lf 1597579) (lf 1597579)) (node (lf 31339772796951) (lf 8486529212276024311894) (lf 31339772796951) (lf 31339772796951)) (node (lf 123710025179345) (lf 101166881374256) (lf 123710025179345) (lf 123710025179345)) (lf 3473719)) (node (node (lf 1187857) (lf 16107044918) (lf 1187857) (lf 1187857)) (node (lf 8486466157489704943750) (lf 1022431474957811738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150666052579048063144) (lf 3506547)) (node (node (lf 12416393365) (lf 139653010145376) (lf 12416393365) (lf 12416393365)) (node (lf 114912858267791) (lf 124809469689944) (lf 114912858267791) (lf 114912858267791)) (lf 16040714415) (lf 1015813)) (node (node (lf 11745452195) (lf 1117019159478976564) (lf 11745452195) (lf 11745452195)) (node (lf 122610110881943) (lf 82473304375316) (lf 122610110881943) (lf 122610110881943)) (lf 136905641238713) (lf 139646903238710))) (node (node (node (lf 319495) (lf 1144039658604183652) (lf 319495) (lf 319495)) (node (lf 11585104751532957909034) (lf 1022398488668962828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892579) (lf 114361960628286) (lf 1892579) (lf 1892579)) (lf 3342663)) (node (node (lf 11879456909) (lf 113263388508236) (lf 11879456909) (lf 11879456909)) (node (lf 14027399365) (lf 124809469231136) (lf 14027399365) (lf 14027399365)) (lf 1958125) (lf 3383707)) (node (node (lf 2214764557) (lf 95663149187118) (lf 2214764557) (lf 2214764557)) (node (lf 62127843434513) (lf 84671790792716) (lf 62127843434513) (lf 62127843434513)) (lf 1085497268139327664) (lf 963865986829303854)) (node (node (lf 26941189316623) (lf 139646433181750) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287332425) (lf 14899380244) (lf 53332287332425) (lf 53332287332425)) (lf 25502392442) (lf 139646903238714))) (node (node (node (lf 1253509) (lf 11677384750) (lf 1253509) (lf 1253509)) (node (lf 12819308721) (lf 936826794463068174) (lf 12819308721) (lf 12819308721)) (node (lf 57731273252903) (lf 118761215164496) (lf 57731273252903) (lf 57731273252903)) (lf 3359067)) (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (node (lf 44535388872717) (lf 138003608813606) (lf 44535388872717) (lf 44535388872717)) (lf 7584194661) (lf 1089588)) (node (node (lf 88859811084653856798556166) (lf 1144009971320176686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353737) (lf 6124985643284297842702) (lf 132506252353737) (lf 132506252353737)) (lf 2056419) (lf 113258623778868)) (node (node (lf 8781505959783715651726) (lf 139646433132602) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1117012018962432152) (lf 990906277566218266) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3514795) (lf 1080977167783411717))) (node (node (node (lf 10403045515) (lf 14362001460) (lf 10403045515) (lf 10403045515)) (node (lf 918844288368394372) (lf 15234924564) (lf 918844288368394372) (lf 918844288368394372)) (lf 66528037642341) (lf 3408231)) (node (node (lf 117657878806662) (lf 126458199326806) (lf 117657878806662) (lf 117657878806662)) (node (lf 8707854109071898132676) (lf 138003608961080) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584210991) (lf 14362402902)) (node (node (lf 7046897705) (lf 1008918473160097844) (lf 7046897705) (lf 7046897705)) (node (lf 1531272257522516036) (lf 91268994875406) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 7986667575) (lf 139646903238708)) (node (node (lf 1450129) (lf 1144027563506171982) (lf 1450129) (lf 1450129)) (node (lf 140202699579599) (lf 122060555943968) (lf 140202699579599) (lf 140202699579599)) (lf 3522845) (lf 136347495596039))))) (node (node (node (node (node (lf 548899) (lf 139647037456468) (lf 548899) (lf 548899)) (node (lf 1466419) (lf 136347495645268) (lf 1466419) (lf 1466419)) (node (lf 1144037465621446862) (lf 96768029491236) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3408175)) (node (node (lf 5167521805) (lf 1015860) (lf 5167521805) (lf 5167521805)) (node (lf 1630279) (lf 1022425977131155478) (lf 1630279) (lf 1630279)) (lf 136905372803303) (lf 3457387)) (node (node (lf 5972893719) (lf 15033172058) (lf 5972893719) (lf 5972893719)) (node (lf 8707854109071898083468) (lf 15235317828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735087) (lf 15301640197)) (node (node (lf 12416524453) (lf 139646433132596) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 101164599672846) (lf 1761367) (lf 1761367)) (lf 17114783959) (lf 113254932594693))) (node (node (node (lf 1089541) (lf 139647037456474) (lf 1089541) (lf 1089541)) (node (lf 30239992635415) (lf 1144039658134208602) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890896033) (lf 108863462883376) (lf 123709890896033) (lf 123709890896033)) (lf 3440955)) (node (node (lf 2214731789) (lf 13825065018) (lf 2214731789) (lf 2214731789)) (node (lf 7047028807) (lf 15234973722) (lf 7047028807) (lf 7047028807)) (lf 909421) (lf 3449251)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (node (lf 8781650092566125297862) (lf 15235530972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312605488510992432) (lf 17046683655)) (node (node (lf 11879620749) (lf 8321974326) (lf 11879620749) (lf 11879620749)) (node (lf 135804653068439) (lf 7010510426915794632724) (lf 135804653068439) (lf 135804653068439)) (lf 1121531563521802424) (lf 117656670355514))) (node (node (node (lf 1630343) (lf 126452897906790) (lf 1630343) (lf 1630343)) (node (lf 1564735) (lf 1022408384273760268) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206660) (lf 990906280384790596) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3440975)) (node (node (lf 1204243) (lf 125358016593996) (lf 1204243) (lf 1204243)) (node (lf 15638143177) (lf 1022408385884373028) (lf 15638143177) (lf 15638143177)) (lf 1958115) (lf 3539327)) (node (node (lf 15100813457) (lf 8265060175009817395246) (lf 15100813457) (lf 15100813457)) (node (lf 123709085573325) (lf 990888684440387596) (lf 123709085573325) (lf 123709085573325)) (lf 811059) (lf 1080959577006932014)) (node (node (lf 97318524510351) (lf 126452159529014) (lf 97318524510351) (lf 97318524510351)) (node (lf 103972048137830297449857048) (lf 101165136543766) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1720444884832141374) (lf 112158508154885))) (node (node (node (lf 1646737) (lf 117659421818926) (lf 1646737) (lf 1646737)) (node (lf 12416589985) (lf 15234875406) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 1818844) (lf 131407143297191) (lf 131407143297191)) (lf 3539291)) (node (node (lf 5704687637) (lf 737364) (lf 5704687637) (lf 5704687637)) (node (lf 12249124497688531337228) (lf 1022424879364341808) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8389501005) (lf 1105974)) (node (node (lf 1035923583082487942) (lf 1035923580129165358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8855446076609906966672) (lf 82472901722126) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712114405) (lf 125351036878853)) (node (node (lf 1369121227842846736) (lf 125352647884858) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1558312547386998810) (lf 14765211674) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3293449) (lf 1144027564110495822)))) (node (node (node (node (lf 1597573) (lf 117656804884566) (lf 1597573) (lf 1597573)) (node (lf 12013813906) (lf 126452159529044) (lf 12013813906) (lf 12013813906)) (node (lf 193520556769360) (lf 990888686185218086) (lf 193520556769360) (lf 193520556769360)) (lf 3309873)) (node (node (lf 9961448974183116652550) (lf 13825065014) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 98531217821732469624815622) (lf 1044959918186889238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789388489) (lf 3408241)) (node (node (lf 3825475609) (lf 16643981402) (lf 3825475609) (lf 3825475609)) (node (lf 12322920481182758551622) (lf 16845946950) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16175194319) (lf 15436144742)) (node (node (lf 15637881001) (lf 123153624596532) (lf 15637881001) (lf 15637881001)) (node (lf 12618104419557713788998) (lf 107761669537806) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 66527500640313) (lf 125353251864630))) (node (node (node (lf 565253) (lf 1035953267547095140) (lf 565253) (lf 565253)) (node (lf 1515577) (lf 1026943868665102432) (lf 1515577) (lf 1515577)) (node (lf 1013431976714764448) (lf 118759067680816) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309887)) (node (node (lf 5436088337) (lf 15033172026) (lf 5436088337) (lf 5436088337)) (node (lf 5973352521) (lf 1022413883174158368) (lf 5973352521) (lf 5973352521)) (lf 909411) (lf 3391869)) (node (node (lf 1269906) (lf 139653412798566) (lf 1269906) (lf 1269906)) (node (lf 8781650092566125265038) (lf 1859806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057856721) (lf 95666571755566)) (node (node (lf 1941645) (lf 6040485942) (lf 1941645) (lf 1941645)) (node (lf 9076770979996205891734) (lf 104463537258516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024123) (lf 125353251864634))) (node (node (node (lf 79791760605869320014184452) (lf 1144046255673950320) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 69823216672815) (lf 1022435872064864268) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474179749) (lf 127556503011396) (lf 128108474179749) (lf 128108474179749)) (lf 3424597)) (node (node (lf 5570224147) (lf 139651667968076) (lf 5570224147) (lf 5570224147)) (node (lf 6107553867) (lf 1044959919126413348) (lf 6107553867) (lf 6107553867)) (lf 1859787) (lf 9060384773)) (node (node (lf 12013838499) (lf 927837189072076846) (lf 12013838499) (lf 12013838499)) (node (lf 123709085573265) (lf 990900779068473356) (lf 123709085573265) (lf 123709085573265)) (lf 2056437) (lf 1144009971790233646)) (node (node (lf 96218744414351) (lf 1144026463994478650) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043081) (lf 87971265249306) (lf 136903762043081) (lf 136903762043081)) (lf 1148555360443678942) (lf 1144026464598868044))) (node (node (node (lf 7379454317793767374980) (lf 126455514972206) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 13624713411) (lf 1022413882368851988) (lf 13624713411) (lf 13624713411)) (lf 9076843046387410583718) (lf 3490145)) (node (node (lf 10201768068) (lf 16107044948) (lf 10201768068) (lf 10201768068)) (node (lf 121510062301381) (lf 124809335144496) (lf 121510062301381) (lf 121510062301381)) (lf 15906676941) (lf 13691314252)) (node (node (lf 3825541159) (lf 139646432886836) (lf 3825541159) (lf 3825541159)) (node (lf 5839167571) (lf 87970459942926) (lf 5839167571) (lf 5839167571)) (lf 8121147479) (lf 131950321729588)) (node (node (lf 11879702673) (lf 1144026463994544204) (lf 11879702673) (lf 11879702673)) (node (lf 1835229) (lf 990888685782564896) (lf 1835229) (lf 1835229)) (lf 3162391) (lf 125353251864660)))) (node (node (node (node (lf 1597575) (lf 126452763508826) (lf 1597575) (lf 1597575)) (node (lf 11363446580124630417428) (lf 1117010363385856086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123710025212121) (lf 104464745218086) (lf 123710025212121) (lf 123710025212121)) (lf 3522869)) (node (node (lf 927820697673220230) (lf 15033172022) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8486430125394151096454) (lf 1022413882771505178) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803273) (lf 3391859)) (node (node (lf 12416393367) (lf 131956428636256) (lf 12416393367) (lf 12416393367)) (node (lf 114912858300559) (lf 1044959922079203408) (lf 114912858300559) (lf 114912858300559)) (lf 16040911023) (lf 16107233392)) (node (node (lf 1433771) (lf 125352647884852) (lf 1433771) (lf 1433771)) (node (lf 119311441748119) (lf 14765113358) (lf 119311441748119) (lf 119311441748119)) (lf 136905775456473) (lf 8926494774))) (node (node (node (lf 1613957) (lf 125352647884805) (lf 1613957) (lf 1613957)) (node (lf 16711622825) (lf 1117018060235931748) (lf 16711622825) (lf 16711622825)) (node (lf 827491) (lf 104465953177656) (lf 827491) (lf 827491)) (lf 3162439)) (node (node (lf 11879456911) (lf 16643981370) (lf 11879456911) (lf 11879456911)) (node (lf 14027399367) (lf 1022431475360464928) (lf 14027399367) (lf 14027399367)) (lf 811051) (lf 3506557)) (node (node (lf 2214813717) (lf 16644014200) (lf 2214813717) (lf 2214813717)) (node (lf 62127843434573) (lf 990873291277369356) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919587504) (lf 927837189676056622)) (node (node (lf 34637904994347) (lf 1117010363385823286) (lf 34637904994347) (lf 34637904994347)) (node (lf 53332287348821) (lf 114359142055956) (lf 53332287348821) (lf 53332287348821)) (lf 2089211) (lf 136348368306234))) (node (node (node (lf 1384583) (lf 139646903238780) (lf 1384583) (lf 1384583)) (node (lf 1564857) (lf 1022398488803180558) (lf 1564857) (lf 1564857)) (node (lf 8707908163813707907236) (lf 118760544075846) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424599)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (node (lf 13893198019) (lf 1022424878693253158) (lf 13893198019) (lf 13893198019)) (lf 1663147) (lf 11678031918)) (node (node (lf 1368103) (lf 1144009971320127534) (lf 1368103) (lf 1368103)) (node (lf 132506252353741) (lf 1044956069225103372) (lf 132506252353741) (lf 132506252353741)) (lf 2056439) (lf 8925954100)) (node (node (lf 7010555477762724118670) (lf 125351037141050) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1117015867454570696) (lf 104463939911706) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9408965512754617893054) (lf 1008919575154917454))) (node (node (node (lf 10403029131) (lf 139649654702126) (lf 10403029131) (lf 10403029131)) (node (lf 55531042086981) (lf 1022435872601735188) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 3457381)) (node (node (lf 83573018345606) (lf 14362034262) (lf 83573018345606) (lf 83573018345606)) (node (lf 121509793800333) (lf 16845766704) (lf 121509793800333) (lf 121509793800333)) (lf 7584211047) (lf 1106004)) (node (node (lf 7046766629) (lf 8321974324) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 7674593210272011567118) (lf 14430134419) (lf 14430134419)) (lf 8523800631) (lf 8926494772)) (node (node (lf 16174686383) (lf 1035940072803582028) (lf 16174686383) (lf 16174686383)) (node (lf 123710025162959) (lf 114359947362336) (lf 123710025162959) (lf 123710025162959)) (lf 3326231) (lf 126452897726548)))) (node (node (node (node (lf 1335443) (lf 8322236421) (lf 1335443) (lf 1335443)) (node (lf 34638441930791) (lf 9150666042126304673878) (lf 34638441930791) (lf 34638441930791)) (node (lf 123710025179297) (lf 990896383437815856) (lf 123710025179297) (lf 123710025179297)) (lf 3277113)) (node (node (lf 1140973581) (lf 16643981366) (lf 1140973581) (lf 1140973581)) (node (lf 1646665) (lf 1022435873004388378) (lf 1646665) (lf 1646665)) (lf 8855486620552901755048) (lf 3252619)) (node (node (lf 14563877013) (lf 126459138850916) (lf 14563877013) (lf 14563877013)) (node (lf 122609573945487) (lf 1044959922616074328) (lf 122609573945487) (lf 122609573945487)) (lf 1974385) (lf 1089660)) (node (node (lf 11745452171) (lf 126452159529012) (lf 11745452171) (lf 11745452171)) (node (lf 119311441649815) (lf 990876590349172756) (lf 119311441649815) (lf 119311441649815)) (lf 136905641107641) (lf 112155286781957))) (node (node (node (lf 581639) (lf 1144039658738401380) (lf 581639) (lf 581639)) (node (lf 11585104751532957909018) (lf 1022399588180606988) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859779) (lf 14765506622) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 14026940557) (lf 13690896460) (lf 14026940557) (lf 14026940557)) (node (lf 14564270277) (lf 1044959918857977888) (lf 14564270277) (lf 14564270277)) (lf 1941731) (lf 3408255)) (node (node (lf 156132396138508) (lf 95665833541678) (lf 156132396138508) (lf 156132396138508)) (node (lf 62128917192781) (lf 990879888347234316) (lf 62128917192781) (lf 62128917192781)) (lf 974947) (lf 95666437832750)) (node (node (lf 34637904994319) (lf 123153624596534) (lf 34637904994319) (lf 34637904994319)) (node (lf 66526963769429) (lf 127553281785876) (lf 66526963769429) (lf 66526963769429)) (lf 208915598884972) (lf 112155823800325))) (node (node (node (lf 1384581) (lf 11677417518) (lf 1384581) (lf 1384581)) (node (lf 12819243169) (lf 1022431474152505358) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563847118798918) (lf 14765654096) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 14161207443) (lf 136353267253326) (lf 14161207443) (lf 14161207443)) (node (lf 12249124497688531386436) (lf 1044959919260631078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8389533805) (lf 1105972)) (node (node (lf 127005338427555) (lf 8412724199592309817390) (lf 127005338427555) (lf 127005338427555)) (node (lf 132506252353681) (lf 7010429358823966933006) (lf 132506252353681) (lf 132506252353681)) (lf 2056403) (lf 8926167092)) (node (node (lf 8781505959783715618958) (lf 8322236474) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9150593986187843141784) (lf 114359544709146) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3383707) (lf 1080977169192976462))) (node (node (node (lf 11476787339) (lf 737332) (lf 11476787339) (lf 11476787339)) (node (lf 8412634141899923931268) (lf 16845537300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528037642313) (lf 3424615)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (node (lf 8117504253868195217548) (lf 1044959920468590648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523735143) (lf 737285)) (node (node (lf 11342766245) (lf 112158508154932) (lf 11342766245) (lf 11342766245)) (node (lf 1531272257522515988) (lf 990888684574605326) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114800375) (lf 139647037456436)) (node (node (lf 1974449) (lf 8265105228598277226574) (lf 1974449) (lf 1974449)) (node (lf 1144037465621446862) (lf 1044956070567280672) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178785) (lf 8926494804))))) (node (node (node (node (node (lf 1138821) (lf 117653784674309) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 139646433181780) (lf 3691421747) (lf 3691421747)) (node (lf 139652943757518) (lf 990899681167441956) (lf 139652943757518) (lf 139652943757518)) (lf 3457327)) (node (node (lf 13758472331) (lf 17046683700) (lf 13758472331) (lf 13758472331)) (node (lf 56630687948871) (lf 124809334931478) (lf 56630687948871) (lf 56630687948871)) (lf 136904835915977) (lf 3506539)) (node (node (lf 2214797333) (lf 15301640282) (lf 2214797333) (lf 2214797333)) (node (lf 1695823) (lf 124809335324742) (lf 1695823) (lf 1695823)) (lf 7449731119) (lf 15301927012)) (node (node (lf 15637749925) (lf 117656066375732) (lf 15637749925) (lf 15637749925)) (node (lf 48934106587207) (lf 990896381156114446) (lf 48934106587207) (lf 48934106587207)) (lf 16577781975) (lf 5637586949))) (node (node (node (lf 106501) (lf 1026943869269082208) (lf 106501) (lf 106501)) (node (lf 34638307581975) (lf 1117019159478976602) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622460577) (lf 990906279042613296) (lf 123709622460577) (lf 123709622460577)) (lf 3473723)) (node (node (lf 3288473613) (lf 688186) (lf 3288473613) (lf 3288473613)) (node (lf 5436416069) (lf 16845586458) (lf 5436416069) (lf 5436416069)) (lf 893027) (lf 3187075)) (node (node (lf 6107389979) (lf 131956831289446) (lf 6107389979) (lf 6107389979)) (node (lf 8191291231262545068174) (lf 1802339) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577312605488510795824) (lf 17046757502)) (node (node (lf 1450125) (lf 139646432919606) (lf 1450125) (lf 1450125)) (node (lf 9076798002144061571270) (lf 7305658332095684329492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9187586568371679461560) (lf 8926216250))) (node (node (node (lf 598021) (lf 131949717749765) (lf 598021) (lf 598021)) (node (lf 34638576148527) (lf 1022418279878557708) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568226422340206628) (lf 114362363281476) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3457359)) (node (node (lf 1543675923) (lf 131955086458956) (lf 1543675923) (lf 1543675923)) (node (lf 1663051) (lf 1022413883442593828) (lf 1663051) (lf 1663051)) (lf 2056431) (lf 1105925)) (node (node (lf 123156108083344) (lf 918829989817319470) (lf 123156108083344) (lf 123156108083344)) (node (lf 132505178595533) (lf 96766418878476) (lf 132505178595533) (lf 132505178595533)) (lf 679987) (lf 1116988374025961518)) (node (node (lf 97318524477583) (lf 136347764326454) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709622509769) (lf 104463671476246) (lf 123709622509769) (lf 123709622509769)) (lf 1720444884832075838) (lf 112159112527948))) (node (node (node (lf 1384601) (lf 11677679662) (lf 1384601) (lf 1384601)) (node (lf 104465954111648) (lf 16845488142) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805189808295) (lf 15571058792) (lf 135805189808295) (lf 135805189808295)) (lf 3318163)) (node (node (lf 83572884127876) (lf 15033172052) (lf 83572884127876) (lf 83572884127876)) (node (lf 114912724082829) (lf 1022425978875985968) (lf 114912724082829) (lf 114912724082829)) (lf 16175177957) (lf 1089594)) (node (node (lf 1384489) (lf 123151745204276) (lf 1384489) (lf 1384489)) (node (lf 8855446076609906933904) (lf 6125012664882062114830) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023543) (lf 125353251864628)) (node (node (lf 11216124826914795094032) (lf 1144039658134208570) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696388194831515674) (lf 14899429402) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326217) (lf 117653516222469)))) (node (node (node (node (lf 1138823) (lf 1144031961552699397) (lf 1138823) (lf 1138823)) (node (lf 31339638579221) (lf 1117024657037197396) (lf 31339638579221) (lf 31339638579221)) (node (lf 193520556769312) (lf 96768163708966) (lf 193520556769312) (lf 193520556769312)) (lf 3375413)) (node (node (lf 9961593089371192508422) (lf 688182) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 118211393151171) (lf 15234940950) (lf 118211393151171) (lf 118211393151171)) (lf 132506789388457) (lf 3457393)) (node (node (lf 5972959257) (lf 1015898) (lf 5972959257) (lf 5972959257)) (node (lf 100949364581849158054887438) (lf 1022435876628267088) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16175194287) (lf 16107044869)) (node (node (lf 1400875) (lf 1035953265466703924) (lf 1400875) (lf 1400875)) (node (lf 12618104419557713788950) (lf 108861181181966) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1693419988264484952) (lf 126452763508790))) (node (node (node (lf 1155205) (lf 1080989262411497479) (lf 1155205) (lf 1155205)) (node (lf 66524279136309) (lf 1144037459111149664) (lf 66524279136309) (lf 66524279136309)) (node (lf 1013431976714698912) (lf 14765391920) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3350935)) (node (node (lf 5436219409) (lf 15301640250) (lf 5436219409) (lf 5436219409)) (node (lf 7047094345) (lf 1022418281220735008) (lf 7047094345) (lf 7047094345)) (lf 909387) (lf 3416479)) (node (node (lf 1269898) (lf 136355548954736) (lf 1269898) (lf 1269898)) (node (lf 8781650092016033906830) (lf 2056414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057660081) (lf 95666437570606)) (node (node (lf 1062946280492531852) (lf 131948912214070) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 9076798002144061472918) (lf 990899680093700116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1040507) (lf 126452763508794))) (node (node (node (lf 1106053) (lf 1144046255808168048) (lf 1106053) (lf 1106053)) (node (lf 1432179320012849198) (lf 124809334849548) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 134705543946405) (lf 114362497499206) (lf 134705543946405) (lf 134705543946405)) (lf 3473749)) (node (node (lf 3422773267) (lf 13825114190) (lf 3422773267) (lf 3422773267)) (node (lf 6107521091) (lf 15235055652) (lf 6107521091) (lf 6107521091)) (lf 1859755) (lf 8926494727)) (node (node (lf 1351717) (lf 9371873826633658515502) (lf 1351717) (lf 1351717)) (node (lf 132505178595473) (lf 108861046964236) (lf 132505178595473) (lf 132505178595473)) (lf 2007267) (lf 3624304645)) (node (node (lf 105015105904783) (lf 113255335444538) (lf 105015105904783) (lf 105015105904783)) (node (lf 136903762043033) (lf 7010510430214329516058) (lf 136903762043033) (lf 136903762043033)) (lf 1148555360443678910) (lf 113255335444485))) (node (node (node (lf 1006739467) (lf 131953073193006) (lf 1006739467) (lf 1006739467)) (node (lf 14161584323) (lf 1022418280415428628) (lf 14161584323) (lf 14161584323)) (lf 9076870067985174806694) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 16643981396) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 114912724033677) (lf 138003608895536) (lf 114912724033677) (lf 114912724033677)) (lf 1941733) (lf 13825064965)) (node (node (lf 7046766631) (lf 5637619764) (lf 7046766631) (lf 7046766631)) (node (lf 6107603027) (lf 8560027918612425900046) (lf 6107603027) (lf 6107603027)) (lf 8121147447) (lf 136348368306228)) (node (node (lf 16174686383) (lf 8486466156383682871372) (lf 16174686383) (lf 16174686383)) (node (lf 15034196172) (lf 96767761055776) (lf 15034196172) (lf 15034196172)) (lf 3227927) (lf 125351037140999)))) (node (node (node (node (lf 1204363) (lf 131948912263173) (lf 1204363) (lf 1204363)) (node (lf 1387137825643986964) (lf 117656066408534) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025212113) (lf 14765309990) (lf 123710025212113) (lf 123710025212113)) (lf 3408183)) (node (node (lf 7600842263877932630150) (lf 15301640246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8486466154191170060422) (lf 1022418280818081818) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803241) (lf 3424627)) (node (node (lf 14563877015) (lf 136354475212896) (lf 14563877015) (lf 14563877015)) (node (lf 122609573945543) (lf 15235416144) (lf 122609573945543) (lf 122609573945543)) (lf 17114718415) (lf 16643981317)) (node (node (lf 1400995) (lf 1144039658134208564) (lf 1400995) (lf 1400995)) (node (lf 122610110881991) (lf 14899331086) (lf 122610110881991) (lf 122610110881991)) (lf 136905775456441) (lf 9060712502))) (node (node (node (lf 122887) (lf 125353252061284) (lf 122887) (lf 122887)) (node (lf 16711622809) (lf 1117019159747559526) (lf 16711622809) (lf 16711622809)) (node (lf 843875) (lf 107764488110136) (lf 843875) (lf 843875)) (lf 3211591)) (node (node (lf 14026940559) (lf 1015866) (lf 14026940559) (lf 14026940559)) (node (lf 14564270279) (lf 1022435873407041568) (lf 14564270279) (lf 14564270279)) (lf 614443) (lf 3539325)) (node (node (lf 2214813709) (lf 139654620758136) (lf 2214813709) (lf 2214813709)) (node (lf 62127843434569) (lf 81373255860236) (lf 62127843434569) (lf 62127843434569)) (lf 1085498367919390896) (lf 95663149137925)) (node (node (lf 26941189349391) (lf 117656066375734) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426882133) (lf 122060555845652) (lf 66526426882133) (lf 66526426882133)) (lf 208915598884972) (lf 8321974277))) (node (node (node (lf 1646727) (lf 139647037456508) (lf 1646727) (lf 1646727)) (node (lf 1564849) (lf 1022405085873045518) (lf 1564849) (lf 1564849)) (node (lf 9003056068993060733092) (lf 14765572166) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178841)) (node (node (lf 14161191059) (lf 125358150811726) (lf 14161191059) (lf 14161191059)) (node (lf 13893197963) (lf 1022425978204897318) (lf 13893197963) (lf 13893197963)) (lf 9224444023323630321834) (lf 11678048302)) (node (node (lf 56628540203047) (lf 1008901980485795886) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085556881) (lf 14765096972) (lf 123709085556881) (lf 123709085556881)) (lf 2023651) (lf 112155286732805)) (node (node (lf 8781505959783715651750) (lf 131948912214074) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008925627905540248) (lf 990900780007997466) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3416479) (lf 1026933973664432206))) (node (node (node (lf 11476770955) (lf 442420) (lf 11476770955) (lf 11476770955)) (node (lf 97926090784102505085681668) (lf 124809334915092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66528037642343) (lf 3506533)) (node (node (lf 963853893275631750) (lf 123159664394326) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 130305886822541) (lf 1022421581366280248) (lf 130305886822541) (lf 130305886822541)) (lf 8523751535) (lf 14362001413)) (node (node (lf 3825606697) (lf 139646432919604) (lf 3825606697) (lf 3825606697)) (node (lf 48933972369477) (lf 990883187016384526) (lf 48933972369477) (lf 48933972369477)) (lf 7986798679) (lf 9060712500)) (node (node (lf 1450153) (lf 113255738146894) (lf 1450153) (lf 1450153)) (node (lf 140202833862871) (lf 990910676015448096) (lf 140202833862871) (lf 140202833862871)) (lf 3375389) (lf 131950321729620)))) (node (node (node (node (lf 1597587) (lf 8926494810) (lf 1597587) (lf 1597587)) (node (lf 34638441930775) (lf 1026943867054456922) (lf 34638441930775) (lf 34638441930775)) (node (lf 123710025113761) (lf 104465416306736) (lf 123710025113761) (lf 123710025113761)) (lf 3309881)) (node (node (lf 2214731791) (lf 1015862) (lf 2214731791) (lf 2214731791)) (node (lf 4899528773) (lf 120956614631450) (lf 4899528773) (lf 4899528773)) (lf 9150634525732254580904) (lf 3375481)) (node (node (lf 12416458905) (lf 131956697071716) (lf 12416458905) (lf 12416458905)) (node (lf 122609439695047) (lf 14496325720) (lf 122609439695047) (lf 122609439695047)) (lf 62129722695761) (lf 1106044)) (node (node (lf 11879669901) (lf 1117024657037197364) (lf 11879669901) (lf 11879669901)) (node (lf 135804250415255) (lf 84672327663636) (lf 135804250415255) (lf 135804250415255)) (lf 136904835801273) (lf 112159112134714))) (node (node (node (lf 1171591) (lf 1080990363332509798) (lf 1171591) (lf 1171591)) (node (lf 11585104751532957843482) (lf 1022401787203895308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859747) (lf 14899724350) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 11879587985) (lf 117661435084876) (lf 11879587985) (lf 11879587985)) (node (lf 15638012101) (lf 10738229280) (lf 15638012101) (lf 15638012101)) (lf 2056429) (lf 3441023)) (node (node (lf 1318945) (lf 1144009971319865390) (lf 1318945) (lf 1318945)) (node (lf 62128917192777) (lf 87970325725196) (lf 62128917192777) (lf 62128917192777)) (lf 974931) (lf 95666572050478)) (node (node (lf 34637770711055) (lf 1144037459110920246) (lf 34637770711055) (lf 34637770711055)) (node (lf 103971162662587912732344344) (lf 990876590483390486) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087) (lf 1008918475777507404))) (node (node (node (lf 1646725) (lf 112161863598126) (lf 1646725) (lf 1646725)) (node (lf 1515697) (lf 124809334865934) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798886) (lf 14899871824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987)) (node (node (lf 12013756563) (lf 13825441870) (lf 12013756563) (lf 12013756563)) (node (lf 12248998395249496195084) (lf 15235072038) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7584194637) (lf 442373)) (node (node (lf 783718705347707014) (lf 9371954891426951331886) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8855446076609906966728) (lf 990873291411587086) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1859795) (lf 6040223749)) (node (node (lf 1450033) (lf 139646433181754) (lf 1450033) (lf 1450033)) (node (lf 1117015867454455960) (lf 990910675612794906) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3178761) (lf 113258019799045))) (node (node (node (lf 13624270987) (lf 15435874356) (lf 13624270987) (lf 13624270987)) (node (lf 1026930679425286276) (lf 1022405086409916438) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66528037642281) (lf 3457383)) (node (node (lf 1677910037) (lf 136353804124246) (lf 1677910037) (lf 1677910037)) (node (lf 8707800064226900869260) (lf 15235219512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449927759) (lf 1089626)) (node (node (lf 11879653543) (lf 1144026463994478644) (lf 11879653543) (lf 11879653543)) (node (lf 12544182333624451366932) (lf 8560081961807954444302) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712130791) (lf 3892756485)) (node (node (lf 16174686353) (lf 8412724217184495861838) (lf 16174686353) (lf 16174686353)) (node (lf 123160269340878) (lf 14765260832) (lf 123160269340878) (lf 123160269340878)) (lf 3244321) (lf 9060712532))))) (node (node (node (node (node (lf 1204357) (lf 1026938369496236039) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 125352647884884) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 14765293604) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 13758505101) (lf 475190) (lf 13758505101) (lf 13758505101)) (node (lf 98530627489893313900199942) (lf 124809469149206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835915945) (lf 3285391)) (node (node (lf 3825410069) (lf 15435874394) (lf 3825410069) (lf 3825410069)) (node (lf 44535523106831) (lf 124809469542470) (lf 44535523106831) (lf 44535523106831)) (lf 16175194343) (lf 15435874309)) (node (node (lf 12416589993) (lf 139646433181748) (lf 12416589993) (lf 12416589993)) (node (lf 48934106488855) (lf 8560145012202737745934) (lf 48934106488855) (lf 48934106488855)) (lf 2039929) (lf 8926167094))) (node (node (node (lf 172037) (lf 1026943869403299936) (lf 172037) (lf 172037)) (node (lf 93696104730989123407855654) (lf 1144040757645852762) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1013431976714764496) (lf 114361021104176) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506491)) (node (node (lf 5435957261) (lf 14362001466) (lf 5435957261) (lf 5435957261)) (node (lf 5973286981) (lf 1022407286104293408) (lf 5973286981) (lf 5973286981)) (lf 893003) (lf 3219847)) (node (node (lf 10403070090) (lf 136354877866086) (lf 10403070090) (lf 10403070090)) (node (lf 8781587041621250719886) (lf 1859804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507192074449) (lf 95666437521454)) (node (node (lf 15906250893) (lf 113258019799094) (lf 15906250893) (lf 15906250893)) (node (lf 8191327264458147414166) (lf 990888684977258516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1121531562716496056) (lf 123151745236997))) (node (node (node (lf 204817) (lf 131950321827952) (lf 204817) (lf 204817)) (node (lf 69823216705591) (lf 1022425976460066828) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598382910851810972958756) (lf 118760409858116) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3342673)) (node (node (lf 1812111379) (lf 136353133035596) (lf 1812111379) (lf 1812111379)) (node (lf 5302231115) (lf 1022418281489170468) (lf 5302231115) (lf 5302231115)) (lf 1958091) (lf 95666571689989)) (node (node (lf 2886000675) (lf 9371864819434403758126) (lf 2886000675) (lf 2886000675)) (node (lf 123709085573321) (lf 101164465455116) (lf 123709085573321) (lf 123709085573321)) (lf 13651140118577370775602) (lf 95666438111278)) (node (node (lf 105015240155279) (lf 1008918473160097850) (lf 105015240155279) (lf 105015240155279)) (node (lf 136904298930391) (lf 118757322850326) (lf 136904298930391) (lf 136904298930391)) (lf 14093884496544902529086) (lf 112159246745676))) (node (node (node (lf 1646745) (lf 123156980039726) (lf 1646745) (lf 1646745)) (node (lf 4765294659) (lf 1022401787740766228) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 15571075176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457)) (node (node (lf 83572884127876) (lf 15301640276) (lf 83572884127876) (lf 83572884127876)) (node (lf 112713566560397) (lf 1022431476434206768) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933) (lf 1105978)) (node (node (lf 2751782949) (lf 131948911968308) (lf 2751782949) (lf 2751782949)) (node (lf 8855446076609772716176) (lf 7010456380421731205134) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523817079) (lf 125351036878855)) (node (node (lf 1369155862660448272) (lf 927853681746493516) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15034196172) (lf 127553684439066) (lf 15034196172) (lf 15034196172)) (lf 3244303) (lf 117656804573268)))) (node (node (node (node (lf 1204359) (lf 123154362794074) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 139646433460308) (lf 31339638464533) (lf 31339638464533)) (node (lf 193520556703776) (lf 101166210285606) (lf 193520556703776) (lf 193520556703776)) (lf 3391797)) (node (node (lf 113811198713999) (lf 14362001462) (lf 113811198713999) (lf 113811198713999)) (node (lf 127008023109831) (lf 16845553686) (lf 127008023109831) (lf 127008023109831)) (lf 136904835899593) (lf 3482023)) (node (node (lf 5973155865) (lf 17046683738) (lf 5973155865) (lf 5973155865)) (node (lf 12322920481182758551566) (lf 124809335406672) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17114718439) (lf 16107217008)) (node (node (lf 3959808043) (lf 1080989262411497524) (lf 3959808043) (lf 3959808043)) (node (lf 12618104419007622332438) (lf 114358739402766) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1693419988264484920) (lf 131950321729590))) (node (node (node (lf 1220741) (lf 1117018060839911524) (lf 1220741) (lf 1220741)) (node (lf 11511025036863824265240) (lf 1035953266943115364) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1013431976446263456) (lf 14899609648) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567)) (node (node (lf 9731956877) (lf 15435874362) (lf 9731956877) (lf 9731956877)) (node (lf 7047159881) (lf 1022424878290599968) (lf 7047159881) (lf 7047159881)) (lf 909355) (lf 3441021)) (node (node (lf 10403070090) (lf 16107143280) (lf 10403070090) (lf 10403070090)) (node (lf 1712209) (lf 15571116136) (lf 1712209) (lf 1712209)) (lf 132506789224625) (lf 918829990421299246)) (node (node (lf 1433647) (lf 139646433132598) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 107762072190996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007707) (lf 131948912001029))) (node (node (node (lf 1187975) (lf 136348368339064) (lf 1187975) (lf 1187975)) (node (lf 17114325167) (lf 1044959917515800588) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 990910678565584966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490133)) (node (node (lf 10134659219) (lf 117661569302606) (lf 10134659219) (lf 10134659219)) (node (lf 13893214411) (lf 1022413883576811558) (lf 13893214411) (lf 13893214411)) (lf 2056395) (lf 139647037456389)) (node (node (lf 15369314469) (lf 1026916379263664174) (lf 15369314469) (lf 15369314469)) (node (lf 123709085556937) (lf 114358605185036) (lf 123709085556937) (lf 123709085556937)) (lf 2007251) (lf 8925921332)) (node (node (lf 105015105872015) (lf 1144027563506122810) (lf 105015105872015) (lf 105015105872015)) (node (lf 136904298930377) (lf 96767358402586) (lf 136904298930377) (lf 136904298930377)) (lf 1148555360443547838) (lf 113258758045774))) (node (node (node (lf 1812062219) (lf 136351119769646) (lf 1812062219) (lf 1812062219)) (node (lf 1613893) (lf 1022425976996937748) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3375461)) (node (node (lf 10256777027746147745798) (lf 1015892) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 121510062301325) (lf 1044959919931719728) (lf 121510062301325) (lf 121510062301325)) (lf 1941709) (lf 13825531982)) (node (node (lf 3288670245) (lf 123151745237044) (lf 3288670245) (lf 3288670245)) (node (lf 6107619411) (lf 90169483231246) (lf 6107619411) (lf 6107619411)) (lf 8523800679) (lf 136347495333895)) (node (node (lf 11879702697) (lf 8412724216084984234060) (lf 11879702697) (lf 11879702697)) (node (lf 1810636) (lf 101165807632416) (lf 1810636) (lf 1810636)) (lf 3277079) (lf 125353386082388)))) (node (node (node (node (lf 1335435) (lf 131950321729626) (lf 1335435) (lf 1335435)) (node (lf 31339772796967) (lf 1144031961552732246) (lf 31339772796967) (lf 31339772796967)) (node (lf 123710025212065) (lf 127554489745446) (lf 123710025212065) (lf 123710025212065)) (lf 3424567)) (node (node (lf 927837190414786694) (lf 15435874358) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8486466157489772093574) (lf 1022425977399590938) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 9150666052579048063176) (lf 3473779)) (node (node (lf 10805780629) (lf 15033401440) (lf 10805780629) (lf 10805780629)) (node (lf 131405666967751) (lf 124809335472216) (lf 131405666967751) (lf 131405666967751)) (lf 17114718383) (lf 16644104312)) (node (node (lf 1400971) (lf 1080990361923141684) (lf 1400971) (lf 1400971)) (node (lf 135804653084887) (lf 127552879132686) (lf 135804653084887) (lf 135804653084887)) (lf 136905641238745) (lf 139646432886789))) (node (node (node (lf 188423) (lf 1144039658134208517) (lf 188423) (lf 188423)) (node (lf 136351858360472) (lf 1022395190134030348) (lf 136351858360472) (lf 136351858360472)) (node (lf 1876195) (lf 14765457464) (lf 1876195) (lf 1876195)) (lf 3260743)) (node (node (lf 10805715085) (lf 17046683706) (lf 10805715085) (lf 10805715085)) (node (lf 15638012103) (lf 124809335013408) (lf 15638012103) (lf 15638012103)) (lf 109412288176133264657432618) (lf 3359103)) (node (node (lf 1812111373) (lf 17046683772) (lf 1812111373) (lf 1812111373)) (node (lf 62128917192783) (lf 990876589812301836) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367650955440) (lf 95666437783598)) (node (node (lf 34637904994343) (lf 123151745499190) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526963769431) (lf 14765162516) (lf 66526963769431) (lf 66526963769431)) (lf 208915598884972) (lf 8926494778))) (node (node (node (lf 1187973) (lf 11677368366) (lf 1187973) (lf 1187973)) (node (lf 1564833) (lf 1022413881966198798) (lf 1564833) (lf 1564833)) (node (lf 9003074083391570215076) (lf 14899789894) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277145)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (node (lf 1679437) (lf 936839988602601510) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 425989)) (node (node (lf 88858040197222780681601030) (lf 95665833852974) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132505178579089) (lf 127552744914956) (lf 132505178579089) (lf 132505178579089)) (lf 2023635) (lf 113254932578309)) (node (node (lf 8781442908838841073806) (lf 8322187322) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1117015867454570648) (lf 108861986488346) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3482023) (lf 1035941172919189582))) (node (node (node (lf 13624254603) (lf 475188) (lf 13624254603) (lf 13624254603)) (node (lf 125907840344261) (lf 1044959918052671508) (lf 125907840344261) (lf 125907840344261)) (lf 62129454243881) (lf 3359079)) (node (node (lf 117657945956486) (lf 125358687682646) (lf 117657945956486) (lf 117657945956486)) (node (lf 130306960629901) (lf 1022435875017654328) (lf 130306960629901) (lf 130306960629901)) (lf 7584211023) (lf 14362386518)) (node (node (lf 7046832169) (lf 112155823800372) (lf 7046832169) (lf 7046832169)) (node (lf 48933972254741) (lf 8560036925811680657422) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647) (lf 139646432870405)) (node (node (lf 16174686377) (lf 113258019848270) (lf 16174686377) (lf 16174686377)) (node (lf 140202833862863) (lf 118757993938976) (lf 140202833862863) (lf 140202833862863)) (lf 3440925) (lf 136348368306260)))) (node (node (node (node (lf 1597603) (lf 9060712538) (lf 1597603) (lf 1597603)) (node (lf 31339772698647) (lf 1144037459110920282) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890961617) (lf 990899681972748336) (lf 123709890961617) (lf 123709890961617)) (lf 3359035)) (node (node (lf 3288473615) (lf 17046683702) (lf 3288473615) (lf 3288473615)) (node (lf 5436416071) (lf 124809334964250) (lf 5436416071) (lf 5436416071)) (lf 9150666052579047833768) (lf 3408249)) (node (node (lf 14563942553) (lf 136354743648356) (lf 14563942553) (lf 14563942553)) (node (lf 122609439694991) (lf 15235481688) (lf 122609439694991) (lf 122609439694991)) (lf 62129454063665) (lf 17046683653)) (node (node (lf 1400973) (lf 139646433460276) (lf 1400973) (lf 1400973)) (node (lf 122609976631447) (lf 990879888884105236) (lf 122609976631447) (lf 122609976631447)) (lf 1121531563521933528) (lf 113258623778874))) (node (node (node (lf 1237127) (lf 1117019160351539302) (lf 1237127) (lf 1237127)) (node (lf 11585104749883086422042) (lf 1022405085738827788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 127556100358206) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 14027071633) (lf 13690945612) (lf 14027071633) (lf 14027071633)) (node (lf 14564335817) (lf 15235022880) (lf 14564335817) (lf 14564335817)) (lf 1941707) (lf 3473791)) (node (node (lf 1297089471455625232) (lf 1008901980485500974) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 101553310987325458780586000) (lf 990882087370522636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974899) (lf 1026916381478387758)) (node (node (lf 91277957943850287122169894) (lf 1117018059967332406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103972048106303450790821912) (lf 91269531746326) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1720444884832141422) (lf 1026932874152804428))) (node (node (node (lf 1253521) (lf 113261375242286) (lf 1253521) (lf 1253521)) (node (lf 1515681) (lf 124809469083662) (lf 1515681) (lf 1515681)) (node (lf 108203214782563297027211302) (lf 127557308317776) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473755)) (node (node (lf 14161240211) (lf 139651802185806) (lf 14161240211) (lf 14161240211)) (node (lf 100344827885064449117683724) (lf 16845684774) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389501029) (lf 1089590)) (node (node (lf 8486285992611741450374) (lf 1026916380874407982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8265082710607389065360) (lf 8559955861018387841038) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1859763) (lf 123151745187845)) (node (node (lf 62125695688745) (lf 1026943867054456890) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558312547387064394) (lf 118757591285786) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3227913) (lf 113258624155726))) (node (node (node (lf 11476885643) (lf 16107044916) (lf 11476885643) (lf 11476885643)) (node (lf 1026932878448541828) (lf 1022413882503069718) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132506789404901) (lf 3359083)) (node (node (lf 2214797335) (lf 14362312790) (lf 2214797335) (lf 2214797335)) (node (lf 8707854109071898132620) (lf 16845832248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449927727) (lf 1106010)) (node (node (lf 12416524455) (lf 113258019799092) (lf 12416524455) (lf 12416524455)) (node (lf 1531270608053633044) (lf 96766553096206) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130775) (lf 8925954102)) (node (node (lf 16174686377) (lf 1026933973060452430) (lf 16174686377) (lf 16174686377)) (node (lf 139653010940118) (lf 127554087092256) (lf 139653010940118) (lf 139653010940118)) (lf 3277089) (lf 139646433132549))))))
set_option maxRecDepth 524288 in
private def p18369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f16241857d0f892f2e5d08b3d967a04dc5e54d398a160d2429a4d378906141c2994d3586de0f8265ac5b70d6f32d435b46458d1e1912699c4df0b561ee43a58d29831e081c691c2391933326430f4d218416158268fc5b1031e091411c4d1b8d86338a2e3c5c7108300b401881ed032606b22e3c7470ee6171c241884109fe11bc01984d1106a10cc016803103f606b40c687b70b62081c3c9857702aa091422e8d2704713226659862498d732242a34b0b87e610ba2e3c5c700622b342e3803309a220d45818441165d059e0b38ada95ff142c1a48530903b14242e6467b805a00c429984c90359171e3c9867b0a920134004805b15b21d1c0ae87c5108215dc27f881d0b8e214a40ec5091a411f1628384688cf70fec33d88530af614242d0853304b2173233dc03309a220d433d87df0a1614c419783450f89196632c86b90cce102a3e2c7c509c216b43fd8273103a0b24635863b05b52be62bf83c70b3d19ee33d8ad98a1a07cc299467b8a021d1c3c985730b8f07ec2e344d1886e13422e3c02d00621dcc0d685ad031a1edc12485c7040e1aec63a82388c8719ec351864289a3158c244844e87f70fec01680311a46134456c852f035919ce347867295b3131456c4aed89f6116a56fc69b0bbe012a1fdc4c507f62b660fd8534951f19c435186ae9513044c03540bd9a4a02f42d147398caa17ae35285ea8e570f4403546ad9a0a197a05ec11d01791a4e35686930a8d0fee6918d1f0e56154c2a583fb0b4614bc39c8c8c94c334a42f6473996422bcc2ad855309a2131401f803d0082010c5478a6515be075c58583ab03720e1c39c43fb87f61cae1ad83571a350fee2ce852f092a0fec20c8d2d007e2a2401e8a6115b2010426284d1007a075c57c872b15d92b660208ad887f7346c1a283fb098a00f4268804103ae00fc57f8af3151e299456f872b843e06e43954d31818a03ba1fdc5b300d60f341fd4d2f822a03ca696c3d11a570d6c0354969840e08244b446178d46185a34ac6a30d2a151a307c6ad0c1d34a634d85fc9a4f34143124d25823e02f605e806a9a471314690c1fb0a65347e2a984c50a96124c2988d1d857e167a68dc3e716510fee1fd8b2c904f19241bd4825904a209c03545e198ea18521e1c3c30096178432b483b907220ec0354d19816a01aa68bc12100d504b60f98264825704b400a812a9a2b08040ff806a9a2707b428681d89927324c6364d118c5218bc3314d0f8b66160428785cc8ca71a8c3294d0d8242061c060806a991f16c40928c8e9a1718bc3144d0983d20752683c1e903b1186630c8d058d1e19f265dc5b1048e32ea681c28f08cd1ade35b861f0b8316b42e0853f0471340664186a899ff1ab43344cbf886a32fa67ec56f09f616fa67dc0b301253346142845a8cb7196c6684cf9868a0c9a67bc36f07bd33d62f0804a8c3b199430e4cf386de0e32678c4e70a6133be27a85be8d07143429a44b78d0612da676c5090b9532f62c185ca8bab175435545db8d6e176c3548cbc998716bc2718cc299d71ae432c4cd18b5e0f8c1f084ad19a117162d685c499d3018c0338144992b14242e8466b8ae6170a32dc5ab0d6e1aec2ed85d50d52196c64a45d98bb219aa665c4f519950f5e1f68c6287a70f4c03383d6875b092c2da43a7875a155c1d34ce78a0616b42b9824b0b81339616a82d3004116d62d685b50bae338e2d6856f09f6170222fc43508bd338621c8511051e16142364cdf830205ec2284cdd887210f40af467f8bb619fc25b4cdb8b7612dc35486b90cfd19862ec866099b316b42da8c7b8d52176c32c86b718f5335e356865a99ab136c27a8cc5998a16fa1b1c3630cb5334e66086bc99a314f42df4ccf887610f40104ccd8ae216fa31ec68f0c79332e2b985be9993148c663c6ab0d5a1a2a662c5ad1987326435b462189ea180e2d685c08baf32d435b4309886a188431285d50bae180c33c86830382117c18484b699831a8c33d46818d0212da65fc28508bd32f62d785b89977082411c4cb9831e082412045bf8b5a16fa31dc6590d7218ea65bc659196b1ae43544cb38d1e1812289c15d0a260582658c04102ba144c6524caf8462012c30d85e18d0e1782656c26905250356018817b02920542069c0d501a61582075c02f01d50e5e1c883970ac1329e23082b70082329a072c0d101c932ae0ba822e9953034408c80e4994f058400f829497ff010c15b806a97e72ffc28f8bf2994701046514ca582f601040a4816099470584004806a994301040be81628c671a943194c9f8b6615ec6484c9d869e01aa64dc5ab07c6196464cc5db0d5216ea64bc5ab0c3e189c2ed85d90d52198464ac3e31927129c2dd4c918a2e093c2e64c8f847e15141f24c8d846608d40354c8b991616ec35485db0c3e1a4411c84b30a8d322e25284a90a8e08e4644c6950d46188a643c0cf01d1321602f83d48d0b18fc25b85d90d09320e35c861e86c7175435d435d86ba018c1b14c818b5a188431385d50bb21aec33085bf095a0f8a63fc437089d31f62f6869b0bcd31ee2d68501059616fc29e83de98f30aec2cf4c778d7631d6356862098e7081c11c4c718b5a196432d85db0baa1aa435d85b5094616fa340c6ad0d0131be104823e98db16bc635c36d07bd31a613482b10ac609f224cc6b90d6d125e24b80690931) (ReplayFast.packedGroup 6 0x5c09341e58bc6182c0f24d7b88e634b62708d2c9a9f353c6454d7999ae17543534d778bd6177267dc19309a901e603c8cfa9aeb01e40494d7386860b3c19141f18af6172a0f7c1f103de01aa6b8c3b10b4d35be28b8cbc9adb093c6b5c5170ba135a622183790c9e19d26b3c4e30b6d35962c18c909abf063c6af4d6389c635546b0ccb70b6d357e2db8d010479357605a80969ab7145465e4d59817e05126abc5d9081535561b78d5385920f7a66dc5ab031e336a6a8c189093507e616583de83eb07e40fa4d4f86f2352e325865c9a930eec2c64d47874e0e941b980f29a6b0624698c563093534b6139844299ff0edc2c64cf78af6334628a85ca997302cc04b4325898e0c920fac1f500d532be13482948d031a0433c4c93821632ba647c3b50b19322e1648c6c98e716ac6454c6f807a353a0f5c1eb1a912bb621b8cfe90430d6469646b98592323a353c5ab1925113e21b844e8d4b15d466846a3886a352a350c5571a8d1a6e2d88c728d3300dc6984697886a2bb2347c5ad1a691a362bf88208d0f16bc67b4677848a32e2335c5ad0cd508f62d8823c888710cc221445b886a116a13ac02b04e903be01b80ee81db00dc076408b806a022a046c0350119056601c815882af00e40ab466d8b6231ba144c03b05110a2e01d828a850f00ec14345c38b5a170a22ec43508b9179635c85e48ca31ae433b46378d721942304c6870c1117a634385e88c5f1a1c31b45ed8d3617b2309c62f0c2517e631785f88c9f19b4327463f8cda18fa25bc68f096d19c6347868c8ccb1a8c35046118d461842325c6a30c95191e35186708c5b18b432346398c5a18e2315c6650c55182e332860a8c631a9c31846018d4a18022a3c6990a8d1a4634b85468bcb1a442a3404b8bca012a2f1c5e3009517762ee804a8c5318a431786c30c0508e62d88238848316c4120423b8b6208ea11fc5b1047d0f8e2d783e287bf16bc1ef43e18b5e0f821f2c5af07c911162198444888f10cc22344498866112269fc03d1a7d0d36274834c9a5f00fc6974d418b66350240ec5b3103933ee01e8cfa8f5b0d143d6475989ce1d62689c1931a2532562d98c9499db16cc6764cbd8b6632f2658c17b1961144e020851299bf10dc66f4cad808632b2694c501199932a60178ca8994f060465340e5805e0392648c5b319210576020815c82bf01040af41618082058214ac04305290a6602182988527010c149429180860a4214bc043052d173e2d985ce8b9b16cc2e645d18b6617422e5c5b30b95174e2d985d282c701040b14089805a0222074c02f01d1025601e809488db10e42364c87805e321a07ac03f01e903e601f80f881ef00fc07b4097807a025a048c03d0121024e01e809281cf00bc07340f3807e03ca228c43708a1115621b845488d710e42354469887211a2233c43908cd0546018815084f700cc13d4279806609e213fc03304fd09f6019827c850300cc1404453886e114a22bc43708ad0c4e01e831299bb16ac6944a298b5628a2268c4e509a12106274884098d3010466e4607806631a22efc04b0bbe1a6c30381e69a9f024403d807d80fa13526a6c37106e600826a5c4fb08b90c4e05a83131a7d35260c980b50176075c65281ac9a8b15342aa859e9a7f01f40494d33807a01040eb4d298b5e16c44ed4d238ac612242cf4a298b5e16b45144d038afe142c21c84831a05346e02183a699ff10f42668151035931e62198435145d0d360fe834c97132e240dc8c12889f158c63c844e996b2f3c09a8b4497d315fc1d4854f0b45258e28184fb12c516a65f8844117d1169e2d385490b511cae1e7872a966f04cc09c8b369933045408985a290430f341d547ad8a160b3c1944769879a0e9a3b2c00d001e04a23acc50b068a14d21a6c50b069a14d2026c841009919f6314862f1a35187e2d58c988b7716ac2dd86a90d72187c11f8605824a20822e3c249048a1e62184c43509fe15dc3d6404d87f6171c01984d10612350402687270eca1d4c3bc84df0b6b063c2da404d87f60c2402685c68b6b09246a4404d9a8216ac01984d1009a1cfc3d5883903f619ec12485031a6e11bc639882b0c4a10d42b7868f0cfa11740aa878a809b3504016804d001200c402d84df0c0a05743e285b50e5a1d2c3a081fb035a091c27d818d196916d62da824504961ee22dac04d00b600240ae87c5005a00c42da46058c0a1ca2355ccff0d5518166a086050efe09243cc460589be350401680311a66140c0fd81ad031a32d43bf43098b8e16ac01984d1009a002402d82431a8a05743e28d230e4e1d943a987690866137c0c78209047205542bb84ff0c4a0c2434786050eb1348e2e38d231a891816302867d0a1606fc69f845c9a47013402d800902ba1f1412185ab00661344691873f0f5620ac63981fb086a05542bb84ff0c4a19ec347846f0cfa1172691c205048616ac016803109be34a439681fb035a063469145b59a6607ec0d6818d0a06137c65a85b48f5b055422e45b58b6a1eb2694c4df048616ac69486e49a93140c65ac5ab1969351e2a783930b4535163a782430b5600cc268877f0f161ca463984df193134ce01984d11a6620e26a1c4df0b6f16ac2db47c588721f126a0c57b103934fe23781dd0a6534f61658c6c952304dc5484d3b8a160d2419545b98b5616e2639c18f18e5)) (q (ReplayFast.packedGroup 6 0xdb432c4991813a296a4c7ca6902122ad24c6c437087226344c88475131d059e72f81671595399e086810514e539960578e6380e202424cec0ad013e296a4ccc99d1331398617780889cbf05cc0b68ac29cbb028c0558a4896c30bcc13f4aef801a013c0444acf959e2bbc0b48ada959f05dc0b68ace96330ad45b04ab995722c442048b189cb729cc2048a709cb32acc0998a989caf045c0754e5381de1ce41de499d88e22672727c09b19e918e621b843d0c71383600a8088955f11045574d8b81fe03ba541c03b006e2a0a6b4c5550aba10e421d83ab07520c541494b1f965e2c7c2c58afc9a3b08fc653c4b507c9061621b843d030a05425cbc18503592e466a5837a971b13841398d6897172c0c1bb8b1e970704945b7c36f07c107f60fe853496c710dc21d827c96c310e421d8395052907960dc81e484f70bac15c827a950f087c53e4a65823203aa531c2b901760bb41b3467d849219f434d4831949a04e453a480782c207523fcc0bb1c19178e56f8e5283c7178c0f147ed81760d7a3b7c5550a9a0b0468e47678aaa15346c5463983060542303cb0716320e1c5434465886e10e403380650935118e27a85670c05033e01b80cf16c5113625c84c103b10efe150826706ee0a2c1df862f0cad0e6e2768c7e81f309a413e40cf80762e3441880cf00ce03da067c465172200ec5c6803916f2329c5cb80f9073600ec5c6801d0036033c14a8b6108c60e6c01c8b790c722e0c2c587f90ede0ddc1078b8b16de113413e446380762e3401c8b7908c6152430385631c9e2e2c5b7837708821fb2232c03b171a00e45bc8ca7172e0e6c08a82b501ea0f6406786070b36158c5b08b8b170603545b7820f08821d9a1cdc03916f200ec5c68a6514c6201c08a839b056a03d400e8e1708ca0a5272ace1701e5201e403803b171a20c61d08b94900f00e45bc803b171a201c23288309ca717f409f483194c6299470b80f8900f2e4401c8b7900762e346578b8b1ca632946538b6f08aa2e5c22087ed100e0ed44184e53994e394c08985a69ca703d4653801b0b4e39460bf81609bef0dbc6fb4e4f82a203540c284689b1f11b46c784669c9b02e406082fc8ca319442db4e4b8a6e098c2d34e49991a01ac24a85a69c8f15cc3014d9f859e0d146cf4e458a0e120c2984e4386de32da29ccd150a6f14e425c85369c83139c1a985308d4b10d43524cb78b6e32dc0fc46598cb207e271fc5b71c7b36142c64e3b8b06173a71cc28f1bb638c41d7846d1a5e060400d815c9c6f0a0c19783229c6b044c07b46518ca21aa2719c6b10ce21482718c28f0b0a0e92307c60f0d3d38be23f85070a6138b61e4842e9c57142465e4e2987ee33da713c6730cbd389631f86749c4712042d24e2184560ec42d14e1f9c3e1afa221c4790885387e33885229c3b136c2db4e1b89de0be270cc45918c935362cb85930ac103c600d801501e2353270bc0db01b2158270ac071015e02246fd809119f70b3c28c8cfa9c27006c6d543038972131c17e42fb860612fc17d42f785ee0ba426a4e11822e039a0acc45902b118e6089817f046d049e00d81268be7139424e432b8c7217ca192c3250655383e28785d29c1b0bbc1b34e0b81760d92704c4b9098e0bfa67dc4ef19f5319e28f8c669c0f01a403083649993136c66442f185ca0bc426a4e05802601aa348cd050d21380e225827c81bb03742b0414b829605420bdc17b02b938062ce82369bff01cc0444dfd8b0617326fdc071015e024a2e0c499190617026fcc4b70c4a1afc2e04c778c0631dc11c4cc9999216da2f6c0ff00de03242f385ed01dd37de2b583b7071537d625186029be70824639406f80de0232589c2ab162535366a683a8995f0ac46574df18cca1af26afc1251abd37be63f8277195d37b608d80ea9bd7047c1ea8063028937a62eb85b89bcf044407b4de58162025a6f1c5030c05378630882109437038c1084a0199ea2802506c5670b85280632b83be87670ecc50083bb14350ece1db83b31419377e29e84ad07bd377636086b30b8a128c2db4ddb8a22161414784669bb30b0c2504dd78ad21a526eac4a90b6d36f66de823e9ba7064c0ec4dd199ca135211dc1250475373e1b68c709b9b0b3c6cfc5111b3d372e25883de9b9304ac5f24dc78af6173a6e2c071004136a628b8da89b87334c184461982aa0c2430c82269b8315cc6cc4dbf886a15dc34a4dbd896a0f8a6ddc5e50d5136de2d581251b6d08ee64b823a9b73045407b4db7992e19da6dac2cf07f936ce0bf81629b63018403281449b5f12ac2df4dad80be0d9a6d5c11101e536a612785d29b1b0dac6c64da789da115a6d2cd67196e322a1bcc36b06f1083632586650d2a0dec106859098e3159c6384da38baa16da6ccc36d1b31368608e806a9b3f0a3c1914d9d84da09e22e5c5810a1e172a6cdc36f0ae231c663883df094e12b46624d999af231c41ef86bb095a16fa6cbc46f0506119a6cac5d70b6d193e32786b29b2709a41484d579aae1aca6c8c4df19b1363e0c0815c8c17182c35d4d8d876a0e2a6c5c2b5056e167a6c4c66508de1632227c48f089d09de275827718fd361e33085469a9f09cc6a74d858baa1a7a66dc2c719b5360e08980f29b0300741494d7f8316126a0ccc1d903b606640b0460b99ae0f7a2f1c60b0bc535f608c80e6824f) (ReplayFast.packedGroup 6 0x1aa434a8ceb09623d160928ec69de73bcc3364cf1868a33c27a1cd670bae34a27a0cad903a606040cc4f3f9b461a7a702c4f51c093cf60c7867e9e7732940ea4f398a1614d279bc125194f329c1204f3589b63cce2db8dcb8d5e1aa434a8ceb1b950dd623c83749b2f0db4658850f0b02365c0fc8f089e6306040b14df58b561a4c34a86bb0d5e37d2797c47508b533be2b38cee999b1a3c1b18ccc9e5b13d46664f2b83f61d62789c5af0b7e1af478986ba9e5310e424b8b2e9cf301cc73c4f27840e0852341c1f30d0531de1248503031e31da337cc830cdd3c963258ef28cff1414163867e9deb0b2c77a4c6b8b9a173c28a83fc84230db40718207024a08441f284b5096231ac11f4df59bea16da791c5010b7d117e27d845e8b1309246f14211840e197433186610c961844685837b042208fc2c484b30a8d365e2b583b506d6194c332838b1b2e323a790c0b101253c7e2c185609e3b0a3c2c285111b1d3c6e04781d29e3319846454f17976e31841bb8c489e2b055422f4f138d2a335c6e54eff8b6231d477f4f1187d630ea75bceb70d353b062868ec09e1f0adc1d3437187520e9c1b882929d2b3a543ac4f0d97fa2edc09c8b549e17358469e4eff9dfe1a4a76bc4e7068a3b5a784c8d307f223d26bbc345059e0bf2140c2b9050103766bb80ee80ff01fc06e44678a1e119a15dc2bb05011a1634282da9e0f0cbc1924f05806600c422b4d4f86da353a76ec36b1db93c0e21a84fd059612da6ebc4351bad184e30986b4888708242214f018b563b7e1b58ede9dff12cc2a1823888870dac2214efd80ce0d8277dc57d08cd3be62758e9e9def0b1c25b4cdb89c6141466d4ef58a0a12da221c57918e50dd62c6837508853bae6418ceb06da04947754ef382660dea236c041008611b239fcef30e7d3b462798ed09be715b46f9445d89e611d42b4845c9dcf19cc7734ef389da114a778c02700560dfa777c4750ad2163a76fc4351dbd3bb606980e89a43007400f8d2097eb0ddc5fa4eeb87ca12d411e4ee9896a08fa773c273088534766758c831a393b9628c8322991f15ac64744a180ce0194250462b8c5617c2771c62307ca12c434a4ee1824a243a76fc5750d293b761da837a85eb145417a4edb8b62197433186951a1612cc1204ed9857609e217ac2cf05e917fe16785ff05e911a60a98468826300640984ed7859e0bfa098c01d02610b8616382e09dab0db4769c2cb07c93b4623a852285eb0d0c19442e785ce0bd426a407580ea0222767c4b9098e0be2766c2bb04f93b2e025862d067d3b262b583b50b2131461428c5081bb03740944ec786da0f92614c5af06da1a4a60fcc29174e0ddc60f460b999a0dbc3054ec583f6387e27485349adf0fd46b7444589be111264ec3551939118e27a84d908c611e470f4ec38af61732760c19309d2135275fc4791d453af625c85490b9937c61258ea31be2118a75dcd950c0534ae1ac8d2a9d7316dc680869a9d4708b42b6858e80ef10d403b4e0589b63ae2314c0331c090efe2b98628821304241df40f180b203c26f7c4eb1bdd2bb625d8aec9c8f13d4723415982da0562735c2bb07b1118615b84609cd3047c7354e038832380a700c18b1c0138be2128e688887136422146a589fa1a92351c4e51c5d1a662b786a281fb03f434c46978ade1a5a33bc5b10ced383e0578ea2819f00d406740f9856203e26c9c2bb16c532c62c08e0e897b0ac46c943fb897a0fea0a4c149196132b61588cac8c53091c3148cba9d7336547234eb79a161ad42dc4eb58af633b2759c12507c53446688823e9d630f8c757c3630c053ab625184a918ed3aae16183dc9a2f061c68b4ea98d2618541134ea7855602b42ee4ea5857e0f6218ac2b3062a0a5a751c0711bf614640484ea1806e040c56f4e9f8ac611420e8c19b03a201f2230c461052538161a9835b1c0a09e274ec01304f917fe0e684d4810318242ff407f810201fc26a4e8b81763a2a74dc39507f905ee0a4817a9d33142c16785e189ce1352114c2090452178411c4e978b06207274ac4e7059e1eb4749c1c3016631ba16dc2c705b53a4666385249b7716dc1028dba9d1f153c2ab85a28d430e9c2bf86a107493a1621d84390aba15541d281db85660a4a037c06f01923a120e9c1db0992074a746c3f507ee233a32bc6b10ce61122135c5570a9e167a134ccf50cae0f0206fc27904d209ac19140dd81be0372745c2ed0111398605d8e609d130c6c05a80929d0f047c1ee4e8598fa03b2741c11f0c6138060908e008a270584289846694c3298409f4e81857a09f273fc2b705290e6e1cd81509cfb0bcc0444e7b8242167416183d89cf302dc044426984d20ac413c4e7785760f522e9c58307f2174a73ac10102f203b41188e738c3a17c2036c06d01360232738c48909ca14ca737c071015e0222390c7250e4201aa736c5150ba139ae15f842507b5001e003800f00d539a615f80bf06bd01de349867908bd01d603a807709a9380e15f811507320f5231ac2bd1c0507f627481fc8c6300b405b806a84eb0a74133828704ea18c431a45d38a2a174a6adc3f91ab507262728afe8387070c0e484d4873f105c0a240f580c6018413e801f02a1036e1cf80db01e9397e08d80e6990b018c64245e38152178a545c387151517b604e85ec95972a6c2048a988cb3))) (q (q (ReplayFast.packedGroup 6 0x3e7e0c08c689f3b10dc21c806300c2126a7cdc51f15e13e66161849a9f2f0afc1b24a0f8582391a4cfc99f01c6283a7cac4c1099214ca7c9c3f50b9d0d8e2b383629a330afc68c4f9189b6336222fccfd19a6117a2cdcbfd18c2102462d43978b360e5a06fc2bd01bd26de4db85b698af124c24a806a972b317462b830717293e3e28a82cf06593e3602880551d6a0f727c5c05500a20f5267cc50b008600f41678cf89d9314047644f898a1e16042364efb89063bea7c3c5b91f0b184c10a4d319a62169a7c1c1e903592eb61398bac9eb315b42bc88fc8d5b0b2c34386ad197d329e1278d08837f13fc0df4bad81c62eb2257c36f1eb2329c12086bb095e180a769c36f1da53e061598294825b093c0964f7f840e373a7bec1dd03a532fe2ba8cbe922315dc4884f7b86da1a5230fc61f047d0b8e2a0853b0a8631ca16ec2e3094e0b72723c439086e1272644c2471c8d06fe1228d1f02aa32240df4f7989b63ae2684c1931a1108de0c58236997f13f465f4cc58ade33127bbc0e30429342628b8d0899e701cc010432b9bb6223a144c8a70422223a10cc38b19e60a2410c832b01d91a1621986849eeb084444e4f73915208444484cff8ad633fa16dc4e105b634b279ec5b11e793dc61f58c62951f2a3c6964d8d86a60fba610cc210882300a327c56b1b190de61da82731ace193c1bc4a8f951e359a791c49919cd0d8e69e83631e450eee1dd8f369edf049432d42db9c4a0b6a7b6c3ef084d3bd60c78ef48d0b09cc27086849bf316b428082c71bf11a1619886849ed711c44934f698ae23662702c24b1c093d9e27a85c49e5303041b04cbb8ae632ea355c6ab0b7138e62888e388d6f140c0c782490d6e16e2757c03b0072117a6c2cd851acd353e28b85cc946715a426d84751c7d194626d865108b91a3e757868e93c711d42388a329393278c6a789c8889f158c284857b089d3c261918d53856a0a52686c4e30a7a35846a9444f89ca12247388d23089e14c468685a08c170b243054f0788160a0c7834ef389123b6e0fd85369d93159c2df4b919a7a038c1b68b908d2708143494ead89b63cfc6474e9781ee03cc2bf8e169d1b045c0724e41859e0d1417c46818d020c226f9c36f03f111162228da9951e350a47ac4e711e935de21b8f289a933a3478440f180a203c265ec5711d59117e2b7845e98db139c6bb4abd89ce14ca54ec4e105b5244610489111a3d28b61fa8cbc942b0afc1af498586da372c2db84a5094e1a5432e8c6c88cf160423342d186a60bfc17d8e0905a23a0472048f586a614d2307c245088512ce32e86630d2a342c259823e842308441b5836d153a23ca108ca9d0ada161c1048211130a23d41e983bb163a183a508c353133714247624985842215b4104860f096610d425285b70d5e1aa43258c83164a26141da8b1d08423bcc55e49858422352454e856d041228b46f982431a1e2842307c5b10d2a36a2108ca9d0b0e3a5c7648e97086a352454e856d164a08441da8b1d0826172c307899a842316c44c2821114293b2647a83d307762c7274bc2090b6215b4349869f1d2e3b2411688829d2f2a7447f4da98d5e16e26abc36d06d6285a614c24510d90b6e13982da88ff11fc2294685858e1a1216dc33105b52a766a48583153a355c40e824f1851355e54e8d491b5223d41dd89091852093c2e9890d11a216e419b8d569a03340468f4da9953a35242c183f51b5230a648685b90d52320c68f8864953b35242c1856d04122a7474b881c953b15b410485b11db623d40928a2d07d604ac4978a9d18513b6e6a483f50b0615b410485cf1d2f090c76d4d4999023524487460f8ada08b474b860f0b213d9627b83370a4135262b68209145a32042b685b10422267a516c12506da16c42dc86af0d5228b434a4c2986da30a434a869f0cba352469e846f08ea23746ed89289a3f082468f4f6387ea38aa11cc18f04713d5e2c28f56832b06540ae4ca798ea335c6534f61866e14927afc33b09ba1492771c4f50a41320677182470ada0824640890c9ba3142c6e84f5d848e3812729c1031ca50ce619c830a9def138c77b4f5b86a63b12758c4c7060132060928c811d613b6e09285b106da3b6a758c241095e12d47584eb385963aca56fc2af15bd3d6668586c30c4e19841b78603095a0f927a8c3531ea13d5e14783ae99e3142c6784f5589d22b62771c56d19753ab628086029d2f082474b4cbb8412091c75685b719763b8a7a9c19303ad3d4627386829d4b10ac752842c9e9f0d4c29b4691886a1a441844f4d8a1a3b127a5c35308593cde47a889286eb199421983749dc73ab475d44ab86da12aa65dc6a9095e320c65d48f5920623d412188ab041208ec48b4edb9db63b8c79b4f49831e373a7a3c4df1b9d0dd61ba86949e2304944814e97845a286a6fac50b1d29378627485329b9f187c11c44ab9bea12942558eba88d3143c2c084689b2f136c7854d078a2e341a516c4b119d63b1a50fc22d040a286a4ddc11d028926de6f086ae922305543118617044d23d644989171e2222ac47a89b7041216c4481891306da136c2db86af0d5236fc6758d97122123d61228209136e16c464a89031a1e3a5c1b688f507fa219c48881f31b7e1d6432e8d55118126de50f89bb136e373c4de4a1f8ada091c5168a1f0b720db410485b10d5e) (ReplayFast.packedGroup 6 0x312c16c8c5e856711d441542ad841e2a420e2c4330d29016602c8c9f03890a665f88bf5173d0a2e2b18da6838b20040c9877901c600bc0168031006607a45d781ad09da13bc0e2883884f716a45fd41c584e61f2202cc1c500b2015c02d805d049e343c6518d0884eb1e4c10887b684cf093c2e941c58f32200442882110f7105666c28c8e8093009401a8e4e808f056402482b302b202646e2804904fe0714133807902b2011c0d28aeb162e2c1404f8fa114ba39bc16b827506ee395c53a427580f209d41828dfa84cf01245078046809305641308048834301e41378a7880930684023855d0abe020c024812b01c1068672b81588107267452b80a115cd0126016843d08762aa2023ca51014a011c133804904fe07140d08ae514fe0294574838701ca2aac04c8173014a026c52b809900f209bc5358ae3026e020c5498275060a35d20d0c04904ce09fc0e280e500f209bc21b843902ce0684556826314fa2ad455d8b1315620e1c50c8639154d0686024826701ca0a2c556855502ce15342d2827f038a068458f8437087226fc4e089b304f62662145caad150e0a2c546821f15b90a2e556825b132d09fe2aa855d04fe0eaa024c04914a1099e02380991b8a05660728abe808f294407280470092109420f8ab68093029c58a404794a2029c2aa855d008e0eac1d483f303b62c52023ca5101ca0a64156804902b2011c53e84231509056655a8423162d012603c826f099612ec1808423157d011e20380a501360394023804900f210dc21c82b314aa2aac558816702b2099c1c38b13051627b450c863304e619541de42b388462c9a156ca51014e03945598b0f082e2c4214cca510136029c21c843b038a0a6452d8321162109fe1598d6882e7045c0a240e582e6028c072809d146e05645218e5d02ce293c13f8a4708b201e40d08a41088210dc21c891a84ff0c640ed427b80f209bc5648459155d076e21c843b03b505ce0d280e482cf0b047d1416184ce0a1a072c0a915e101e65818d93160610dc21d8e8100f1034656781a302cd01e603c81610c722c040b3407982c22c0c593839f086e10ec03c80d116c204645108a4a81a301e45818b27086e10ec539827f05e62c24525407980f22c0c21b843b01a209fc5818b2704f60e7c20482f302722922068c39f00f210240b08b03164e09ec21b843b1cb62d8408c8a99026a292203ccb03086e10ec7d38b03164e09ec1cf8173164e2c0c13d82ad02c2034457b833f07860e7c086822b1322278c4048a51009618b409a807914de32a454b407984f601e408c80e5154501e61828a7114ce0d04183851f14a601e453549e39f362c0a4c8cb27160610dc21d8b0916c2294219fc3c3073e04341158b0304f610dc21d8b6304fe019c1798e5d1012012c316833f149204d409c8a98901300a40128ad487872c0454541738132264472e80711cf903460b980d1149d05ce5818f9b164d05865818b27086e10ec0b089e302e62d84527417396062c9c0b089e30aaa15342d2839f150209ec1568437087609fc07c82d705e6291c5258a49148a00ec2c58409015605cc6438a39004e0f0a0b9ca470076292c2aa855d075628ec1c3880904d105860b0817702f205cc57081a1158d05860b28439087a2bec0b5816115b5278e4f180d1873e2c0c09c813514ee034455049e3873e2c0c4f18139026a29b40688a9493c72b2c1cf85550a9a16945408b03164e09ec1568b0913c629cc5b180671443039409a8a9a93c70e7c0518025160610dc2c5813501f209ec21b843b16c609fc03382d715320f0c01d8a83190e29ba1e1c4370872012c1e1862d06820cfc28e89e3144a3c2c51a49e393c611c47858a20953329c40728a98961304e41cf4acb873e2c0c593827b159604e472d4af79f3e2c0a565c39f16062c9c13d8b6300ce039409a8aca95eb0d5c7ce4ad5948218e45224ad1953e04cc53a4a8b807600e456a4a81821a042c57b4991815626424cccb1b15162c224cbcad115022bd24c6c439131a26645c58479132d3ea60648e529f4f0b5c13f4fa5882e2caa4ccc439133226327d1c437087214bc6a84fa1962e0e1c542437f86d60dfa7cdc43708762d82597cb2f1f362c527c0c55509863e027cfc43701f13e0612b85cc873f0e7c5954b0796220c1c583417d807e035c0be4dc5823e05121cfcb03157e2d8c0318067073e2c9a679c0b7028903460688b6300ce039a634c03f00860eaa554c03d1b89283e17783ec838b10e421d8f8082fb10f421d802d19e505660be81c518d1000e0ac845900060a2a0fbc4c3097607dc5078f9f0a65283e55484bb15b21a0c0c08a0e955315542a68b0115512e2e239847112592aa655485a0950308945404aad887210f40be8160950f2a1c5564aa9887210f40c08160950f2a1c55444cd8986133412e8b8a96273e8455842ad96260abc1568b0c96272c4c58d427b886e10ec13d4fa19552116455d465789be195c6a14b01887210f47284ac9960211045644ae395c62ba25c5c25303a902f60c58555086e10e42a68d7f017a2e2a534ca691e7f04e409a8a669717130c25d853494f32e2c53c4a919e7e163a534ca9114d12b160b8817515892bf62aa854d0b452b4e0ba80a903cd2abe561844115a52a9e5578aa683ef07b40fb8c6895c729ac1bb8ae2959b2b3457e820f14f1)) (q (ReplayFast.packedGroup 6 0x174145849a812b30fc0de8c1680af008c0ae8d0f0522002c0c681df00ae00b441f8471105d00b60ae802304ea063401640578f8211c43df400582ba001402b805904ea02545c3800900b60164011815d1a1e057c002805704ea025436c802f00622ddc5b68b5f036e083c5be825d1701057602c86d30db21b7c102824305221c6c26d8f490dc900b602b802d006601746e38ec30972131c1818301082a0d92005c27502ba06343ed81b506761f4c011800b05b209d40c6802300160a2e018803300b6017414584ed093e114a16cc27502ba1f5c0c687db00ae017416b836100b6126c3ea847105b106d613a815d0fbe138c36c818d00b21ccc02b805d05ae0d840118005012a002402d830d0f3e081c0c78dcf048606ec0db8d0f03690c360ae82750fbe0c3434585d51acd0c360ae827500b21ccc0c687db09f21f7c271852482bb01640c6815d0e860ccc27b874709c60b1c02b805d04ea0b5c1b08023001200c402d833f1ace1ac4322867106161484141846f061a119c0af874108b2300219fc03318890c3602c8031006611bc220873e82bb0a4438d84dd0b5616dc19984dd0a0a0b1c02b805d031a09d416b83610046001402c80950012016c35886a90c8a19c4292852108de05741868a59050619fc23381b1036b057c5b9415d8666137402c800900b606d40dc867f02ba2b5a11fc4d305f9008e36c833f0d52320c01180590e961ee4103818f047d0cfe011818d1096387442942758046016413a874b0f72063c42986d9040e063442584db0b750ace1228eb8852306343874275831a1c3c38d86d904ea0a4426d82431d7216ac6ad877f0f461e94102857906de3cca148c0590da509d628a85d30e363b0c36c85ab031a1c3c36f86f70dfa3d64102836f1e69013619b82851899002e02c800900160174026418d8caa063413a8291056601643a287b3105e347c69383ac85670814116856d0566016401880330fd61e8439b84e50956114c12287f108de1862159c56d19ba0164018803304220cfc39687a509ca12ac22988af06da11bc348429180461e2c3c987910f321dfc3c484e509563c1410387870f1a15241b68569103a090c639418d84ea063415982910f250ace0c682b304ea008c1df423f8c0a08fa159c0590e51063613a843f00460164016803100b6017410282b30e961d1c39684df09d207ec33d81ad093a063468782431b9d0ace13a802305660efe42987b909be171c75c42b38e360a4626f843f005a00c402d805d09d207ec33d81ad093a063468782431efe1b9213ac74f0caa1db43a982110eb506fe0c781be83bf077c1594271953a18ec69e41e182aa32fa0efc47908e620f2026c50f0b02172c1fa82911b1d008e13a8773004609d423f85030f6e09240c782070b8218343c08214804709d402688470d9a11fc281802f004600cc23181df03c21edc3b98249031e1ae41df82070b82213c306828b106a1fec0718a1b175e2eac138825719262e82344c137179d118e13a877304ea11fc231818f0f6d118e13a804d108e118c145883509b200bc019873b0ed61a242d28441175e083c12e8c348e7709d4026884708c60a2c41a84d908fe140c01880331842148c3db868904921702231c275109e09d4026884708fe1e3c41a873b08c51e3e0268275108e11fc018803309da114c3b9846f1be21e4a3b5c2750ed611fa3c0c0e30ff51dae79187928e77092c3c94727840e31da026c27509d21c9c026884e8e4f09d43db86b98ace11fc13a8c77040e1dca23fc27500b21d1a13ac27500b211fc3968f5d0e5116a62378cc888ff09d423f8e050efd11fe13a84db0b690dd60718edc85e715cc66a42758b5209d423f850306ea0bcc2718ebb0ae61e1a23fc37505e6016439384e909c600b401881fb0e5a06b4103818d1b9d0dd627482f309c60164016803106ea09242db81fb0d5206b46758c83031a1ae439d437580b21cb4125877e85e709d42d482f300b21cdc12487a085e713a402c803100660dd426f87370fd6114c179846f0fe2338c35f8d0506121e1a1bac3751b2a11fa1bac56706e91a562838efa8b5309d43fa437589d201343fb427584ea16a41ba865589d20132255c4e505e511fe02c802d0066378c301872f0a0231b4399437586ea1e421d6c0310066139422982f308de0c2441f42f3806200cc23f427584ea0bcc6e0881919021e9213ac57300b21d0c40b82750ed50bce02d8059001205743e2804d09ae0eb41b685b70d5212646738727040a0bca1d6c0590e760eb440942f38ae616b46e5427584960814255405980b200b401882f280b31c6c13a80590caa370434a4779840a071234ac6550e3609d46d287808cab1e2438d80590ae6210466a88168c73175c70e45a9902e36642b9878e8b4b13d4291428b806200cc14543bd8412373a1cfcda30d1509d61cf8275006200cc14587ea873f0e7c6a187fa873f1aa424c80590f0e21043fa8c890f410dd62b38d990f110cfe3f5878b04221eaa13ac33f00b209d43d08c810f0d09d613a833f005a00c41ba8193108207a43d881ad1c3a13bc27686b10f3a3b9c3d5437580b209d419f85670b5a00b40188c81032621040f4878f035a38743a784ed0d621abc103878b0ce60dd219fc8190f2209d43fb8dc100b10bce0c984ef1f0509d63fd8275109d0b66016803316ae) (q (ReplayFast.packedGroup 6 0x824092824085bb1b0450686b30b8a19ac25185b7138908564da8d03134d04ee2b989c28233192430680e3077e38841bd400b8596002c76a84a91a21034e63e806c805b016c0148027005a034c08c8751027616dc357861105be085209dc707004a137c26d87a905ba1eba08cc0d30052009c08c812502763e1c3ae42dd9e563bcc268848905d60b7209dc20704121d3208cc025004e04ec2fb85f50bf2184464186b50d223754336874c81a7009401480270f6a1dc410380d3027617dc308821481a7049440d402d86c2034c1f6802c81a720a43af837d0f4d00b63838361005a04641bf80d3075a36a44224119804a009c2b184ed05c211440d48b33023203aa170c02905c206a460342e1804a00a40158b3f08962d2216ec4ed0ac631fc2288cad194a06a45a58b4108b22d4a016c707004a07ec27482dd06fe134401684891ce232940d4850b16822d4c656845916950b76012802b09c20eb433a86470c7e1abc16e82e11a860cbc79c87dc86ff0dfc3d443ad89c211221bfc8330ec60df66b386130d210d8601480270f861d5432a879a85bf08143be40d381a63894012802b0d1d0b1e2bf83c71a4509de2bd85a284470ae41b042138052009c33d40d389b2111a03bc02500560b1c26e833305bd016e38c87150cae016c383807701a620dc2b1821315f22032109c797044615dc21a87ff06d6084a111c2050eed084e2d5802b004e17943068649042635c41be40d38e0e00ac03c85b31c52327c2bd87030ac6167c2d083b1079e0f1c6d9829701a61bd401382230f9a1cd43c2828502aa2e92111c5750b5610d4015802706d60df432485e504461e0c10287568447009c1428bb080ef088c38180770e3d084e01480270456084c3bb4077891e158c237870709e600ac03c8e29193e09dc03b87310fa21f3433f864d1a0a0c243c14077993e16ac37a86dd0da21bec36b8575050a05541b7820500ed034e0698e5e84ef15ec71485b306fd088e11182770e061224386437f878e0fd41b88c991d2d09de381857b0ac6167c2d083d104661c3426884e50a120eb42984223906e1b3c321884880b71c1c32b871500b61c0c111856f0d92335432187d884471c5432b87030de2088c13b88150cfe19243258ceb0d5e1a9a13bc6390e0d088e24481c880b7195c02d88110d9a1fa202dc7070e2a1b64694805b0f0a1af4325837e80b71c1c38a86d9050a13ec2b78d290d7e341422d846f0d7a191422f86d30ac6009401385250d8e1c3402d82230f761b2c27582771bde31fc5a68bb105da0464626851f184607bc39a42238ca60dac1118f008d8f1c54383828509f615bc69486bf1a0a116c23784e515b21b1c321422384460e3a292c24b0a491b6636987e50ade366440246d3878e15fc691870d0c7318e467e409589ca0fcc1a48aff1a72122c04a8e2d0bad1b3633f8d4b1a790dfe015802706fd195e38c80290056195a35cc3531db51a4601480271e4d111e014802b08e2111a347c33b05b91126014802b089119fe1b68ef08cf7192c3088ef10a8a085232ac2071f0d0b86012802b05c1190e0fd802d0912053c29b85e10c2e08d42d3463b820208740768e73195500160028d18817b001405e462b800a315a227c005089d14e600285388c5300146e84619800a327230bc0051a5518160028e4883df00140f745ff800a2bb20fac00503e9178e002872a8bc3001441045d7800a34522e9c00519c9171e0028cce8b8300145ff4021800a0082035c00500d514960aa85248b7716cc78f4525997e334c65e451982c636cc0c085a681db04040764505824a326a27cc5ab1309134e2d78f7a84eb09d40bd408d823e0232257c571095d12ae2b8868e893b16bc77a405b8666016a23fc111028911ce122891082c30a740b044698b063e4a1d1c24f0745046608c811b0b4d119e28c85fe88c716ac6dd42d189ce0b4222ac5af1b95114e2c28e38867313dc19c443f8b563bda1dfc20714350eb61ac86288747064c683435f800a0b0c0c48d24867f05d42f142d9807a010c16c832507fe1c9419f86eb0dfe1c746868cc319fa16fc38584f10b0a11b219fc2d9008600f416783270a221c9437f870b0de615bc6cc871c861b09cc6214301821a042c2c842d98802010c01e8b950ddd0ab66458e271a590a4670e85d71e590a2e6788759068a139c167850b087610e403c8e7f04de0c9c6368e4d03da398a143c00519e21d640c483450a160b3c3d683231d2a02cc15b8bff0a9a15742aa8e47079a32641d44275994a120c7aa424d873236e2117c11301e603dc1d18e1683bf001464641b58626025c049836506be01ec28685e0811b33a41ed40018bd218bc0468001050d0636083820f045d057e076862b049905762b584f7050a11d422d8643061503be00285570b3e3a3c0c58da0812b00140a08d1480bb199430b856d045a3a8c113846f08d1016e16384f7061501660dd81b91821015e5bd8b75036e2e12019c9191126091c4554031820603ba017c00500d6345c0c485a0805b13942448e9e8047001401f8a88801735847634009848a373a002c00b00461b6402c802f00620a440ae8d0f00ba002402b80050e8e1cbc3a084db005a1d142b48bbb055a3022004c0310066115475e8452800b0174004805b00b2008c0ae8d0f02be0254002405d80460574687818d00b6) (ReplayFast.packedGroup 6 0x30ba040c081027d053e25c84c103a904e65f08bb502662fe205cc14f06f5025e5fe8b55026a2f8a046ce0d1c2102161768222803337b400c81a50172006404285cb0b66146c04b808d19a2155470a829505de0b72046c0970172023400c80850b96146c09c849f0256157a05cc08519ee006428d8097017204e6177835c817302146e385cb19ee00646fd829704862e54256409785aa023604b808504b6174426384b91b8e39a400c811f011a108405c8e6b05f102e612d85cf0ba2108425c85cb0a92371c57781a306be114423c40978a36025c04285cb093e39a4363808c812f021412b8dc68033006410f80850b9635b41e983d90172025c04885150dee35ca05cc0b90032087c1e9841f010a172c1d882f5052e119205cc019043e3c3408f8e6904b1006628d821f0272021405c82dd0b9635b400c82d582561b3a09cc0850b96087c6b680b919a2155428a85b3052a0f6436440198a2a39a414a80b10122006416a8f088173087c09c851b084a021405c85cb052e0ec41ed44658b960f6e5ca83da827302142e5821f0a360f4c1ec849f08ca18d416e81388c6b3a9477e842c88cb021410f83d30a36172c24f8e690d8d109615f8f28817302e46b58cb8839b073463743db91ba236c51988d685bb0afc20f83da827304e4365421f810a087c12a8dc6843f021428d8cf703e2119410f84251b8e094c0f884c9097215ec0d682dd026217e216ececd0c6a0b7210fc4c70972087c17e841f190a3e5a212c4c70972109464286750d7d109621084251c110d7620f835c88cb04ac23246df820a03fc5cc46c788421ba2256c6c7111511961f7843d97c62edc09b8b5487d335445cb41398dea04e4378408582560212090c12107a90bfe2a684650b410bee09c8b44810b37b404242599cd60bea070cd0f0879021637283e90b66146c7c58c8504b20afc7018f9707aa1454167811b05fe021407086d885ff096415f83d50236191c1f586b484b30f4c2bd82ff1cf6171412c8c6a85ff0bfc0d28deb05fe12b41f485b30dbe09942e483fd059e1b66277819f09a90bfe1f483fd07d60b3c17f45c587d61ba22afc6cb0b8a157c09986d889f315dc27c45f98bf21bf459e4071807a385403880e08dfb17e409981391671147e28f8c3e843f12e4758421b844a087c61941c7978a2efc10d8bc28173071c65c402f817200ba37bc0191aa511e623c8c648deb2d145ab851f169d1bc63788ba887b70eb41ed46f19776147c5d943e99bda0fa2374cc5b185a147c63243e987d21b96209841b0d9d0fa61f48deb0d9d1b7e28d8439086e3e6459746d99752147c5dd46d39cb229c235ac6b517f91b3e5db8bfd02662f8a2afc5c50d9604cc5d94059890e01aa02bc05900ae157c60d46cd975204cc5e746cb97e62fb2364cc6f012212fc00c8f08847f130411f46c791ba233446784431145024e6c985c680f701ec04945c78976132c17c455f837a302a070c55f0aba0382199c1d70b8e0ccc469406580d201921ecc06300be0f6224fc2c3093e019603283d88d7f3e5c17e46b5966e2e6c09a8b328d5b29a451f8f3f147204cc51e405980b2015a353cb190c65069e0ce81a709a90ad670d8088852f0ad414b46939962145c79d42ff89de0bfa348c433086a28c203dc01700f6201a1cdc4db1c66387201ac03b007200d45b8433b804e00ac0128b3082970e6c0a5833a8b8f075c4604295864a0ad414a447988f2247c23a891a88f311e47b540778dd201dc37640e181c2171a169c43b1a410a5628a8329064a0b4c14a443d8a2e066219dc43d0ac1029e053809b171d075e19d83371171000e1518002815f00f4057806a80fb066c03e81d68563010c158806a8d1f02a404f8b6a8d1306dc0dd8b588cff02ec1b3467b89ce390233ac11f1ced19b625d84cb05f919ae60781691831195e5bf8307184519563448b448bc30fdc736444b88960d641ad85e103be07fc132464d878e2c2a324cdc319cd001601e8004877703241558fa907760dfa319c4cb09860c9a001c6010c66000a323c11f07a9190e1b68b8c895f0494257463f82662ee231cc1251161184e09288908c1b3b8445b4605840e08244b545dd840e17722fccba1173a04d459a45f79e2222aa2fac0b1016609922eec20513410d2e10285731e250466103836d024a347408c433f82160cfa1a3c34b068e01aa2e2cbcf17b6147c5f345318afe3c3c2cf44fb89f627844de824512b913ee27d89410496268227dc249048e24fa26ec1251999089e2b9822689b315ec6a082530b4512c614e85de895b01a403283d48953129c1f1428b934a08144ba41cd839a0c4c26a4287850e0a2c6fa445f976e37b4630445b84923ada22cc1430282116431583cf084a14e222cc1430282181431583591c95112e1ad835903be169c297826488930554356423d831e092411e43858ad633043328dd708b60e142c6444789fe3c521e0c22d0ada16421d6c0671b5909f626889e484db0af4136827c86ff040c1e087390061085678c821486fb08542e185c50cc2377a1bdc4ed1d3d0d86013810501521772175c573042a19842d6836d07be12b425886030d261aea10ac6c1042a170a170c57d09020b762b185a0842b1b047b38ddd042a15cc44c42158d82171417082dd0d8214042e1866b0ae20852170c6c105bf338c33589c28483))))) (q (q (q (ReplayFast.packedGroup 6 0x23241388920803f00dc00f88ea800f00242d983cd0afe0f2c016850919da139c55e83910a6a12546a683570c56001c008820a805b00dc4758009003f00dc6ad83b110fe23645c889088013021c00484651bda007c01683cb0afe01fc1f883cd02620fc4237859d02322edc61b8061013224e401a894e813309242da8eb709c625da030c96d13a600d61078444805b0f2c2bf807f09d234dc1f883cd13d2275c3fe8a0718f204c431584e102320d344a889f70492063c6fc401f810e0f2c2bf846500fe0aec2748d3707e237b401b802d0a6e3e54299850b142a1fb47178061013202d40d680d502a20cec00f8293006a30b46248bb718ca2e4c5fe8c1502ee0aa408281e480ff0fec2b184d11b3a0b4c76c402d88ca13a469b808707e200246f683cd079600dc23784890576046403f802d01ea041c1a6812712862a3c4ad412784920b8c09389ef19b627f2093c4df151e3ae44bc410789121254237862b104a2a3c3de40f5938e2a3c4ef402d8b3a13a469b8587076216e46168c49176e30dc35886b3005a041c0ba8d050bb203d465d82310c3618240f38ad3015a104207ac46f0dce22bc3158eaf0d2e0264258407f89120aec1f88ded00fe03d208cc4e91a6e14340c98d3303d618aa07ac9f113162eb4515407f92c6122415d83f11bda0ec4212807f1d8a142c08c80f5128a257c198830c8233279c4bf8bad13fd03d60c782490b5a03d467186bb18ea1a6c4bd8685132503d64f98685145d01fe1f88489057637b403f894512762eb44af407f879a149c1d88489084a165c27483fb049201fc1a6862b103e08543e3407f87e215fc6f683cb0fda38bc03f86b4810f119400480f5079a04640438537065e23941d883d8810f139c69b87590912021c3e787ef0fe6140426f8cc48233139c69b898113ae1ff45058207010e15bc7aa8c7712a103d607a846509ce34dc3ac800907f637b41e683cb023214dc7aa8357024e097c11981df000e0044105839707d604ac09c41278afe0ec42d08563065e0f6427d81270276256c4a484df1e16255209dc18f027625944c4823984123d1a09dc0e31d72124426f8a1c824f22bc4b789a113be250407185dd02aa350c35886af1a0a192c3088699070211047bb411981ea119400483cd0762165c04386e70afe049c3b08119101d049e27385b90d6e1aa43598ceb0bb23dbc205832f0d061cf207ac46509ce34dc3ac8009079a03d40438f550762049c49d894b1722255a093c12712d2092411c8d0b0d86338c09d8588824f268c4ed897304960baa07ac3b10fc21dd45c8881e8013117c2328ded079a0f2c2748d3700120fc409384890d2203d44ec880313d618ac2718d67069a07ac35489f91e7a254a07ac3b101ea0962093c4e90a6e3e542998d590a1628543f6812681eb13a469b846f0912167413981eb04f203d44be8a8f132903d607180f5174d07ae274850d03d61a0a13cc947151e258207ac0f5048606ec2fa8b5c826313a41e585371f2a14cc2858a150fda38bc093c0610d6a06b4098827909a2049c0a8427389121254237862b10762a3c3e54259939625d46b380e30d5e192c1c0826f04e609f2004c3b107960f34232800908bd03d675c84df12450026274857f001227644018983010e14dc56c835712a6077c03582591412137c15989ae80131d64274857f01ea11e4043853715b20d5c0ef806b04b20a2c24f8995127a25ac26f818f0011127e24f89b9172226a224fc49f12b22e444a6449f81c60acc12284df0922288a23cc7e30ef62e4441140f58eb225d44e78b9113b9021e27484890c560d5c0438ec50606132407a81ac88bf0ec44cf845e88cb119401b8ded08f2127c25689d4893f1314260849e898b25c4260c0e307d62eda256ccbb1359127e65d896689233bac1b6882688bf0fac22f4479806e24ba232c03712611146462833111b110964e489da87b7122474e862a87b31aac20541c39a7e070a146cb9317922f8c2f68bfc80430a3401043d391a22374466888b09f2235a17dc2fb17950ebe26d8e911c3900de01b81a504c20fac6f68f0c86bf13d4279892a86bb2e240db81bb16f10cf632a8ba8806f0fac01b42fb8c7e2f9216ac2fb17510a5e2e98ee481fb03f400085ee82c31c8c7578708806f2c9c01b829702c20b0c7434161852e00dc0b08eaa852f1ba401b82bf07ba047c0b0c11b05a900de01b81610b3a09941e68145016e0a5a0b0c1610b8900de12b825302c20f342bf83830b8a165c5fe8b29186e0a5462d8c2d1bda395436f8175176e2f24013803701fa17bc2f58cf50bf60cf409f4319922a3cdc47242ff8aaa0bfa18bc5af1e050a2e302828a805b161c016418d89b63d920b8c1710319023605b808c843f1a9c10f42f9822e33ca05cc491017108662a2821885cb064c7c14161964e05841cc8c6282c30be42bf83cd1ab2058418d8319075e156c6f68e151e19058617c83cb07060c1428d8b29179237b45db80d301fa298c33f82e50bde312436c862f062e058462a42f98a360f2c70582979bda0a5a17ac51f18710b7609a8a4c852f04ac21e4295815202ac612425b898a133c19642598ac612442d040d396aa2edc5c98bc901a603f2111cc1d1782087460c421f8996130c19440c7976e30dc6168bc918762f8c60380c7041e18ea0eac5550aa61b620d1cc5d18ce) (ReplayFast.packedGroup 6 0x15542a685a300e60234031804f017e02f46a2408d810615542a689bb0b4501ce0398b23086e15542a6859f0872168c046876f1afe062c0b3807301060fc43ac8af501a90236046808300f209bc26584bb05fa0fc2046c1a100e6020c2aa855d087210ec507817d0752023473f8d44811b15742aa817d07522ae426184cb0646181c6fd808d13f5068604183eb057501ce039818504360aec0be827f036e1dbc03c826f086e15542a6859f0872168c6bf867b09b2020c2014073830a086c15d807904de01cc26582b50aaa130c2a6859f03fa3e720c2c08307d505be12985cc823b2b1457040d59d0a076c01186070a9a15542d181df03421f9a046cb0714bd020e595854d164e155420985a314ca153459385550826168c12e854d164e155420985a3086e167c21c84c3082a12ec29a8d7f0ece0f0c14d808d0256102408e8b01030a094c2668e65010605a455f80790056399c06a81e282d305bc0b48ac2823b023409582a9082615542a6859f0b46062c12e85fe811b01e413785550a9a105c20d841d1a8a168c2e3818b023a0ccc05b808d1cf239bc2e08633153e2c3c58b8a75160a29741bb830713ea04944e64333882e04ac72b8a9f149a04dc53a432780aa013c1b34321801e0144073428b91b60c844454225834a086a052c44d0149075e284828a82c7075c0b141c7838e087411243219146320446f431f87962fda17bc899185222c20b5c16b0cd50b9e44d83b7111d0a4e149856d0ae624d2149c89b0ace227a10dc831156d065e6da83268267005c0068015032e18a207acc1304362f1206ac0f502660352146c2ef0fd90a2e29b85f30a69058e199891280bf058c130805e806f00dc00c416380be06940b1424b98da0b3c657808683ab21b44928473116106ae0958096818f37f41fe405f80be031c09583eb0879017e0d5805f01d506ae063817302c704ac1ed40c7818e097c0ea812b0515031e06385b3035636c47c082571c2a343c0708163049506ae0ea80c70b6604ac13285c903560fb436741ab833e06ac0d4812b0d9e0bbc17b853507c9075653281ab05f2031c09582650b9207541f6829307da0be42d9812b164e2f8c03a85f70176166a0eac19f03520fac17c85b3164e37b417382f117fa30b41dd8c3718c20e4462d40c783aa02dc23f89bb05f204ac12b81a907d6031a0eac12b05160ffc1ae8c87080204ac1468e6f1c1e0c8418f81d51bda0eaa146c383060a0fac146440994d62aac0998a9287230aac2048701067d092e1f58057020d092608381190496092444340ef8afe0e9c1c883a9008614c40774225844a303a09acbef17a204d45a343e78d4217042d343e59aee2b344c64149889a05221f1ca7b154a04cc56043db87d6025a1aec54f0ab6155c2ae8eec837b0d7460e8c0d037a2dfa1ecc3c717d10f4e15082a718810f2e5ef813516a10eee0158029180903c62bf80f0872f08742c58e74872b067c0d584d4804301fc0108324872315242a783a88293064c0a481ac83a70aac14f8c4e8293374c0a481d2871f0f341e5806a80b3121402c438b88120eea078c0eb01d237b4078419d833a0bda1c2c4751c3a331c0c64339867216fa1a8c36f08a90bae1b78207024a0bac5b7430d8ae20c321a6c6b30b6e12942a343458a1a23d219cc57313610cd633086c11d910c465018c8113550c362b3857313650b8e64385f88323150429d85430619022e14284fd0aea10d41b782cb05c6197c32e86451a0a194c188830b06721a941c5838f0a3a0cd423b8ea1093a0c5c2f38191011500b6219802c8677335c6f9405d840a0172198c12509520cc210bceef042e0e12198c5b70d5233ac09283e307c212d42a2861e861b0bac1f242f58af2118a175c5b109650b8e0928ed285bb15f42b18e2285b7362435e42d385c6336a164ce3d0b710aee5688ab685532adc16e8a9e852737b4367428b87d61b3a144ccb517d909f612584aa84f30afc323409b85ea3072037c09b00dd05ae0b58175181909ce0fd8de084e301e4137866c84b3019c02f836483af075c2284107820e21ba118c48d091601aa10ac3130a5a14a4749420f8b3216542b0420b843a03b2101c2c10cfd07ae0868bc683cf31845e4838718a903f61c380fc83cb06d449841b7817637fa0dac899048e22c209dc8e1051223f209cc35706a201aa098c3451d323b5c264819d1c3d049e24983da823324d445b889f042223c2083c86110b2084442d4105897e131c29a40878a160d14043875881032b4c054808081eb03d40db81bb16c903d65b381b9179903563448ba303722d6a05ac0b5036902962868f408147028c5f580a51675028e05480a31685026616182bf0a6d001e00383eb164d021e749832680ff00f40218324803f315470c8c14800f01fc2bf801f103a0954003401f803e01fe03f81fb000d01fe01b83cb079a001c03f871303dd01fe497807f0b721aa424c88b1121221b4124837c80ff21340fa400b840e002a030ccc319f900b66a184df093a1ac2004cc7b0b71001e2bf83cb076200242d98d5b000e007c2848ced103a39c41c8839504ae1a546f6812b005a01fc29b853508de353426b820300c2229445d88e305921412030c06107a622fc48282db120501fe1f387ed0d6900b6477842512d200b2030cda51172230c01ac4df1e1500b648b83d3121a)) (q (ReplayFast.packedGroup 6 0xbbc6b685cb025603ec2c182e306e103ee2e58169029503c6016841501aa172c75a81f1097213241f78355069e0bbc0ef82770b4e158c1f4849a81cb00b41a183ee81ab039406a890c81cb00b46c6802d082a035407283ef05de070c078812b0bf1039606a802d07de0d541a7890f01f6077c2d3846f12120cbc072421f886a063c34040d5805a105406a812b026706845f2402b805604ca10dc02b0729083e015820e842b00ac10a4131805604c20d3c02b034d01d60158074839b00ac0e6407d805601f210cc02b045d02d601580b4842f00ac2dd41fd80563a5a0fcc02b08cd07de0158cfa83c700ac76041d1805607420edc02b1c2d06760158e14826b00ac17841218056135206ac02d082a0cbc1f7834306a60bbc06a812b0bf22994090831f026a16e400486b111b62364338858b09b63b8a090c12b0bf2321c1ec85a708de0484072c4f50735035601684150c1a3722043c02b09ce101406a82cf1d32142c3ac80870d46067407c823e81ab00ac27384050496142c0ce8758805b0354016890d11c603940becf7312150396471842f07ea327c44888a911e6183c43240d5805a10bc1fb83f501aa237447788ff1a7a197c32e86631a0a194c685889d01ca24a42c08d0f1922090c43888b5031e0902072c28503c2193c4388c9f12650356016842f07ea0fdc072899b027605f40b4824f1a1e035469e81cf8cc21acc2dc4169827605f41b7816309b632dc0b4417d86de16bc46688ed114a223416581f90ad6049410481911b0d039664f80e502d23c2c26d899b02c505a646788a31116183c42f416385ee02f2072c8a5111a36dc43040d582c6236201ac88d01ca23a2016c02d121a00d4016816901aa10bc1f9893302fa0cd446e417d91de34f446e4035805a243406a864d005a05a4477888311ba0db4280817c805b00b401a81c392163dcc471403581aa05a40168035085e0fcc2ed8cfd0386159c7648d991199070e46d89271b221a8c48f403581aa05a40168035085d06de45188db119a0844445403587e600d435d85d51af238744754035806a136c6778cd911b500d64968ec911b100b60b480d507de28a432681b509ce0b1c7a88e45001621ec45488650cfa241a005c02d006a049464b823d10be002c42b4035914600d4456402d919a2294473802d10c106d60da890905e622420dac1b511b22264475887f1a7a15cc1b682050cc20d320dac4db19b223346e0888a831713d4664416982d224da0c2c4e71c8905a648780d5085e0fcc1f788f111be34f432f86611a0a1acc0b48e1d126105a67a88ec503f621cc2838537125611bc184889e81ab0fbc0b480d481f7060c484890b11c623cc70e86af0c960dd443d40d5885e03ec0c2890d085e03ec0c2818b125e3d4406a81a1824a22d206ac8710a0603520c5c4f5126623bc47f8cef076a0db466686bd1e4a2fda0c2c405030606147958908830b3874354849919de3cb45094183861a36646cd88e081f724dc4878407085e101407d8f2b126103ee18282d70e3e1c8c07d8935120223c462c8bf70ad63ab46bc80ab08f611f434f83011d9505a601583ef085e10140b484e707f61d642858e45033a092a0bec34b113905a60b4890d126e05f427a892e82fb22d447f889d024a091c255416982d2059c0f280bc82cf059c26d836f02fa18346b083e082fb13d40b7cf6909ba22920b4c90909b605a427a8e1d0d521264796833882d328144c38a171372355c07185b7040a0bd435789b71e0210cc1158a2705ba288a0b3c901111e15cc6cc88e082c7235c46d88cf01ca222a0a5c8f31122241c48480e5121504860da80bc823b0aac19f411b914222fc4448db710b903ee49a88f1076a240203cc079126d039670e86af0cca16ac2798475042e194206ac90d11fe227413e887081a332e401580b3038502fe2798f2e817b23ec44c892f11d6110c45840839166091c44d407991ba23fc438889d0a4a24a2039c02b0b3208ba038c07f052d012e22c844a808f14fc10c402b964e0fac0158415165500ae05f8fa5005609c41f7402b8056011c2618437097610e40d28535092e2cbc4968a65163d00ae1f781a505ae01c40398407008e01e413784c3086e12ec21c8535092e2cbc4968b1f017a2c04068802b007220b45578ada8057011c21c8437098612ec29a8497165e020c03c802b009618b41a08b14800f0f1c00340bf88262caa05ec07904de15542ae8559086e15340c1814a81270e8407b408381ca2acc0568aaa80e701e415282a7161901c6733898e808f01cc0238083000e09e426180470976098429a804700e6020c2aa8437087215346d8825f1f321682023c04700e6046c03882bf0106023600383d4808f01cc0418071057e001c0c28121043606a41128aeb00f210e421d8d53160a0a741ea81151506011c07d807900560bfc28d81f7011a177a038c0bf165601cc0418007017a15542a680930b4201cc041812b00e2087c06a40718ab238d403840d58aaa130c0b7840281272cac0398083000e01cc049811b0586020c1ea40bf9bda01ca049c093017b04ac356409380e62c64041855d017e0e6434680bd07d6024a05fc0730106155426183fd07fe087c2e68e65039e329a05ec0730586020c2aa84c3097615345778e6f005e087c29a8f9d1bfe058c369408d82d20472039cafd14ca) (q (ReplayFast.packedGroup 6 0x3b436a8de919cd02662ea85b8810f026408a805f010d0266284871d1a82090c04c82550daa1b8c3738e71031e08247a38704822b021c7c48043001e00341fa83f702521c2c37c86ef0dce1bfc142812517ad02ce371870b0df21bbc36a84490dfd021e0438043007a34ec64a82430a121c7437786e70132095436a88f505a61baa043cf8d03223ad47c4851b008600f437c802b0e161c5c1db8c510dde02cc04386fe820b03fc0f540fd9e5a05f2076c19303da143469940df808600fc0f3407f87e601fa06bc3f90ddd03161fb807e816b010c01e819707f902ce3898cf90dd502662848f89007a014c0f9824f0331023e107823680eb13dc7b0406b8aee111a019c8d11172233432188d4800b16142888ce11bb611b40c082c3000a0f24047834700d634ec19180b30209001603a8f57022a376c75585111bb633840c080751eae04542cb8099000a096c01940998646133c0fe40759bb601d40038eaa80eb0e4c03a8dcd07ad01d63b480751b3e0f5a03ac55b0a9e376c670851109420eb416784eb065a04840e58074811f376c1618ce103021614288846d078e35cc1e48dd9068e01ac191832501be12fc047845302f6153c22b4087876e355432e8ceb0ca6199c7838df680df34042dc406d807a010c03f8f8f064d01260ba81790a4500ce0ed839d1b7100ae18c8893122e22ac01582090476240a015c8ab112600cc1228c9f10cd00760158bed01322f040368c2b0206021c05a8ba9022e0be40b98d59168a02c46138b7f0556097c12b8c19183a088c74680e7179e0074061806f01da0e5c18286570bde30c4230816b009102d60158bed01322f04062825f04ae306460e8223041617c430e8171180606a45a28137016901b60158bed01322f04043811f01fa30646ac8145184e02c405b8b7f168a37b45d480c504ae307410585ef0bd201b406b8c2e81fb00ac12f8bec81af021c1828e9b0cad00ae01580b582562f3a015c02b1856048c6f686cc805704f4015812b051100ae6168c2f0762021c579812b179e1b3402f802b016a309a015ce61005600541608d7d0b4d02d65798c87178230bc043838b07060e1c1ff83fd1846145418e821a811b02341ee40af821a2b7a055c31b01690266043847f190e02ac05b833c810f30b407e8087178200fc1d8809901a902ae06b8daa810f30b40438c27082a30ba043c0af0156021c616832101a902be0578c2c8157021c5f682d5185a02ac07ecc2b015f104c61740ab9752021c5f680ab185a2bcc1d882ab033a03545bf80431846195c07e4099882e30ba043cc2f082e30b2015ce610ff20a34274802a80eb1444670812119be0652025c143028201aa009c3c70afe004c57c854f18d2169c025853706b20d6c0ef404b80960f1c00985a7030e15fc57c854f18d208d406a8617045d012e1e380130b4e098c1e380130a6e1074043402f824a22ba009c3c700263d8c00583fb08b200b41ad852f0a56149c025825100ea07347a9827505c9004e00582c708de1bac37986ff055a1c12005c24100261ae41a983fb005e15fc2c9807900161014217400b8016116203cc2cf0a16069c3ac400b8d720904017857f09120d4c0c28cf91e9a002c11e402f805e0d4c016807900261ae41a98185016e026420b83f3015e3b3c7ad40af891232b4093826d02221a3204cc079005e021e0c8845880f300bc1a9807904820fec043842f00260ba435c814107f6067404c8493092a1224318871d1e9a002e392800b0dfd01e61fd813106a600bc2138241080900be00986b9092a124c1e88597078e09041a98185015e3a0c01788f50eb214342028f4b00ca01e2057c24100261ae424a849307a202bc1e3835319f2101437780431729004e11f824908b21ae4244835300263a041818ec484930d4c01642418af6142440e825511e908fe35c848905a210846f6841302560bea016c02d086108f6405874910aa1f8442185250f2908be2d38263086108961fa81a282cf249c10888e88053009c014871902ce1b5a0fcc3c707ea10aa0edc1db1a5d07d64458385112d078e6ad83f703c507962d485a683c700640d141b5878e00620d1c0d5085503ee20b80fa832300fc68d418381aa10a20beccfd124905a619b865882cf38741038f8480030284183800082c70f141e485d68233035420f806507920f142eb853907de3d441288e0104c903ee20980d48133142c194406580ca035420980bd0132060c0be80fa8133046400c8d6d02c5019605e80d50826107c0b38065023214242e585d104aa02620b3c0d5082602f42de81670492094461e41679ea20fba0a5c4d708de38fa04cc09903ad02f606a83d1079e07d40a580d5078e104c0b38dc70032090c05e416787de052c06a841f082613bc6f6816704860794132859d0345059e09583c702ce02f42af859d04ca09441f181f882cf16ac05e81b502b7059c487414b81aa104c20f83cf07a2175c29c859d04ca3ad41f78f5104a101c61b9815b00e104ce0f183131a25046e0c783bc81f70c444e840f19142222410888c681cb22d44998f7511dd035606a802d082a04ac099890c81ab0394016841501aa35b407880fb1ec632541a9824302d2052c08d82cb117a229c43181250322336a0b4c8d1117e22a416988648237358c08d414b9172228c42f84e31abd03ee20a83ef069e) (ReplayFast.packedGroup 6 0x13c1d8846f006200ca022c001078e15fc05f81410286097c6a380ef00a6169c15b80f3090e3602018c001006211a41218d6f1ec604ac5f280930162136c022812500ab3c2c4524045812622a44328eb710f500c6000812b17ca18340658009012500966ae8de508610006095805507ea0fcc04a8383080e2f8c0488b931792033c06480250062106c0008c61008a1bec38f86ed1f520d8c1bf40318706025402a8bc917c603240488b93080e2ff404e8d8b01fe2982000cbe301920e0c203841d083602dc62d8c6101420aac01881031ca617bc06e800102ca31540748f1702820ac2012c09517c6032404880cf012e10f45aa841d083600940538c5b18c209841558103003a03740ba8a65186d015604a80fb0222098400e841d07420e641c184070286037c2c3825f18b6169c056805518c230dc04881d300b605d408780cf04d1037e04a80fb07ea107408883a107e603cc62d80151e4231545c98307051501c606f8ce1051e0fcc03840cb921a243c4548cbb112101ae27f818f035e16ac44c82f70e1a1c4443f820902aa15dc34d822903aa06fc3128623020205d46598d051b7e0704184806b0196027c1c482a301b9048e2d684991b5e1792090c121113101f610a8d5d00fa3a22090c8b1042223aa08dc29319a904664998e1d0d5233ac499890b066222ca08bc0db113101f6286807c821730ec0dd8b92817f0f1c00640b387e60a3c05f8f1d074e384c059408f8226023a07dcc870d9d03de3088a1e80fb066c03e81d103b103d60de80db10b103160b388ae80c323a447788bb11e20184471406784c214da020c04d002608d41198067008239ec0164067846a0104062405180ca10b2027c141028609840288536808f166c218802a80230f4c623829d18a5002e00582571a81002e0058011113a22244468da51121004628481fb193e011c6a08243001600442378de08023004443088e7114a23bc0c782388023004449088c9116a21c4696866f1a3d004600888c310d222b4271811a80232a3c26f885d02362282005c1fb0a12139c29a8357157a124c008857b092a013c69b800b07f633b43ac812b07d60ff41e68e8f00ce035435a40eb8a1209ca002c0051c61039e20f80ea80a7014c1f3408182160202071c0e31245036e0e380f481b30f3c24785a6818703cc07b837301b2085a048c09116520672048cbe3012e095c04840b18c722422048cc3b087a025c08b80b1190e039c5e480150186097c0488c37035e0874080861302bd03062bf80070b45024e0d0890c80030a7c000408f843215442a480db02fe360c049808f0036144a011c18705720304011408d823e106c04640ed82ee2802075c42300d903a66f68e570059038e45b88f1024a221410380e30d52350c49b40e399d6320c7748f4481bf0fcc05f8e3081af108403240d5833e04d2033cc871bda03ac07483ab00ce3602069c53d07bd03360328430818b013429b8431040207fc01040bf87e600161478004817b038c1c0400d801a068a025c00d009502d600681e2816700340c14095801a03ea044c00d0449021e006811880ff00340b14065801a0192036c00d01a9016600680bc80ab003402c4053801a0e3a028c00d0461013e0068138809b003422c4049801a0252023c00d089d010e00686188083003430b403f801a18c201ec00d03dd008600685e2802300340ef400f913a004444783f9001d004600780111136136c2db86b30bb21aa467586af0cca194c2b5830507ee00ac4488cff076e0d443438b6f08ea11ec2068591019a0b3418080468023327c42c84db0a2a3b0c44382431d7221d2007c89d0b561b7437085150b96225c00781f11135003e26d85b70d5e199435886711a0a10d427984750ca228cc2b48ed11dde003c0248521021e0b1475384b70c0206c40a38156801f13cc23a80bf1c6e1482006c03d0086010400683250dde003402080ec801b003c01580211f121c2c00686ef0a2a0042006c00d0df2021c389804100860132010c00d001e0ffa008c011001e003402080b507d90046006800f010e1c4c37c804105b2006406f400f801a01040438051009e014c02a800f0e261b1437c87211f12031438586ff0dde022c373400f8de6003437c86ff1ed21c72006c087008600fc0068713001e01b41d3400f8eca0034190800f0dde0104021803d0dca2e52007c00d008201fa006c04105b2003c006812f0082021c389802b0dfe1b9c37981250022035c19b83eb17b10046020800f001a004401e802103221bbc1d8816880db1c7426d8051009e014c02a83f507e61c8437f8cd90ddd0106044871d00da0104028804f00a6015437f80b307ea0fcc3908f910ddd02ce006800f02521bfc02080890832105437c8121024a1b9a044c71d00da0144029804f00aa02cc39084f50082003401e803f0dfe3e44377834301121bac305832107de034a059c1231c763e240918e6d1ad602ca036c0870e2501060438713010e013c02a836500da048c1978051008200f4029871d0e421b9c26d84f50b6a0ebc7be86d480db021c03683f90e261c7437386ff0df2136c6b08b8282471b6c37380870e26090c028804f00a6015438e84db1d721b54127872119761b8a090c043007e2f745ea8387177904560fd805681db010c01e8b94810f021c028804f00a6015439086e30e3a)))) (q (q (ReplayFast.packedGroup 6 0xc42b38d9b18c6366400088e0803b101c28d81fb009a007402c8bfd0082020461b4013926a004c47e80311ed223b2009c013121624d400f80e7010e013c48f84df1a86336435480710932008c67e8926806300c44868039007a01c401f88e11e8601ec478403f806200e4486890b11e6359c35785ab0ad60ed41b5803f041a21ea01fcb2501ae2c7201ec0311216243401c88e311e605641bc846f03922412018c039121a242c01883490046359c47189070d6219cc0248d7b120900c648680391216359c354849900e23d8c48785670a02180c1218f63121e01c42808d670d620b5c1f78b29006207ec592801d087e06cc09988648073243445f80391e5600f4485890f0ace0d4c038803f010e10c41d8807f1e9e0b6c764403f86a6098447a85370a1a141c2378865120e1924448403d921e0d4c273890b007a00fc0388405097a2cb40288b9501a20d146f2403f91e6242c2b3835319e211bc01f806508620ec42c688e30d3a0dac24c863702460e342e18221112101961308758807f0254032842111c600fc143403d91e600f4636867b00ca108403c88e3007f0ed4590403d91e6243c1a98071080a34a402886bd0cca00f42378066807b323c4714039942222fa010c0850042220c4778ded09810086010889d116a082404283c711fe090c45a807d011224da010c02110e2220c45a889d00fa24dc2b98726804300e411a8233045622d444e820900fa24dc1238573010a00fc1e383cf004223fc477803d06d63bfc30a86bb044e32f40a98f1b00e100fe01c80850b3a22d403e8937113a091c12e80071eaa24bc04d82bf046a0f5201cc8b5113a02140458871007207a41328dc5023e33a46d8803f0bea052201cc8b5113a0214045887100fa24dc12383d1079e00e40468c3c8117082403e80ad126d021603e8937010a227412388b4810b021444e4089895e2432042c07d126e0214494856f086a220c102808b00fa24dc16f808580fa24dc44e88ef116a091c042857d0112167c2b189210866220c44e820500fa24dc2b985a7045616b43bc8ea90d7a054c31087c5125d022e35e88ef09a62432044c883116a081c2408921090624bc03e89370b5a22742b982470c421af40e288ef010b0db4486407d80fa22d444e8871012619dc3138661121a3acc5c180711ab623fa03ec07d1aca23fa03ec90d116a220c64f89330ad60baa03dc027006901c645188dd111606dc03888df193e01bc42f40719116237465d88a2802f093c28b801680db00244664063839e3dba030c01d004f0954008401981220f0475f802711ed005e00880c70ba1004600c80111ad6343c2f085b303e6018c052806d083a01f4744812d029e005c7284019802235ac04a85171d86343c23485e10386018401981b7059600d4130801900d30484496401980320464218832f02b9018e00885171a1e1784031806900f60382036c0110a2e3b0c687853503ae14dc0c0814e807300f413240118022350401a8039020d00460368011121101b60088d0f08d21784436892511b223ec19d867903c2226201ccd0f1942325404a85e119720452016c265004b169c2d182c11a690046234801902560094006806d0022025a012c261003a17842348019004a343c01681bd02a600e4049802f0216194404a8dc7023100e65e981bb16d100b642d886310d62194368808b10bd00462348019002200b404a85e1004a09843748d0f08d23cc401c401188d2006409584691a1e0c5405d85e1010a004420e8095080e03ec6308be31792079c04e8fa880c302744704025804a3794036404384ae022201cc2611bce097c07a4027876e04641d9402380e202ca00fc00118c5000e2bf859f0ac6152c13585a7190e008c0018f17182a03e404783a48007008c2bf859f190e152c63083830b4e161c01c8153004e101c2cd8c630772007c1d08c651e2e2edc00e8c5502da0ae41b08003015606e45c940278072008c2bf859f190e158c630810d0706161c6328bb7055e05b40138269016202a414a80a3183e0bb41404023990e31841c185870086008c01c810d18ca2edc00e82af02da009c0548a00808715fc2cf854b0b4e318c0478c148047169c6438c610b0e054c021801f8706166c631802307422edc62a801f02123122021c1530b4e044c2bf8187008e239421581f900860e842358060816309742d340ad8ae631da053cce7110d0286452888d11de32ec478405b90b621cc42c8cbb10e100be0178906806b016c01a8091823224b201ac05b012223bc47585ab09b600d45168d5b1ade13c428788cd10c223a423a88a5111a238c165821e806b0244470805b11d623bc26d803507ee238c72188cc806b238447785cb0069024600e805b012204ec090809d1ade356c2e580e5006606dc08384db1ee6387432886b103620c5a04ec40707ea352447988fb1b2e23fa048c3b500b602442e580e5024228cc019409180b602541da838302420064630405b81ca142447a8f6300b6238445d8d6311c5016e048805b0a1223d47b18095013a22f46d288f2813b0ed42b58c61083214dc0a5853480b7024428488f51ec6172c019813b00b605641bc8d6708de1ac429b85331a0a35b41a484e5020e06dc0f088948123142447a8f6311fa231c6b1890a80b703c445d4033818a225a018c3ef03f6000421684270a6e) (ReplayFast.packedGroup 5 0x93c6538cb102a6117443e40258042010401d802d004a35b423782430aca16e435786a90cca320c01482c90b1e33fc173822d10f100a644088b30d3621ba001c0050016000c2d9812b006e094c12b85a707d6025c63180470b92035401e4005800a0056442889f040a008448788b70c1a16e43548ceb190636f2002c5bd000a032a004c5bd0042016c22d80a6800b008400a85b70d5212641be80290106008463883690052008400a85b70d52126467e8ceb0cb600240388d9b005e018c02f8005114d00a60108063004200542db86a9093233f400480711b36229c45780291996221a00ac0210946129c00a40098012008201cc875197621da011c0210b5624ac4808edf11e1008601080e4803f00fc01180388027007c009401d803a004a018c0310025006628d80188017002c009404181d6004a01fc1fb002500f628d820280773254009403991ea004a016ce2b002500a66818012804b33b400940238a16004a003c0070121006e0218010802b16e404c86a90d7633ac06985be802723ac0098931125e22642b98d991211004e0348899125e327c436806f1161001e00989328007000c2bd801118d5000e2de80231a8215ec2e68515000622c426d807100aa22a2001c57b1a9e350468785bd0006008c436806b1249000e001857b1a9e16f4011886509b621ec15988908007001c00183830af6173428a84f10b7a161c01180710052136c16583371e16368c32086690d160c2c187840b081e063403a803b0542027c1d8810501d9001e008802a8007371c2d98399190e15ec2e68515099212e46a78d411a1e004401583eb0a32001c2cd8d5d1c0e096407980c3003600542b18151004a00b40d6805700e63a2c001829904f6253a003c00704be33a46d88d31018100960fd8025007a02440108039007e136c020839f004a24ac1af802109b600ac12e825503ba148c7af846f08e2232c2d38923000e3be46dc8ca501b6227a020c03d012200840128039007e136c12e81dd00821ac435486710932169407e8cfd08de23e400385a680833874010403f924a24c46f48cfc807300f4048802104ba0b8401c84db09be247201cc03f007a02440108025005609740ee81e90b6e01042da886d09ea00e400381e4808322c435886a90ce2126403a85a519963cb4038846f065500fe01e8091004a008412e82e11246350c3548c83113e07a445b8d1f00b500f601e8f70804b3dc4012803d8b0e017a012c1e903f600ac04882551a1e3dc412e82611d86009401b824d1942045a012c57b04ee00942d3859b0ac6062424d82bd034a0c0c1f6403990e6218c1488870804701f449b401f803a)) (q (ReplayFast.packedGroup 4 0x93c6ae868f019e01c427b832f0042136c2038bfd1c3a3184086813f0d6217f431e867100ee14840bb80ae800b00040018027001600d2000c0030002003c0188015000a007c004400580060004003800f000a0052007c02100060004003800f11e2221444f8e1d01ee1aba007c0210002046a004c0030002001c010807106c601b2002c00300420fbc00940018042001401c80050042000c00e8e1d0d6234143578001014218443258213001e286c004822b05c20582007c205040e221a004c0210006007427a80b90ac6101c50d8f770456053406c837b1b4e012c237826f00b22ff40c5839b023a02f2002c0210006007470e86af0c2200042b188f1110a22dc10383bf04560b8406080228003000c010801d0002056c00080cb0006008400e84f502de00844538cbb111d000600183c70042007426d80010b6e003435886a90282050c12f8d050ce2126402980c10b4e1a84243854b08de0a0c1af8521008a032c19780e31eda1a5c0fb800910f9000e002802b0042000c02f8025023238743578029002e003c658824300ba221c7bc8858801f04640108e1d0d5e199400c800f03e9006608c8ea308ea00ca00bc0211c3a1abc33285b3002e093c1d1819303d21a4c133800f033a06b427680188053008470e86b11a0a21d443b806f10ae) (q (ReplayFast.packedGroup 1 0x6d401a40078002000c0088257000a000c07380010022009c2d98035036a00342e4800701aa06aa003c0050002000c05a80e7004e00d40da80610022) (ReplayFast.packedGroup 0 0x70006000400880050036008412b80cc800b00140018001004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18369 : (runProg 6 (evenMask 217) (s18369,get4 s18369 0) p18369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h58 h64 h78 h79 h86 h91 h94 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18369 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4586 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1228 96),(R Z5757 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z7495,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3498⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4949 u15 15) u79 79) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1764 u106 106),Z6190,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2694,Z3803⟩,⟨⟨(R u4 Z554 4),(R (R Z5028 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1975,Z6602,Z1975,Z1975⟩,(R u53 Z2820 53),(R (R Z4095 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6990,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3036 121),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4646 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1353,(R Z5825 u109 109),Z1353,Z1353⟩,⟨Z2493,(R (R Z7666 u64 64) u128 128),Z2493,Z2493⟩,Z3591⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4967 u15 15) u79 79) u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u4 Z1827 4),Z6286,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2718,Z3860⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5045 u15 15) u79 79) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z2021,(R (R Z6688 u64 64) u128 128),Z2021,Z2021⟩,(R Z2880 u64 64),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u94 (R u86 Z1113 86) 94),(R (R Z5424 u91 91) u93 93),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨Z2233,(R (R Z7081 u64 64) u128 128),Z2233,Z2233⟩,(R Z3100 u128 128),(R (R Z4382 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4702 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1473,Z5974,Z1473,Z1473⟩,⟨Z2576,(R (R Z7802 u64 64) u128 128),Z2576,Z2576⟩,Z3682⟩,⟨⟨(R u68 Z379 68),(R (R Z4995 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u68 Z1863 68),(R (R Z6348 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2741 117),Z3885⟩,⟨⟨(R u96 Z803 96),(R Z5228 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2056,(R Z6814 u46 46),Z2056,Z2056⟩,(R u57 Z2926 57),Z4234⟩,⟨⟨Z1155,(R Z5500 u91 91),Z1155,Z1155⟩,⟨Z2267,(R (R Z7237 u64 64) u128 128),Z2267,Z2267⟩,(R Z3233 u64 64),Z4494⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z6092 u47 47),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2649,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2649,Z2649⟩,Z3739⟩,⟨⟨Z436,(R (R (R Z5012 u15 15) u79 79) u106 106),Z436,Z436⟩,⟨(R Z1949 u46 46),Z6450,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2759 53),(R (R (R Z4063 u15 15) u79 79) u91 91)⟩,⟨⟨(R Z967 u91 91),Z5302,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2079,(R (R Z6900 u64 64) u128 128),Z2079,Z2079⟩,(R u121 Z2945 121),(R Z4288 u90 90)⟩,⟨⟨Z1192,(R Z5571 u93 93),Z1192,Z1192⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7392 u46 46) u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3355,(R Z4548 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z5778 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2472,(R (R Z7566 u64 64) u128 128),Z2472,Z2472⟩,Z3548⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4954 u15 15) u79 79) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1788,(R Z6224 u47 47),Z1788,Z1788⟩,Z2703,Z3826⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5032 u15 15) u79 79) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1990,Z6646,Z1990,Z1990⟩,(R u117 Z2834 117),(R (R Z4103 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R Z5397 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2204,(R (R Z7008 u64 64) u128 128),Z2204,Z2204⟩,Z3062,(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4665 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1367,(R (R Z5837 u109 109) u126 126),Z1367,Z1367⟩,⟨Z2502,(R Z7678 u46 46),Z2502,Z2502⟩,Z3596⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z4971 u15 15) u79 79) u93 93) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u4 Z1834 4),Z6298,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2725 53),Z3873⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z5049 u15 15) u79 79) u126 126),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z2027,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2027,Z2027⟩,Z2895,(R Z4194 u91 91)⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),(R Z5463 u91 91),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2238,(R (R Z7117 u64 64) u128 128),Z2238,Z2238⟩,(R Z3104 u128 128),(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4717,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1568,Z6006,Z1568,Z1568⟩,⟨(R Z2585 u58 58),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3707⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5000 u15 15) u79 79) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u53 Z1879 53),Z6374,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2745 117),Z3930⟩,⟨⟨(R u65 Z840 65),Z5261,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2064,(R Z6859 u46 46),Z2064,Z2064⟩,(R u121 Z2930 121),(R Z4248 u126 126)⟩,⟨⟨Z1165,(R (R Z5530 u93 93) u126 126),Z1165,Z1165⟩,⟨Z2275,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2275,Z2275⟩,Z3257,Z4510⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4931 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u65 Z1689 65),Z6110,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2661,Z3759⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5016 u15 15) u79 79) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1959,Z6474,Z1959,Z1959⟩,(R u117 (R u86 Z2783 86) 117),(R (R Z4073 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5325 u90 90) u91 91) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2083,(R (R Z6931 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z3001 57),(R Z4294 u90 90)⟩,⟨⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5670 u106 106) u126 126),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7407 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3386,(R Z4565 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4625 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5791 u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7601 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R Z328 u79 79),(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1813,Z6234,Z1813,Z1813⟩,Z2707,Z3833⟩,⟨⟨(R u68 Z577 68),(R (R Z5037 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z2003 u47 47),(R Z6662 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2844 117),(R (R Z4107 u15 15) u79 79)⟩,⟨⟨(R u53 Z1043 53),(R Z5405 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2216,(R (R Z7030 u64 64) u128 128),Z2216,Z2216⟩,(R (R Z3075 u58 58) u64 64),(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4683,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1419 u32 32),Z5856,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2506 u128 128),(R (R Z7687 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3633⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4975 u15 15) u79 79) u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u68 Z1848 68),Z6322,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2731 53),Z3877⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5053 u15 15) u79 79),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z2032,Z6740,Z2032,Z2032⟩,(R Z2906 u128 128),Z4209⟩,⟨⟨Z1130,(R (R Z5473 u91 91) u109 109),Z1130,Z1130⟩,⟨Z2242,(R (R Z7157 u64 64) u128 128),Z2242,Z2242⟩,(R u57 (R u53 Z3123 53) 57),(R Z4406 u93 93)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4726,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R Z6026 u64 64) u128 128),(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨Z2608,(R Z7824 u47 47),Z2608,Z2608⟩,Z3716⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u117 Z1903 117),Z6406,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2750 117),(R (R Z4053 u15 15) u79 79)⟩,⟨⟨(R Z914 u90 90),(R (R Z5275 u106 106) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2068,(R (R Z6877 u64 64) u128 128),Z2068,Z2068⟩,(R u121 Z2934 121),(R (R Z4257 u90 90) u93 93)⟩,⟨⟨Z1174,(R (R (R Z5543 u93 93) u106 106) u109 109),Z1174,Z1174⟩,⟨Z2287,(R (R Z7352 u64 64) u128 128),Z2287,Z2287⟩,(R Z3261 u128 128),(R Z4521 u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1726,Z6146,Z1726,Z1726⟩,Z2667,Z3778⟩,⟨⟨Z523,(R (R (R Z5020 u15 15) u79 79) u106 106),Z523,Z523⟩,⟨Z1966,(R (R Z6490 u64 64) u128 128),Z1966,Z1966⟩,Z2806,(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z984 4),(R (R Z5336 u90 90) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),Z6964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57),(R (R Z4305 u90 90) u126 126)⟩,⟨⟨(R u96 Z1216 96),(R Z5691 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7464 u46 46),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3428,(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4638 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1344,Z5802,Z1344,Z1344⟩,⟨Z2485,(R (R Z7642 u64 64) u128 128),Z2485,Z2485⟩,Z3577⟩,⟨⟨Z334,(R (R (R Z4962 u15 15) u79 79) u91 91),Z334,Z334⟩,⟨Z1817,Z6270,Z1817,Z1817⟩,Z2714,Z3840⟩,⟨⟨(R u68 Z586 68),(R (R Z5041 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z2010,(R Z6678 u47 47),Z2010,Z2010⟩,(R u117 Z2848 117),(R (R (R Z4113 u15 15) u79 79) u126 126)⟩,⟨⟨(R u117 Z1062 117),(R Z5409 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2222,(R (R Z7052 u64 64) u128 128),Z2222,Z2222⟩,Z3093,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4690,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1469 u30 30),Z5958,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7786 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩,⟨⟨(R u68 Z372 68),(R (R Z4991 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u68 Z1857 68),(R Z6338 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2737 117),Z3881⟩,⟨⟨(R u14 Z663 14),(R (R Z5198 u90 90) u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z2040,(R (R Z6778 u64 64) u128 128),Z2040,Z2040⟩,(R Z2911 u128 128),Z4220⟩,⟨⟨Z1135,(R (R Z5487 u91 91) u109 109),Z1135,Z1135⟩,⟨Z2253,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2253,Z2253⟩,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1637 96),Z6077,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2623,(R (R Z7836 u64 64) u128 128),Z2623,Z2623⟩,Z3733⟩,⟨⟨(R u65 Z427 65),(R (R Z5008 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1937,(R Z6440 u47 47),Z1937,Z1937⟩,(R u53 Z2754 53),(R (R (R Z4058 u15 15) u79 79) u90 90)⟩,⟨⟨Z940,(R Z5291 u109 109),Z940,Z940⟩,⟨Z2073,Z6888,Z2073,Z2073⟩,(R u121 Z2939 121),(R Z4270 u90 90)⟩,⟨⟨Z1179,(R (R Z5550 u93 93) u106 106),Z1179,Z1179⟩,⟨(R Z2292 u106 106),(R Z7384 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3337,Z4537⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1760 u106 106),(R (R Z6166 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2677,Z3786⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5024 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1971,(R Z6524 u47 47),Z1971,Z1971⟩,(R u53 Z2810 53),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),(R Z5356 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6970 u64 64) u128 128),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3015 57),(R Z4310 u90 90)⟩,⟨⟨(R u96 (R u86 Z1222 86) 96),(R Z5716 u106 106),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2444,(R (R Z7483 u46 46) u47 47),Z2444,Z2444⟩,Z3458,(R Z4579 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4588 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1235,(R (R Z5765 u106 106) u109 109),Z1235,Z1235⟩,⟨(R Z2452 u79 79),(R (R Z7511 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3538⟩,⟨⟨(R u14 Z243 14),(R (R (R (R Z4950 u15 15) u79 79) u90 90) u126 126),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,Z2697,Z3806⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1976,(R (R Z6626 u64 64) u128 128),Z1976,Z1976⟩,(R u53 Z2821 53),(R (R Z4097 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5381 u90 90) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2189,(R (R Z6991 u64 64) u128 128),Z2189,Z2189⟩,(R u121 Z3037 121),(R Z4325 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4648 u109 109),Z35,Z35⟩,⟨Z1355,(R Z5827 u109 109),Z1355,Z1355⟩,⟨Z2495,(R (R Z7672 u64 64) u128 128),Z2495,Z2495⟩,Z3593⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4968 u15 15) u79 79) u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u4 Z1828 4),(R (R Z6290 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2721 53),Z3861⟩,⟨⟨Z599,(R (R Z5046 u15 15) u79 79),Z599,Z599⟩,⟨Z2024,(R (R Z6690 u46 46) u47 47),Z2024,Z2024⟩,(R Z2881 u64 64),(R (R Z4119 u15 15) u79 79)⟩,⟨⟨(R u86 Z1114 86),(R (R (R Z5429 u91 91) u93 93) u126 126),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2234,Z7098,Z2234,Z2234⟩,(R Z3101 u128 128),(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4704 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨(R Z2581 u58 58),(R Z7804 u46 46),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3683⟩,⟨⟨Z387,(R (R Z4996 u15 15) u79 79),Z387,Z387⟩,⟨(R u68 Z1864 68),Z6350,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2742 117),Z3886⟩,⟨⟨(R u96 Z804 96),Z5251,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2058,(R Z6825 u46 46),Z2058,Z2058⟩,(R u57 Z2927 57),Z4238⟩,⟨⟨Z1158,(R (R Z5501 u91 91) u126 126),Z1158,Z1158⟩,⟨Z2268,(R (R Z7247 u64 64) u128 128),Z2268,Z2268⟩,(R (R Z3234 u47 47) u64 64),(R Z4505 u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4928 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1649 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2658,Z2658⟩,Z3741⟩,⟨⟨(R u14 Z459 14),(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1950 u46 46),Z6462,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2761 53),(R (R (R Z4064 u15 15) u79 79) u91 91)⟩,⟨⟨(R Z968 u91 91),(R Z5305 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2080,(R (R Z6916 u64 64) u128 128),Z2080,Z2080⟩,(R u121 Z2974 121),(R Z4289 u90 90)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R (R Z5575 u93 93) u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3357,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4616 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5781 u106 106) u126 126),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7574 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3550⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4955 u15 15) u79 79) u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,Z2704,Z3827⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1998 u47 47),(R (R Z6652 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u117 Z2835 117),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5401 u90 90) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2210 u47 47),(R (R Z7015 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3072,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4674,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1394,(R Z5841 u126 126),Z1394,Z1394⟩,⟨(R Z2503 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3611⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4972 u15 15) u79 79) u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u4 Z1836 4),Z6302,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2726 53),Z3874⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R Z5050 u15 15) u79 79),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2028,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2028,Z2028⟩,Z2897,(R Z4196 u91 91)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2239,(R (R Z7144 u64 64) u128 128),Z2239,Z2239⟩,(R u57 (R u53 Z3110 53) 57),(R Z4398 u93 93)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4718,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1571,Z6010,Z1571,Z1571⟩,⟨Z2602,(R (R Z7817 u64 64) u128 128),Z2602,Z2602⟩,Z3710⟩,⟨⟨(R u1 Z402 1),(R (R Z5001 u15 15) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u53 Z1885 53),Z6394,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2747 117),(R Z3934 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5266 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2065,(R Z6865 u46 46),Z2065,Z2065⟩,(R u121 Z2931 121),Z4250⟩,⟨⟨Z1167,(R Z5531 u93 93),Z1167,Z1167⟩,⟨Z2276,(R (R Z7306 u64 64) u128 128),Z2276,Z2276⟩,(R Z3258 u128 128),Z4512⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4932 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u65 Z1692 65),Z6122,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2663,Z3762⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z5017 u15 15) u79 79) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1961,(R Z6478 u46 46),Z1961,Z1961⟩,(R u117 Z2785 117),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),(R (R Z5326 u90 90) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2086 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3002 57),(R Z4298 u90 90)⟩,⟨⟨(R u86 Z1211 86),(R Z5671 u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R Z7430 u46 46),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126)⟩,Z3422,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4630 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1312 u58 58),(R Z5793 u109 109),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2481,(R (R Z7604 u64 64) u128 128),Z2481,Z2481⟩,Z3570⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4959 u15 15) u79 79) u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1814,Z6246,Z1814,Z1814⟩,Z2709,Z3835⟩,⟨⟨(R u68 Z580 68),(R (R Z5038 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z2007,Z6666,Z2007,Z2007⟩,(R u117 Z2845 117),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5406 u90 90) u126 126),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2219,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2219,Z2219⟩,Z3086,(R (R Z4362 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4685 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1438 96),(R Z5860 u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7704 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3642⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4976 u15 15) u79 79) u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u68 Z1851 68),Z6326,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2732 53),Z3878⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5054 u15 15) u79 79) u126 126),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z2033,(R Z6744 u46 46),Z2033,Z2033⟩,(R Z2907 u128 128),Z4210⟩,⟨⟨Z1131,(R Z5478 u91 91),Z1131,Z1131⟩,⟨Z2243,(R (R Z7162 u64 64) u128 128),Z2243,Z2243⟩,(R u121 (R u117 Z3142 117) 121),(R Z4410 u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4730 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6030,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2609,(R (R Z7826 u64 64) u128 128),Z2609,Z2609⟩,Z3719⟩,⟨⟨(R u65 Z421 65),(R (R Z5005 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u117 Z1909 117),Z6418,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2751 117),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z917,(R Z5276 u106 106),Z917,Z917⟩,⟨Z2070,(R Z6879 u46 46),Z2070,Z2070⟩,(R u121 Z2935 121),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z1176,(R (R Z5545 u93 93) u106 106),Z1176,Z1176⟩,⟨(R Z2289 u106 106),(R (R Z7369 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3263,Z4526⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4936 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1729,Z6150,Z1729,Z1729⟩,Z2668,Z3780⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5021 u15 15) u79 79) u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1968,(R (R Z6492 u64 64) u128 128),Z1968,Z1968⟩,(R u53 Z2807 53),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),Z6965,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3012 57),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u96 Z1217 96),(R Z5700 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2432,(R (R Z7478 u64 64) u128 128),Z2432,Z2432⟩,Z3430,(R Z4572 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4641 u109 109) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1346,Z5811,Z1346,Z1346⟩,⟨Z2487,(R Z7656 u46 46),Z2487,Z2487⟩,Z3585⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,Z2715,Z3854⟩,⟨⟨(R u68 Z587 68),(R (R Z5042 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2012,Z6682,Z2012,Z2012⟩,Z2859,(R (R (R Z4114 u15 15) u79 79) u126 126)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5410 u90 90) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2224,(R Z7064 u46 46),Z2224,Z2224⟩,Z3094,(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4692,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1470 u30 30),Z5962,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u68 Z1859 68),Z6342,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2738 117),Z3882⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5206 u90 90) u126 126),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z2044,(R Z6789 u46 46),Z2044,Z2044⟩,(R u57 Z2920 57),(R Z4222 u109 109)⟩,⟨⟨Z1137,(R (R Z5492 u91 91) u126 126),Z1137,Z1137⟩,⟨Z2254,(R (R Z7172 u64 64) u128 128),Z2254,Z2254⟩,(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4923 u15 15) u79 79) u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1640 96),Z6078,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2634,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2634,Z2634⟩,Z3735⟩,⟨⟨(R u65 Z428 65),(R (R Z5009 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1945 u46 46),Z6442,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2755 53),(R (R (R Z4060 u15 15) u79 79) u90 90)⟩,⟨⟨Z956,Z5292,Z956,Z956⟩,⟨Z2076,Z6892,Z2076,Z2076⟩,(R u121 Z2940 121),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z1180,(R (R (R Z5564 u93 93) u109 109) u126 126),Z1180,Z1180⟩,⟨Z2293,(R (R Z7387 u64 64) u128 128),Z2293,Z2293⟩,Z3341,Z4538⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R (R Z4944 u15 15) u79 79) u90 90) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1761,(R (R Z6168 u64 64) u128 128),Z1761,Z1761⟩,Z2683,Z3787⟩,⟨⟨Z546,(R (R Z5025 u15 15) u79 79),Z546,Z546⟩,⟨Z1972,Z6526,Z1972,Z1972⟩,(R u53 Z2817 53),(R (R (R Z4089 u15 15) u79 79) u109 109)⟩,⟨⟨(R u68 Z999 68),(R (R Z5361 u90 90) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6978 u46 46),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3026 121),(R Z4312 u90 90)⟩,⟨⟨(R u96 (R u86 Z1223 86) 96),Z5718,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2448 u109 109),(R Z7484 u46 46),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3469,(R (R Z4582 u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4589 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R (R Z5767 u106 106) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z7542 u46 46),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3540⟩,⟨⟨(R u86 Z264 86),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1782,(R Z6218 u46 46),Z1782,Z1782⟩,Z2700,Z3808⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5030 u15 15) u79 79) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1977,(R Z6638 u46 46),Z1977,Z1977⟩,(R u53 Z2822 53),(R (R Z4100 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5388 u90 90) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2191,(R Z7005 u46 46),Z2191,Z2191⟩,(R u121 Z3039 121),(R (R Z4329 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4650,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1358,(R Z5829 u109 109),Z1358,Z1358⟩,⟨Z2498,(R Z7674 u46 46),Z2498,Z2498⟩,Z3594⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u4 Z1831 4),(R (R Z6292 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2722 53),Z3866⟩,⟨⟨(R u14 Z609 14),(R (R Z5047 u15 15) u79 79),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z2025,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2025,Z2025⟩,(R Z2883 u64 64),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u94 (R u86 Z1116 86) 94),(R (R Z5430 u91 91) u93 93),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨Z2236,Z7100,Z2236,Z2236⟩,Z3102,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4713 u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1564,Z5986,Z1564,Z1564⟩,⟨(R Z2582 u58 58),(R (R Z7807 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3684⟩,⟨⟨(R u1 Z389 1),(R (R Z4998 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,(R u117 Z2743 117),(R (R Z3898 u15 15) u79 79)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5256 u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2059,(R (R Z6828 u64 64) u128 128),Z2059,Z2059⟩,(R u57 Z2928 57),Z4242⟩,⟨⟨Z1161,(R (R Z5506 u91 91) u126 126),Z1161,Z1161⟩,⟨Z2273,(R (R Z7264 u64 64) u128 128),Z2273,Z2273⟩,(R (R Z3235 u47 47) u64 64),(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6100 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2659,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2659,Z2659⟩,Z3756⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5014 u15 15) u79 79) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1954,Z6466,Z1954,Z1954⟩,(R u117 Z2780 117),(R (R (R Z4066 u15 15) u79 79) u93 93)⟩,⟨⟨Z970,(R (R Z5320 u90 90) u91 91),Z970,Z970⟩,⟨Z2081,Z6919,Z2081,Z2081⟩,Z2999,(R Z4290 u90 90)⟩,⟨⟨(R Z1207 u32 32),(R Z5576 u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2320 u46 46),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3359,(R Z4553 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1291,(R Z5783 u106 106),Z1291,Z1291⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7577 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3563⟩,⟨⟨(R Z303 u15 15),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1802,(R (R Z6230 u64 64) u128 128),Z1802,Z1802⟩,Z2705,Z3829⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z5034 u15 15) u79 79) u109 109) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2000,Z6654,Z2000,Z2000⟩,(R u117 Z2836 117),(R (R Z4105 u15 15) u79 79)⟩,⟨⟨Z1023,(R Z5403 u90 90),Z1023,Z1023⟩,⟨(R Z2212 u47 47),(R (R Z7021 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3073 u58 58) u64 64),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4679,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1398,(R Z5852 u126 126),Z1398,Z1398⟩,⟨(R Z2504 u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3613⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4973 u15 15) u79 79) u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1837 4),Z6306,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2728 53),Z3875⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R Z5051 u15 15) u79 79),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2029,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2029,Z2029⟩,Z2901,(R Z4198 u93 93)⟩,⟨⟨(R u86 Z1125 86),(R (R Z5469 u91 91) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2240,(R Z7148 u46 46),Z2240,Z2240⟩,(R u57 (R u53 Z3116 53) 57),(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4720,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6014 u46 46),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2606,(R (R Z7822 u64 64) u128 128),Z2606,Z2606⟩,Z3712⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u53 Z1888 53),(R (R Z6398 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2748 117),(R Z3967 u126 126)⟩,⟨⟨Z864,Z5267,Z864,Z864⟩,⟨Z2066,(R (R Z6868 u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z2932 121),(R (R Z4253 u90 90) u91 91)⟩,⟨⟨Z1169,(R (R Z5532 u93 93) u106 106),Z1169,Z1169⟩,⟨Z2278,Z7323,Z2278,Z2278⟩,(R Z3259 u128 128),(R Z4513 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4933 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u65 Z1694 65),Z6126,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2665,Z3763⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5018 u15 15) u79 79) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1963,(R Z6484 u47 47),Z1963,Z1963⟩,(R u117 (R u86 Z2786 86) 117),(R (R Z4077 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2089 57),Z6957,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3003 57),(R Z4302 u90 90)⟩,⟨⟨(R u86 Z1212 86),Z5675,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R Z7433 u64 64) u128 128),(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,Z3425,(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4633 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5794 u109 109) u126 126),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2482,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2482,Z2482⟩,Z3574⟩,⟨⟨Z330,(R (R (R Z4960 u15 15) u79 79) u91 91),Z330,Z330⟩,⟨Z1815,Z6250,Z1815,Z1815⟩,Z2710,Z3837⟩,⟨⟨(R u68 Z581 68),(R (R Z5039 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2008,(R (R Z6670 u64 64) u128 128),Z2008,Z2008⟩,(R u117 Z2846 117),(R (R Z4109 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5407 u90 90),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2220,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2220,Z2220⟩,Z3087,(R (R Z4364 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4686 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1439 96),(R Z5866 u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7711 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3644⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z4977 u15 15) u79 79) u93 93) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u68 Z1853 68),Z6330,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2735 53),Z3879⟩,⟨⟨(R u14 Z654 14),(R (R Z5055 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z2036,(R (R Z6747 u64 64) u128 128),Z2036,Z2036⟩,(R Z2909 u128 128),(R Z4213 u106 106)⟩,⟨⟨Z1132,(R (R Z5479 u91 91) u126 126),Z1132,Z1132⟩,⟨Z2245,(R (R Z7167 u46 46) u47 47),Z2245,Z2245⟩,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z4413 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4732 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6042,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2610,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2610,Z2610⟩,Z3725⟩,⟨⟨(R u65 Z422 65),(R (R Z5006 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u117 Z1913 117),Z6422,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2752 117),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z935,(R Z5285 u109 109),Z935,Z935⟩,⟨Z2071,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z2936 121),(R Z4265 u90 90)⟩,⟨⟨Z1177,(R (R Z5547 u93 93) u106 106),Z1177,Z1177⟩,⟨(R Z2290 u106 106),(R Z7379 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3331,Z4530⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R (R Z4937 u15 15) u79 79) u90 90) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1734,(R Z6154 u46 46),Z1734,Z1734⟩,Z2671,Z3782⟩,⟨⟨(R Z543 u91 91),(R (R Z5022 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1969,Z6498,Z1969,Z1969⟩,(R u53 Z2808 53),(R (R Z4085 u15 15) u79 79)⟩,⟨⟨(R u4 Z987 4),(R (R Z5339 u90 90) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2138,(R Z6967 u46 46),Z2138,Z2138⟩,(R u57 Z3013 57),(R (R Z4308 u90 90) u126 126)⟩,⟨⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5709 u106 106) u109 109),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2433,(R Z7479 u46 46),Z2433,Z2433⟩,Z3451,(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4642 u109 109) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1347,(R Z5817 u109 109),Z1347,Z1347⟩,⟨Z2489,(R (R Z7659 u64 64) u128 128),Z2489,Z2489⟩,Z3586⟩,⟨⟨(R u4 Z339 4),(R (R (R (R Z4964 u15 15) u79 79) u91 91) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u4 Z1822 4),(R Z6277 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2716,Z3858⟩,⟨⟨(R u68 Z589 68),(R (R Z5043 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z2014,(R (R Z6685 u64 64) u128 128),Z2014,Z2014⟩,Z2871,(R (R (R Z4116 u15 15) u79 79) u126 126)⟩,⟨⟨(R u86 Z1105 86),(R Z5412 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2225,(R (R Z7067 u64 64) u128 128),Z2225,Z2225⟩,Z3098,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4694,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1471 u30 30),Z5966,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R u68 Z377 68),(R (R Z4993 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u68 Z1860 68),(R (R Z6345 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2739 117),Z3883⟩,⟨⟨Z758,(R Z5207 u90 90),Z758,Z758⟩,⟨Z2047,(R (R Z6792 u64 64) u128 128),Z2047,Z2047⟩,(R u57 Z2921 57),(R Z4224 u109 109)⟩,⟨⟨Z1146,(R Z5493 u91 91),Z1146,Z1146⟩,⟨Z2264,(R Z7184 u46 46),Z2264,Z2264⟩,Z3211,Z4488⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4925 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z6086 u46 46),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2635,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2635,Z2635⟩,Z3737⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5010 u15 15) u79 79) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1946 u46 46),(R (R Z6446 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2756 53),(R (R (R Z4061 u15 15) u79 79) u91 91)⟩,⟨⟨(R Z964 u91 91),Z5297,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2077,(R Z6897 u46 46),Z2077,Z2077⟩,(R u121 Z2942 121),(R (R Z4281 u90 90) u109 109)⟩,⟨⟨Z1182,(R (R Z5565 u93 93) u109 109),Z1182,Z1182⟩,⟨(R Z2294 u106 106),(R Z7388 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3351,(R Z4545 u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1762 u106 106),Z6174,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2684,Z3789⟩,⟨⟨(R u4 Z548 4),(R (R Z5026 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1973,(R (R Z6530 u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2818 53),(R (R (R Z4090 u15 15) u79 79) u109 109)⟩,⟨⟨(R u68 Z1002 68),(R Z5362 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2160 u58 58),Z6980,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3027 121),(R (R Z4313 u91 91) u93 93)⟩,⟨⟨(R u86 Z1224 86),Z5732,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3471,(R (R Z4584 u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4599,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R (R Z5777 u106 106) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u86 Z270 86),(R (R (R (R Z4952 u15 15) u79 79) u91 91) u93 93),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1787,(R Z6222 u47 47),Z1787,Z1787⟩,Z2701,Z3823⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1984,(R Z6642 u47 47),Z1984,Z1984⟩,(R u117 Z2833 117),(R (R Z4101 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5396 u90 90) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2198,Z7007,Z2198,Z2198⟩,Z3052,(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4652,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1363,(R Z5831 u109 109),Z1363,Z1363⟩,⟨(R Z2501 u128 128),(R (R Z7677 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3595⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4970 u15 15) u79 79) u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u4 Z1833 4),Z6294,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2724 53),Z3868⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z5048 u15 15) u79 79),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z2026,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2026,Z2026⟩,Z2891,(R Z4190 u90 90)⟩,⟨⟨(R u86 Z1118 86),(R (R Z5462 u91 91) u126 126),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2237,(R Z7114 u46 46),Z2237,Z2237⟩,(R Z3103 u128 128),(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4714 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1566,Z6002,Z1566,Z1566⟩,⟨Z2583,(R (R Z7811 u64 64) u128 128),Z2583,Z2583⟩,Z3696⟩,⟨⟨(R u1 Z392 1),(R (R Z4999 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u53 Z1874 53),Z6358,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2744 117),Z3906⟩,⟨⟨(R u1 Z823 1),Z5257,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2061,(R (R Z6838 u64 64) u128 128),Z2061,Z2061⟩,(R (R u57 Z2929 57) u58 58),(R Z4246 u126 126)⟩,⟨⟨Z1163,(R Z5525 u93 93),Z1163,Z1163⟩,⟨Z2274,(R (R Z7286 u64 64) u128 128),Z2274,Z2274⟩,(R Z3237 u47 47),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4930 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u1 Z1663 1),Z6106,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2660,Z2660⟩,Z3758⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5015 u15 15) u79 79) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1957,Z6470,Z1957,Z1957⟩,(R u117 Z2782 117),(R (R (R Z4068 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z973 4),(R (R Z5323 u90 90) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2082,Z6923,Z2082,Z2082⟩,(R u57 Z3000 57),(R Z4291 u90 90)⟩,⟨⟨(R (R Z1208 u22 22) u32 32),(R Z5661 u126 126),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R Z7397 u64 64) u128 128),(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R (R Z2395 u106 106) u109 109) u126 126)⟩,Z3385,(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4624 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1302,(R (R Z5788 u106 106) u126 126),Z1302,Z1302⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7587 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3564⟩,⟨⟨Z317,(R (R (R Z4957 u15 15) u79 79) u91 91),Z317,Z317⟩,⟨Z1808,(R (R Z6232 u64 64) u128 128),Z1808,Z1808⟩,Z2706,Z3830⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z2001 u47 47),(R Z6658 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2843 117),(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),(R Z5404 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2215 u47 47),(R (R Z7026 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3074 u58 58) u64 64),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4682,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1415 u32 32),(R Z5855 u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2505 u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3620⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4974 u15 15) u79 79) u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1838 4),Z6318,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2729 53),Z3876⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z5052 u15 15) u79 79) u126 126),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z2030,(R (R Z6710 u64 64) u128 128),Z2030,Z2030⟩,Z2904,Z4206⟩,⟨⟨Z1129,(R (R Z5472 u91 91) u106 106),Z1129,Z1129⟩,⟨Z2241,(R (R Z7151 u64 64) u128 128),Z2241,Z2241⟩,(R u57 (R u53 Z3122 53) 57),(R Z4405 u93 93)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4722 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1588 96),Z6022,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2607,(R Z7823 u46 46),Z2607,Z2607⟩,Z3713⟩,⟨⟨(R u65 Z415 65),(R (R Z5003 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u117 Z1900 117),Z6402,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2749 117),Z3970⟩,⟨⟨(R u86 Z903 86),(R Z5271 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2067,(R (R Z6873 u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z2933 121),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨Z1172,(R Z5541 u93 93),Z1172,Z1172⟩,⟨Z2285,(R (R Z7342 u64 64) u128 128),Z2285,Z2285⟩,(R Z3260 u128 128),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4934 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,Z2666,Z3775⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1965,Z6486,Z1965,Z1965⟩,(R u117 (R u86 Z2789 86) 117),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),(R (R Z5333 u90 90) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2095 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3010 57),(R Z4303 u90 90)⟩,⟨⟨(R u96 Z1213 96),Z5687,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R Z7443 u64 64) u128 128),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126)⟩,Z3427,(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4634 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1343,(R Z5795 u109 109),Z1343,Z1343⟩,⟨Z2484,(R (R Z7632 u64 64) u128 128),Z2484,Z2484⟩,Z3575⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4961 u15 15) u79 79) u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1816,Z6266,Z1816,Z1816⟩,Z2713,Z3839⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5040 u15 15) u79 79) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z2009,(R Z6674 u46 46),Z2009,Z2009⟩,(R u117 Z2847 117),(R (R Z4112 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5408 u90 90),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2221,(R (R Z7036 u64 64) u128 128),Z2221,Z2221⟩,Z3092,(R Z4365 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4689,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5954,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4978 u15 15) u79 79) u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u68 Z1854 68),(R Z6334 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2736 53),Z3880⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5056 u15 15) u79 79) u126 126),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z2038,(R Z6775 u46 46),Z2038,Z2038⟩,(R Z2910 u128 128),(R Z4214 u106 106)⟩,⟨⟨Z1134,(R (R Z5481 u91 91) u109 109),Z1134,Z1134⟩,⟨Z2248,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2248,Z2248⟩,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z4414 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6054,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2611,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2611,Z2611⟩,Z3729⟩,⟨⟨(R u65 Z424 65),(R (R Z5007 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1924,Z6425,Z1924,Z1924⟩,Z2753,(R (R (R Z4057 u15 15) u79 79) u90 90)⟩,⟨⟨Z938,(R (R Z5290 u109 109) u126 126),Z938,Z938⟩,⟨Z2072,(R (R Z6883 u64 64) u128 128),Z2072,Z2072⟩,(R u121 Z2937 121),(R Z4269 u90 90)⟩,⟨⟨Z1178,(R (R (R Z5549 u93 93) u106 106) u126 126),Z1178,Z1178⟩,⟨(R Z2291 u106 106),(R (R Z7382 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3335,Z4534⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z4938 u15 15) u79 79) u90 90) u93 93),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,Z2673,Z3784⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5023 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1970,Z6514,Z1970,Z1970⟩,(R u53 Z2809 53),(R (R Z4086 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),(R (R Z5353 u90 90) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2151,Z6969,Z2151,Z2151⟩,(R u57 Z3014 57),(R Z4309 u90 90)⟩,⟨⟨(R u86 Z1221 86),(R (R Z5715 u106 106) u126 126),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2435,(R (R Z7482 u64 64) u128 128),Z2435,Z2435⟩,Z3454,(R Z4578 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4644 u109 109) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1349,(R Z5822 u109 109),Z1349,Z1349⟩,⟨Z2491,(R Z7663 u46 46),Z2491,Z2491⟩,Z3589⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u4 Z1825 4),(R Z6278 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2717,Z3859⟩,⟨⟨(R u68 Z590 68),(R (R Z5044 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z2018,(R (R Z6686 u64 64) u128 128),Z2018,Z2018⟩,Z2878,(R (R Z4117 u15 15) u79 79)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5417 u90 90) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2228,(R Z7078 u46 46),Z2228,Z2228⟩,(R Z3099 u128 128),(R Z4378 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4698,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1472 u30 30),Z5970,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,(R (R Z7796 u64 64) u128 128),Z2560,Z2560⟩,Z3677⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u68 Z1862 68),(R (R Z6346 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2740 117),Z3884⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5215 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2052,(R Z6802 u46 46),Z2052,Z2052⟩,(R u57 Z2922 57),Z4230⟩,⟨⟨Z1151,(R Z5496 u91 91),Z1151,Z1151⟩,⟨Z2266,(R (R Z7226 u64 64) u128 128),Z2266,Z2266⟩,(R (R Z3232 u47 47) u64 64),Z4490⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4926 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z6090 u47 47),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2639,(R (R Z7842 u64 64) u128 128),Z2639,Z2639⟩,Z3738⟩,⟨⟨(R u65 Z431 65),(R (R Z5011 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1947,(R (R Z6448 u64 64) u128 128),Z1947,Z1947⟩,(R u53 Z2758 53),(R (R (R Z4062 u15 15) u79 79) u91 91)⟩,⟨⟨Z966,(R Z5301 u126 126),Z966,Z966⟩,⟨Z2078,Z6899,Z2078,Z2078⟩,(R u121 Z2943 121),(R Z4285 u90 90)⟩,⟨⟨Z1189,(R Z5566 u93 93),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7391 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3353,(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1763 u106 106),Z6186,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2693,Z3801⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1974,(R (R Z6532 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2819 53),(R (R (R Z4092 u15 15) u79 79) u109 109)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5371 u90 90) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6981 u64 64) u128 128),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3028 121),(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R u96 Z1226 96),(R Z5741 u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z7488 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3472,(R Z4585 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18369 ok18369)
