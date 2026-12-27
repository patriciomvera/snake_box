import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 7969930265536739541004) (lf 90117)) (node (lf 1026919682161262724) (lf 1080966174076698682) (lf 114360215797796) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 1080990361923141662) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500754985) (lf 139653412798566) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1646725) (lf 3424613) (lf 999906878945787918) (lf 1646725)) (node (lf 97318524477583) (lf 1135043454465704056) (lf 7969930296323065118788) (lf 97318524477583)) (node (lf 62127843434513) (lf 1117019159478976556) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 1022425976996937748) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 113258757996572) (lf 14899380244) (lf 14026940559)) (node (lf 31339772813353) (lf 1117004865827602460) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419557713788998) (lf 139650057355316) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 1022424878693253158) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 810743593928343557) (lf 990895282449776666) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 1026916379263352862) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621446862) (lf 131953878499386) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 17114783967) (lf 7674485122781442850828) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1597573) (lf 3359035) (lf 999880490666328078) (lf 1597573)) (node (lf 2751782949) (lf 1026933971449659397) (lf 14899527718) (lf 2751782949)) (node (lf 114912724033677) (lf 918833285130780716) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 9298276031209849946212) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3539307) (lf 5903651739295679725588) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 138546786844700) (lf 118761215164496) (lf 11216124826914660876304)) (node (lf 132505178595473) (lf 8264979110216524578862) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 124809469149206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 136348502523932) (lf 87970996813846) (lf 14161191059)) (node (lf 11585104750433446281242) (lf 1144031961552699420) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 135804653068487) (lf 927853678659469366) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 15235153968) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 1135002772669693998) (lf 90170691190816) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 113254932594718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179297) (lf 117661435084876) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 6936651388628737638412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3162439) (lf 84671925010446) (lf 1155205)) (node (lf 828759099802173604) (lf 16107217008) (lf 14765391920) (lf 828759099802173604)) (node (lf 44535523106831) (lf 927843783054671916) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 1022425976460066828) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017453136398098436) (lf 3449251) (lf 87970862596116) (lf 81000834017453136398098436)) (node (lf 837768498751226002) (lf 1026916379263352860) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761491) (lf 131953073193006) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 16845586458) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 102263641554974) (lf 999902481436082198) (lf 810731505810817156)) (node (lf 68723570860085) (lf 1117018059967332380) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691900407449987498056) (lf 15435874358) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905641107641) (lf 15235252284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18144022470681) (lf 1144013270325116980) (lf 103364830920736) (lf 18144022470681)) (node (lf 7896134315035445444742) (lf 927853678659469342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892579) (lf 9150621000632472748108) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 990879888347234316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3424599) (lf 7674584203072756809742) (lf 204805)) (node (lf 90673421238059478307651620) (lf 1080989263955099748) (lf 12348883000) (lf 90673421238059478307651620)) (node (lf 122609439695047) (lf 1135020364117164076) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517101) (lf 936826794463068174) (lf 16980517101) (lf 16980517101))) (node (node (lf 927837190414786694) (lf 3539327) (lf 7674692292762348781588) (lf 927837190414786694)) (node (lf 103916265447573) (lf 136347495350300) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449493) (lf 8855274923874838855732) (lf 16443449493) (lf 16443449493)) (node (lf 1859795) (lf 10738425888) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 98964972404780) (lf 7674566195271317061658) (lf 2214797333)) (node (lf 2089147) (lf 112155286667294) (lf 2089147) (lf 2089147)) (node (lf 16711950553) (lf 8855355991966666555450) (lf 16711950553) (lf 16711950553)) (node (lf 1711436586065756220) (lf 124809469689944) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11476967587) (lf 131950321729590) (lf 6936723459416915230756) (lf 11476967587)) (node (lf 13490512069) (lf 1035945568885194782) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 8486529212276024311894) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 999895883695128588) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 122060555780108) (lf 155655)) (node (lf 56628003282983) (lf 963882479369502796) (lf 11006705700) (lf 56628003282983)) (node (lf 12248998395249496195084) (lf 1135039055815114782) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66527500738601) (lf 138555109113976) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1384601) (lf 3408231) (lf 118756785979406) (lf 1384601)) (node (lf 11745452199) (lf 98959536406556) (lf 972885278631592004) (lf 11745452199)) (node (lf 62128917192777) (lf 98967723868206) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 124809469132820) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 229381) (lf 6789095455934860443670) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 13825064988) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110882003) (lf 9150611980239078457396) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547829) (lf 124805710676006) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437673615371) (lf 837765197128482862) (lf 990906277566218266) (lf 32437673615371)) (node (lf 14161584323) (lf 1144009971319816222) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621446862) (lf 8855446063959214129210) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3506491) (lf 6789077437138304417806) (lf 1204363)) (node (lf 3288670245) (lf 14362386518) (lf 101166881374256) (lf 3288670245)) (node (lf 130306960629957) (lf 1008905279020367916) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133264657432618) (lf 9372081023002843512934) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3441009) (lf 990876590349172756) (lf 13624270987)) (node (lf 16174686377) (lf 102258474057756) (lf 13959495760) (lf 16174686377)) (node (lf 123709085556881) (lf 9297996778346138517550) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507124990160) (lf 16845553686) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013756563) (lf 138547525812252) (lf 90170020102166) (lf 12013756563)) (node (lf 12685107379) (lf 16107044892) (lf 12685107379) (lf 12685107379)) (node (lf 9076798002144061571270) (lf 1080976068271767606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 1022420481854636088) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 918833285130780677) (lf 7674638256163890004000) (lf 33537050976269)) (node (lf 56630687899719) (lf 136347495350302) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890896033) (lf 125358016593996) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293453) (lf 5903651734897633214476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3342663) (lf 6789122473134578204686) (lf 122887)) (node (lf 12550791339) (lf 16912449541) (lf 7305757431078695960632) (lf 12550791339)) (node (lf 12322920481182758551566) (lf 1080966172666970156) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941613) (lf 138003474382860) (lf 1941613) (lf 1941613))) (node (node (lf 112159649513604) (lf 3391869) (lf 738671709728833556) (lf 112159649513604)) (node (lf 31339638464533) (lf 12080021532) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 9371954891426951331886) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1022418281220735008) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 1089566) (lf 108861718052886) (lf 84023517438318590189256710)) (node (lf 33538661785629) (lf 1135033558256893980) (lf 33538661785629) (lf 33538661785629)) (node (lf 103972048137830297584074776) (lf 17046683702) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521802424) (lf 15235317828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 53328528793617) (lf 112159112134710) (lf 108862389141536) (lf 53328528793617)) (node (lf 8486466157489704943750) (lf 1035940071326973982) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 9372081008709192351820) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 6789140486433576091660) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3227993) (lf 91268994875406) (lf 598033)) (node (lf 26941189349415) (lf 1135032459349426276) (lf 999913479102660668) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 15033172012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484301) (lf 138003608616974) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731791) (lf 9059942428) (lf 103364025614356) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 12482723868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443285653) (lf 112162266251316) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 1022418281489170468) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 102263507337260) (lf 6936714446720102334490) (lf 5972959257)) (node (lf 1548473) (lf 126450682658846) (lf 1548473) (lf 1548473)) (node (lf 136904298930377) (lf 113262180548666) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104127525053) (lf 15235530972) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8338730055520019054755) (lf 138547391594550) (lf 6789194542823244169252) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 16107044894) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 131956428636256) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260711) (lf 7231952416195958210572) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 9396092940) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1026932874152804428) (lf 101166210285606) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 810743593928343596) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 108807751456828358694338600) (lf 8855464099248444571744) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 3178857) (lf 14899331086) (lf 1138699)) (node (lf 16040452239) (lf 113254932398108) (lf 13154189380) (lf 16040452239)) (node (lf 101553901350691461164236816) (lf 11677384750) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 1022401787874983958) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 125351036682245) (lf 693636812966674454) (lf 1204243)) (node (lf 12416622761) (lf 1080977167783411740) (lf 12416622761) (lf 12416622761)) (node (lf 135804653084887) (lf 9298239976024551850036) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 16845684774) (lf 8121147495) (lf 8121147495))) (node (node (lf 12483518602) (lf 963865986695086126) (lf 122060555894810) (lf 12483518602)) (node (lf 1613893) (lf 12080021534) (lf 1613893) (lf 1613893)) (node (lf 193520556769360) (lf 9298185936127558189114) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 6936642381429482881036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3350935) (lf 999881590177972238) (lf 1597587)) (node (lf 7046832169) (lf 1080981567373705302) (lf 7674728336952530599984) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1144013269854748716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 1022395190134030348) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3424627) (lf 6051252713483388846100) (lf 1155085)) (node (lf 3691421747) (lf 360476) (lf 14496366680) (lf 3691421747)) (node (lf 8855446076609906966728) (lf 8486421103894734667822) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507124760752) (lf 1022420479841370138) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83417800140907063963435012) (lf 95666437472286) (lf 91269531746326) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 1026943867054456860) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061472918) (lf 1026933971449659446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 124806918635576) (lf 2039929) (lf 2039929))) (node (node (lf 18144022454287) (lf 12080685108) (lf 6936804522011184791584) (lf 18144022454287)) (node (lf 98531217821732469624815622) (lf 927843783054671902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 138552156323916) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260687) (lf 990876589812301836) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3408207) (lf 990879888481452046) (lf 1171591)) (node (lf 837765199679471754) (lf 17046741118) (lf 108863999754296) (lf 837765199679471754)) (node (lf 122609573945547) (lf 13690830892) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194605) (lf 1022398488803180558) (lf 7584194605) (lf 7584194605))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 6789194534027151147028) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 1144013269854748700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787653) (lf 12080037940) (lf 14832787653) (lf 14832787653)) (node (lf 2007219) (lf 1022431475360464928) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 126452897726494) (lf 122060555862038) (lf 963853893275631750)) (node (lf 11658617006051033448476) (lf 1144046255204073500) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16711885015) (lf 1117019159478976566) (lf 16711885015) (lf 16711885015)) (node (lf 1040507) (lf 124807858159686) (lf 1040507) (lf 1040507))) (node (node (lf 10625756950164884619280) (lf 117656670355510) (lf 114359947362336) (lf 10625756950164884619280)) (node (lf 5973286983) (lf 13825064990) (lf 5973286983) (lf 5973286983)) (node (lf 130307497435301) (lf 138552290541646) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408159) (lf 999889286625263628) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1106053) (lf 3318163) (lf 96766553096206) (lf 1106053)) (node (lf 11142328842871013457958) (lf 1080990363466727526) (lf 122060556173372) (lf 11142328842871013457958)) (node (lf 8781650092566125265038) (lf 16643981356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 1022399588717477908) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 9060057116) (lf 108861583835156) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 1116994970222805020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070428668052) (lf 117659824472116) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 1022435873675477028) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 360455) (lf 91269800181786) (lf 12416393367)) (node (lf 1515681) (lf 139646432804894) (lf 1515681) (lf 1515681)) (node (lf 16980386013) (lf 9298086856935755857978) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 15235530856) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 55528357437477) (lf 927843786745823290) (lf 96768029491236) (lf 55528357437477)) (node (lf 13893214411) (lf 1035951066443415582) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 126459138850916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 990895281510252556) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 6051198666989325418510) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1135019265209892940) (lf 114360350015526) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 1135002771930857516) (lf 112713566560397) (lf 112713566560397)) (node (lf 893027) (lf 9150621013826612281444) (lf 893027) (lf 893027))) (node (node (lf 5033271307) (lf 3359083) (lf 6124994653782087483412) (lf 5033271307)) (node (lf 62125695672337) (lf 125351036698652) (lf 14765572166) (lf 62125695672337)) (node (lf 123709085573321) (lf 7527109347266800336942) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 1022418280549646358) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812127763) (lf 126452897726492) (lf 7674566193072293806102) (lf 1812127763)) (node (lf 16711622809) (lf 14362001436) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 12482723894) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 1022435874480783408) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 1035923580733145134) (lf 10335617050) (lf 18143888236557)) (node (lf 11953940561512800755716) (lf 1135006070465789982) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123710025212121) (lf 8412643151291691417676) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227913) (lf 999880490532110348) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3227973) (lf 6936669404126758780942) (lf 106501)) (node (lf 12416524455) (lf 15301910628) (lf 114361021104176) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 442412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 1022405085738827788) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 3252619) (lf 7674566191972782178324) (lf 42334217805837)) (node (lf 12148170915) (lf 136347495268380) (lf 1818728) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 117659421818926) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958547) (lf 124809334964250) (lf 958547) (lf 958547))) (node (node (lf 99516071190675) (lf 9060139038) (lf 7969822184643240591382) (lf 99516071190675)) (node (lf 9224218816401005428890) (lf 1135030259721961500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769431) (lf 1035945568885194806) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 1022431477239513148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1288047087694594062) (lf 1080962875541815348) (lf 7674692299359418548256) (lf 1288047087694594062)) (node (lf 127008023060679) (lf 1080966172666970142) (lf 127008023060679) (lf 127008023060679)) (node (lf 827491) (lf 8855464088253328293964) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 6051252709085342334988) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204807) (lf 3244369) (lf 6789140487533087719438) (lf 204807)) (node (lf 26941055082509) (lf 1144037459580928096) (lf 118759604551736) (lf 26941055082509)) (node (lf 114912858267791) (lf 1117004865827602476) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 1130488178395004942) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198697611) (lf 3408255) (lf 96766955749396) (lf 113811198697611)) (node (lf 101716973740181) (lf 117653515976732) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482329) (lf 7527109350565335220276) (lf 16443482329) (lf 16443482329)) (node (lf 2023603) (lf 138003608764448) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 138547391594526) (lf 10067181590) (lf 1677910037)) (node (lf 139100906021045) (lf 95660598984734) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622509721) (lf 7600977394952135344186) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 124809469624400) (lf 2056379) (lf 2056379))) (node (node (lf 123156108083344) (lf 125353251864630) (lf 14765260832) (lf 123156108083344)) (node (lf 7047028805) (lf 1117005965339246622) (lf 7047028805) (lf 7047028805)) (node (lf 1099004218327990436) (lf 131955757547606) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244321) (lf 747674510937079820) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646727) (lf 3490145) (lf 101164599672846) (lf 1646727)) (node (lf 97318524510375) (lf 1135033558995271782) (lf 14899707964) (lf 97318524510375)) (node (lf 53331750412365) (lf 1135030259721961516) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 1022408384810631188) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 98965106622492) (lf 118757188632596) (lf 5436219409)) (node (lf 11437512781245968695318) (lf 13690830876) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 48934106587207) (lf 126455917625396) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 11006664740) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877013) (lf 131950321729580) (lf 999900282681229338) (lf 14563877013)) (node (lf 12685025441) (lf 918829986595848222) (lf 12685025441) (lf 12685025441)) (node (lf 123710025162959) (lf 9298122885732774887482) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884832141422) (lf 5903597691702104670220) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 125906229436579) (lf 1008908577555300357) (lf 999902482375606308) (lf 125906229436579)) (node (lf 13893197963) (lf 1035953265466703902) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 139653278580836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 7674737324360576057356) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 114358605185036) (lf 155653)) (node (lf 1026919682362613892) (lf 1116994971095728186) (lf 118758262374436) (lf 1026919682362613892)) (node (lf 44535388872717) (lf 1117019159478976542) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 136355548954736) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1253521) (lf 3457381) (lf 107761669537806) (lf 1253521)) (node (lf 11879702671) (lf 1144052852743716988) (lf 999913479639531588) (lf 11879702671)) (node (lf 62128917192781) (lf 1144040757645852716) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1022431474555158548) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715085) (lf 117653515763717) (lf 9932963860) (lf 10805715085)) (node (lf 66524279136309) (lf 1135019264605519900) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419557713788950) (lf 9298167918430513791028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072821) (lf 1022425978204897318) (lf 2072821) (lf 2072821))) (node (node (lf 1269787) (lf 810743599364210734) (lf 999902481704517658) (lf 1269787)) (node (lf 5570601027) (lf 1080959575597105182) (lf 5570601027) (lf 5570601027)) (node (lf 123160269340878) (lf 136351925076026) (lf 123160269340878) (lf 123160269340878)) (node (lf 17114718431) (lf 990869992742436876) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1138823) (lf 3391803) (lf 81373390077966) (lf 1138823)) (node (lf 3288670247) (lf 1026933973664432206) (lf 11140923430) (lf 3288670247)) (node (lf 130306960662733) (lf 927840484519739436) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 9372063007504822370404) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3285391) (lf 6493947549655459119124) (lf 13624254603)) (node (lf 11879702697) (lf 139646432690204) (lf 122060556337232) (lf 11879702697)) (node (lf 123709085556937) (lf 8412553062806469427246) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 124804636934166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 138546786828293) (lf 6125057705276382412822) (lf 10403111059)) (node (lf 11585104750433446215706) (lf 15033171996) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 122609976533143) (lf 13690830902) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114800375) (lf 11812167728) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888187405) (lf 1144009971790233646) (lf 7969741125347505913888) (lf 18143888187405)) (node (lf 1630279) (lf 442398) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 8412679180088710447180) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 990874390789013516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3211591) (lf 6051252710184853962766) (lf 1220741)) (node (lf 3154485291) (lf 16107044871) (lf 14899609648) (lf 3154485291)) (node (lf 43435743043599) (lf 963872580610506796) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056363) (lf 1022431474018287628) (lf 2056363) (lf 2056363))) (node (node (lf 112709673787531) (lf 3187075) (lf 6125057704176870785044) (lf 112709673787531)) (node (lf 1482805) (lf 98959670804508) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 1022407286104293408) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 117653515780101) (lf 103364159832086) (lf 1237015)) (node (lf 33539064438813) (lf 1144039658134208540) (lf 33539064438813) (lf 33539064438813)) (node (lf 12691792317210438467608) (lf 16107044918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905708437720) (lf 16845865020) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18144022470673) (lf 102263507337270) (lf 7674728328156437577760) (lf 18144022470673)) (node (lf 8486430125394151096454) (lf 13690830878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 9371981929517390020684) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 999887087601975308) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335877) (lf 3473751) (lf 90169483231246) (lf 335877)) (node (lf 90673421238059478307651596) (lf 1117018059967332357) (lf 107764756545596) (lf 90673421238059478307651596)) (node (lf 122609439694991) (lf 1144027563506122796) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177933) (lf 1022431474152505358) (lf 16175177933) (lf 16175177933))) (node (node (lf 927837190347636870) (lf 9060139013) (lf 7969840197942238478356) (lf 927837190347636870)) (node (lf 101716973625493) (lf 138546787041308) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482309) (lf 9150422829054728552500) (lf 16443482309) (lf 16443482309)) (node (lf 1859763) (lf 16845635616) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 3624239109) (lf 990879889286758426) (lf 3825410069)) (node (lf 2089135) (lf 113254932512798) (lf 2089135) (lf 2089135)) (node (lf 15101272217) (lf 9150503897146556252218) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065690684) (lf 124809066119256) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013838499) (lf 131950455947318) (lf 7305658340891777351716) (lf 12013838499)) (node (lf 14027399367) (lf 15033171998) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 9298194958719975735382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326245) (lf 792710507210866700) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 120955675148300) (lf 548871)) (node (lf 30239724199971) (lf 13691297868) (lf 792724800862027814) (lf 30239724199971)) (node (lf 100344827885064449117683724) (lf 1144046255204073502) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642313) (lf 139654620758136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646745) (lf 3424615) (lf 122060555796494) (lf 1646745)) (node (lf 11745452175) (lf 3624124444) (lf 122060556238916) (lf 11745452175)) (node (lf 62128917192721) (lf 9150395804158429397038) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 124804502716436) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 1089564) (lf 7674539171474529533974) (lf 14027071633)) (node (lf 94300641405253634983526424) (lf 1008919572671741980) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748167) (lf 8855473082258443518004) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 11140882470) (lf 2007221) (lf 2007221))) (node (node (lf 102264984453258) (lf 837765197262700590) (lf 114359544709146) (lf 102264984453258)) (node (lf 13624729795) (lf 98959670804510) (lf 13624729795) (lf 13624729795)) (node (lf 139652943757518) (lf 9298167921729048674362) (lf 139652943757518) (lf 139652943757518)) (node (lf 3416479) (lf 5903624713299868942348) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3522875) (lf 6936651389728249266190) (lf 1335435)) (node (lf 3825541157) (lf 1008923970718318597) (lf 999902483180912688) (lf 3825541157)) (node (lf 121509793800333) (lf 1080962874132037676) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 9298276037806919712880) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 3457393) (lf 999883789603913748) (lf 11476885643)) (node (lf 16174686353) (lf 112155286667292) (lf 122060556402776) (lf 16174686353)) (node (lf 132505178579089) (lf 7600977388355065577518) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124990128) (lf 1022405086678351898) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 139646903238684) (lf 6936723451720333836310) (lf 14161240211)) (node (lf 12685107371) (lf 16643981340) (lf 12685107371) (lf 12685107371)) (node (lf 8191327264458147414166) (lf 1117004865827602486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 1022425979412856888) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020867438799962124) (lf 918833288956182580) (lf 7969786161343779700768) (lf 10478020867438799962124)) (node (lf 56630687948871) (lf 138546787041310) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 126457528238156) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 6493947545257412608012) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3391821) (lf 6936696425724523053070) (lf 188423)) (node (lf 11745452171) (lf 16912523388) (lf 990895284463042616) (lf 11745452171)) (node (lf 12322920481182758518798) (lf 1116994970222805036) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194661) (lf 124809469067276) (lf 7584194661) (lf 7584194661))) (node (node (lf 112159850864772) (lf 3416479) (lf 90169885884436) (lf 112159850864772)) (node (lf 33538661720085) (lf 1008905279020367900) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836819) (lf 8855473078959908634670) (lf 14832836819) (lf 14832836819)) (node (lf 2056437) (lf 1022420480244023328) (lf 2056437) (lf 2056437))) (node (node (lf 84023517546404981246148614) (lf 245767) (lf 999913476552523798) (lf 84023517546404981246148614)) (node (lf 68723570810925) (lf 1144040757645852700) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691900407449987383320) (lf 1080987063388209206) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905708208312) (lf 1022431477910601798) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 53328528777241) (lf 112159246352438) (lf 7969930276531855818784) (lf 53328528777241)) (node (lf 1646665) (lf 1080976068271767582) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 9298122896727891165262) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 6936714439023520940044) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598041) (lf 3277145) (lf 7674638246268285353998) (lf 598041)) (node (lf 26941189349391) (lf 1144039658604183652) (lf 114361826410556) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 15301640236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 124804100063246) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 2953019397) (lf 999906879348441108) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 1008908577555300380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691524) (lf 8412634130898297126964) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389599349) (lf 1022420480512458788) (lf 8389599349) (lf 8389599349))) (node (node (lf 5973155865) (lf 112159112134700) (lf 990882088310046746) (lf 5973155865)) (node (lf 1548465) (lf 131948911886366) (lf 1548465) (lf 1548465)) (node (lf 136904298930329) (lf 8265069188806141919290) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139548161054703836) (lf 15235514472) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351717) (lf 138547525812278) (lf 6936768495413189017636) (lf 1351717)) (node (lf 14564335817) (lf 16643981342) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720846534) (lf 136354475212896) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375405) (lf 7674674273965792755724) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 5534689832924518449166) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1035940073407561804) (lf 7231970444888118886438) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 95661135872044) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487591464) (lf 8855473106447699329120) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1006739467) (lf 3228009) (lf 9530310670) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 117653515780124) (lf 114362497499206) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 1008901980485500974) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 1130488178931875862) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 125353251864604) (lf 84672461881366) (lf 1543675923)) (node (lf 12416622745) (lf 1117005965339246620) (lf 12416622745) (lf 12416622745)) (node (lf 122610110881943) (lf 9372062981116543303732) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 936845486160740400) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 11678031918) (lf 14765211674) (lf 102264984453258)) (node (lf 11953832472922519257092) (lf 1035926877187244062) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 193520556769312) (lf 9298239979323086733370) (lf 193520556769312) (lf 193520556769312)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3547567) (lf 82472901722126) (lf 1597603)) (node (lf 7046897705) (lf 1117010364392734806) (lf 107763951239216) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 102258474139692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 1022398488668962828) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 3539315) (lf 6125039689778361270292) (lf 42333143932939)) (node (lf 3959857203) (lf 123151745122332) (lf 14899970152) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 8855355985369596788782) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506990543024) (lf 1022425977399590938) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10182728842672787832836) (lf 95666571690014) (lf 999895884366217238) (lf 10182728842672787832836)) (node (lf 12550824107) (lf 1035951066443415580) (lf 12550824107) (lf 12550824107)) (node (lf 9076798001593970114710) (lf 1135020364117164086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 15235219512) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18144022421519) (lf 1026919680013271092) (lf 7969822190140798730272) (lf 18144022421519)) (node (lf 98531217821735768226848774) (lf 963872580610506782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714698912) (lf 139651667968076) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326223) (lf 999883789067042828) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3457359) (lf 999887087736193038) (lf 1237127)) (node (lf 24741897609229) (lf 17046683655) (lf 990906279579484216) (lf 24741897609229)) (node (lf 114912858300559) (lf 1026932871938015276) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 1022399588314824718) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 6936768486617095995412) (lf 81605370651179753903570950)) (node (lf 93091568007182266614972436) (lf 102258474139676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832787605) (lf 1008905279020384308) (lf 14832787605) (lf 14832787605)) (node (lf 2056439) (lf 1022435873407041568) (lf 2056439) (lf 2056439))) (node (node (lf 117657945956486) (lf 131948911771653) (lf 14765178902) (lf 117657945956486)) (node (lf 11658900734477227950124) (lf 1135043453861691420) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14564384921) (lf 1135039055815114806) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 15235334214) (lf 1007675) (lf 1007675))) (node (node (lf 10625756950164750401552) (lf 442373) (lf 118757993938976) (lf 10625756950164750401552)) (node (lf 7047028807) (lf 1008919572671741982) (lf 7047028807) (lf 7047028807)) (node (lf 1099008066820260036) (lf 139651802185806) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490079) (lf 90169349013516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3375457) (lf 6936804512115580141582) (lf 1187975)) (node (lf 11142328842871013457934) (lf 1117019159478976517) (lf 120958896373820) (lf 11142328842871013457934)) (node (lf 8781650092016033906830) (lf 16912449580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 1022401787740766228) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 95666437472284) (lf 990906277163565076) (lf 5435957261)) (node (lf 31339772796967) (lf 1135009369000722460) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269451923604) (lf 9298122882434240004148) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 124809335046180) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 125353251864620) (lf 999895884634652698) (lf 14563877015)) (node (lf 1450145) (lf 810743593928343582) (lf 1450145) (lf 1450145)) (node (lf 139103322218701) (lf 117660227125306) (lf 139103322218701) (lf 139103322218701)) (node (lf 9335178535360133824700) (lf 1859806) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894341157) (lf 12482723845) (lf 6936804524210208047140) (lf 55528894341157)) (node (lf 13758980291) (lf 1080987063388209182) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 131956697071716) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 999902480764993548) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 6124985643284297842702) (lf 1138821)) (node (lf 1035923583082487942) (lf 1144026464464650316) (lf 118758396592166) (lf 1035923583082487942)) (node (lf 121509793849485) (lf 1144009971319816236) (lf 121509793849485) (lf 121509793849485)) (node (lf 893003) (lf 9298194966416557129828) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3391851) (lf 6789077440436839301140) (lf 1812062219)) (node (lf 11215841098488869093392) (lf 126450682544156) (lf 14899789894) (lf 11215841098488869093392)) (node (lf 132505178595529) (lf 7600896323561772761134) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 1022431474689376278) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 131950321729564) (lf 7969714098252183502870) (lf 10134659219)) (node (lf 1116994424494424216) (lf 1008923970718318620) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122609976631495) (lf 1008908577555300406) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 124809335144496) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477275) (lf 1080959577006932014) (lf 6125057710773940551712) (lf 33537319477275)) (node (lf 13758931139) (lf 1144013269854748702) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212113) (lf 8855365009061525962828) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260681) (lf 666609717644263436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3260741) (lf 7674539167076483022862) (lf 172037)) (node (lf 11879653541) (lf 15301927012) (lf 118759067680816) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 138546787041324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 1022407284762116108) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 7969714097152671875092) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 138546786959388) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 123156980039726) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958515) (lf 138003608715290) (lf 958515) (lf 958515))) (node (node (lf 10268876947) (lf 102258473943045) (lf 999900282412793878) (lf 10268876947)) (node (lf 1548349) (lf 1144037459110920220) (lf 1548349) (lf 1548349)) (node (lf 53332287348761) (lf 1117010363385823286) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164280) (lf 124809335242812) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1288047087694561294) (lf 1116991672560844852) (lf 7969840204539308245024) (lf 1288047087694561294)) (node (lf 118211393151171) (lf 1116994970222805022) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 9150611993433217990732) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 6493974566855176880140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335879) (lf 3260753) (lf 6936714440123032567822) (lf 335879)) (node (lf 33538393350157) (lf 1035953267547095140) (lf 122060556140600) (lf 33538393350157)) (node (lf 131406606508239) (lf 1135019264605519916) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389500973) (lf 1022405085873045518) (lf 8389500973) (lf 8389500973))) (node (node (lf 783705509597364358) (lf 3441023) (lf 6936804515414115024916) (lf 783705509597364358)) (node (lf 103915996995733) (lf 442396) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836757) (lf 7600896326860307644468) (lf 14832836757) (lf 14832836757)) (node (lf 2056419) (lf 124805308022816) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 138547525812254) (lf 6493974574551758274586) (lf 2214797335)) (node (lf 16980091061) (lf 98959536521246) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043081) (lf 112162668904506) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 124808529248336) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 125353386082358) (lf 122056528953376) (lf 1335331)) (node (lf 5973352521) (lf 1135020364117164062) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 136353804124246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 91268860657676) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187973) (lf 3514795) (lf 999902480899211278) (lf 1187973)) (node (lf 11879702699) (lf 1144040758115811430) (lf 12617318460) (lf 11879702699)) (node (lf 62127843434573) (lf 1144037459110920236) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 1022413882368851988) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 9060139036) (lf 122060555845652) (lf 9731956877)) (node (lf 11437512781245968597014) (lf 1008918473160097820) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 65426915254343) (lf 131953475846196) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114405) (lf 15235055652) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 136348368306220) (lf 101165404979226) (lf 12416458905)) (node (lf 12416589985) (lf 963865983540641822) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862871) (lf 123157785346106) (lf 140202833862871) (lf 140202833862871)) (node (lf 210015244730486) (lf 6051171644292049518604) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 810740302977712260) (lf 1008908580038639674) (lf 103365099356196) (lf 810740302977712260)) (node (lf 927853687049044106) (lf 1080989262411497502) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454243913) (lf 131956831289446) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 7969885229540465754124) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 990910674673270796) (lf 548869)) (node (lf 1368103) (lf 1135009369605242938) (lf 14765293604) (lf 1368103)) (node (lf 59928551661581) (lf 1135033558256893982) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227529) (lf 138554572243056) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384593) (lf 3539301) (lf 108861181181966) (lf 1384593)) (node (lf 16040468655) (lf 2953035804) (lf 936856481612562500) (lf 16040468655)) (node (lf 53331750395921) (lf 1135039055815114796) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 1022435872601735188) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456909) (lf 117653515763719) (lf 5903651740395191353366) (lf 11879456909)) (node (lf 66524279136297) (lf 1144026463994478620) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104419557713690646) (lf 8486529193584326639668) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980549813) (lf 936839988602601510) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673631771) (lf 95661135872005) (lf 103364428267546) (lf 32437673631771)) (node (lf 5033746499) (lf 1116988373152940062) (lf 5033746499) (lf 5033746499)) (node (lf 139653010940118) (lf 138550948364346) (lf 139653010940118) (lf 139653010940118)) (node (lf 1148555360443678942) (lf 999877191997177868) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1204359) (lf 3440955) (lf 6051207674188580175886) (lf 1204359)) (node (lf 3825541159) (lf 1135020364721520718) (lf 6936804530807277813808) (lf 3825541159)) (node (lf 121510062301325) (lf 963869282075574316) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 9298240003512342544486) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3375473) (lf 6936669407425293664276) (lf 10403045515)) (node (lf 11879702673) (lf 98959536521244) (lf 14765654096) (lf 11879702673)) (node (lf 132505178579145) (lf 8855274920576303972398) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 10067140630) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 138547391594524) (lf 6789140491931134230550) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 15301640220) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804653068439) (lf 1026932871938015286) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 16845766704) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 98964972421172) (lf 747685506053357600) (lf 33537319477269)) (node (lf 47834058006599) (lf 125351036895262) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890961617) (lf 8855401037858544992332) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 999881590043754508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3227975) (lf 6125039686479826386958) (lf 1351813)) (node (lf 3959791659) (lf 16643981317) (lf 11812012080) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 12482723884) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1663147) (lf 1022435872064864268) (lf 1663147) (lf 1663147))) (node (node (lf 79174300680324) (lf 3219847) (lf 6493992585651732906004) (lf 79174300680324)) (node (lf 33538930286629) (lf 837768490630152220) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 138550143057966) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 1022408385615937568) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 117653515780103) (lf 107762206408726) (lf 47832447049751)) (node (lf 68723570860077) (lf 1080990361923141660) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691900407449987498008) (lf 16643981366) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905708437688) (lf 1022425980218163268) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53328528793629) (lf 102263641554998) (lf 7969876233336327274528) (lf 53328528793629)) (node (lf 8486466154191170060422) (lf 1008918473160097822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859747) (lf 9372026965513663807564) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 87970325725196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598021) (lf 3178841) (lf 7305658328797149446158) (lf 598021)) (node (lf 90673421238057828838834188) (lf 1117018060839911524) (lf 990900782289698876) (lf 90673421238057828838834188)) (node (lf 122609439662223) (lf 14362001452) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484325) (lf 1022435872199081998) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 8925921287) (lf 990895282047123476) (lf 1187857)) (node (lf 103915996881045) (lf 139646432886812) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 9297996781644673400884) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 1022408385884373028) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 8925921324) (lf 999887088541499418) (lf 5972893717)) (node (lf 17114292399) (lf 360478) (lf 17114292399) (lf 17114292399)) (node (lf 16711885001) (lf 9298077849736501100602) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347516) (lf 15235481688) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 136348368306230) (lf 7674593222366639472676) (lf 11476983971)) (node (lf 14564270279) (lf 15301640222) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 9372081014206750490710) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 96766418878476) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 14765096972) (lf 155659)) (node (lf 56628540203047) (lf 13690830855) (lf 96768163708966) (lf 56628540203047)) (node (lf 12249124497688531386380) (lf 1135043453861691422) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642281) (lf 139654889193596) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1646761) (lf 3457383) (lf 14765113358) (lf 1646761)) (node (lf 11745419407) (lf 102258473943068) (lf 14765555780) (lf 11745419407)) (node (lf 101553310987325458780586000) (lf 9297969756748374245422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 15234924564) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 229383) (lf 990876590483390486) (lf 14027202705)) (node (lf 11511308765289750265880) (lf 1026933971449659420) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441748119) (lf 9150620987438333214772) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 15235072038) (lf 2023543) (lf 2023543))) (node (node (lf 10403070090) (lf 918829990421299246) (lf 999917874867535898) (lf 10403070090)) (node (lf 14161600707) (lf 837768490630152222) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 8855464078357723643962) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 6051198665889813790732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3244349) (lf 7674521152677973508110) (lf 1597579)) (node (lf 7046766629) (lf 1026938371845161046) (lf 846773493948710960) (lf 7046766629)) (node (lf 130305886822541) (lf 1116991671687872556) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 9372081028500401651824) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 3482023) (lf 693635713455046676) (lf 13624369291)) (node (lf 1080961229026295952) (lf 113254932512796) (lf 14765719640) (lf 1080961229026295952)) (node (lf 132506252353737) (lf 112161863598126) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 1130491477735243802) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 8925839390) (lf 7305658333195195957270) (lf 7748434236364146507923)) (node (lf 12685107355) (lf 16912449564) (lf 12685107355) (lf 12685107355)) (node (lf 9076798002144061571222) (lf 1135019264605519926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1022431476971077688) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020865789331144716) (lf 927840488210939956) (lf 999895885037305888) (lf 10478020865789331144716)) (node (lf 98530627489893313900199942) (lf 139646432886814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764496) (lf 131955086458956) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211535) (lf 6936669403027247153164) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3457357) (lf 7674566188674247294990) (lf 319495)) (node (lf 12550758563) (lf 16912449543) (lf 103366441533496) (lf 12550758563)) (node (lf 12322920480632667160590) (lf 1135009369000722476) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389533805) (lf 124803965845516) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 3441021) (lf 6789149498030877360148) (lf 1171471)) (node (lf 64324987297813) (lf 1026919677798285340) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352197) (lf 9372080992216517935150) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 1022424878290599968) (lf 2007267) (lf 2007267))) (node (node (lf 83573018345606) (lf 1105950) (lf 114359276273686) (lf 83573018345606)) (node (lf 68723570810909) (lf 1117024657037197340) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272279) (lf 1135030259721961526) (lf 15101272279) (lf 15101272279)) (node (lf 136905573990584) (lf 1022435875957178438) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10625473221738958618640) (lf 113258623778870) (lf 990906277968871456) (lf 10625473221738958618640)) (node (lf 4899528773) (lf 1135019264605519902) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 131955220676686) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490077) (lf 7674584201973245181964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598057) (lf 3293529) (lf 7969786151448175050766) (lf 598057)) (node (lf 26941189316623) (lf 1144039658738401380) (lf 990910677894496316) (lf 26941189316623)) (node (lf 8781587041621250719886) (lf 15435874348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 15234875406) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 8925839388) (lf 107762072190996) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1026922976333217820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990910679371776148) (lf 113261777895476) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131109) (lf 1022424878559035428) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 360453) (lf 90170288537626) (lf 10268893333)) (node (lf 1548449) (lf 136347495268382) (lf 1548449) (lf 1548449)) (node (lf 9150593986187843141784) (lf 8855364999165921312826) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703804) (lf 1859804) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29140078338083) (lf 139646903238710) (lf 7674638258362913259556) (lf 29140078338083)) (node (lf 1663051) (lf 16912449566) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846502) (lf 138553498501216) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391789) (lf 990893082486964236) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 5682263785514463297550) (lf 548883)) (node (lf 783718705347707014) (lf 1080976069681348684) (lf 103365233573926) (lf 783718705347707014)) (node (lf 121510062301387) (lf 918829986595848236) (lf 121510062301387) (lf 121510062301387)) (node (lf 108807751488355205353373736) (lf 9298240000213807661152) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812045835) (lf 3260777) (lf 5682272796012252938260) (lf 1812045835)) (node (lf 1450033) (lf 245788) (lf 118760544075846) (lf 1450033)) (node (lf 132505178595533) (lf 1026916379263418414) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1022405086409916438) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 125351036682247) (lf 6493974572352735019030) (lf 1812111379)) (node (lf 16711622837) (lf 1135020364117164060) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 9372080995515052818484) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 1022431476434206768) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 1008901982968873006) (lf 122056126300186) (lf 102264984453258)) (node (lf 97926681079912863791333380) (lf 1080962874132037662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556703776) (lf 9298276008120105762874) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 6493947546356924235790) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 15033475168) (lf 108863462883376) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 112155286749228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 1022399588180606988) (lf 1958115) (lf 1958115))) (node (node (lf 24740957921293) (lf 3195253) (lf 6789122476433113088020) (lf 24740957921293)) (node (lf 3959873587) (lf 126450682658844) (lf 1818844) (lf 3959873587)) (node (lf 8855378520966094717072) (lf 9150503890549486485550) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974965) (lf 1022431474957811738) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 3624124421) (lf 96767089967126) (lf 10182836929063844724740)) (node (lf 12550824091) (lf 1080987063388209180) (lf 12550824091) (lf 12550824091)) (node (lf 1777753) (lf 14362001462) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 16845832248) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 17044242358287) (lf 1026919677798285319) (lf 999900283083882528) (lf 17044242358287)) (node (lf 118211393167559) (lf 12482723870) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976446263456) (lf 8855446073854818779212) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178773) (lf 693631315408535564) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3490127) (lf 87970459942926) (lf 1368199)) (node (lf 33538124898317) (lf 1026943867054456837) (lf 999913478834225208) (lf 33538124898317)) (node (lf 122609573945543) (lf 1035940071326973996) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 1130485979371716622) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 7674638249566820237332) (lf 81605370723237347941498886)) (node (lf 93091568025196665124454420) (lf 112155286749212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14161584277) (lf 1135006070465806388) (lf 14161584277) (lf 14161584277)) (node (lf 2023651) (lf 124809335013408) (lf 2023651) (lf 2023651))) (node (node (lf 117657878806662) (lf 131950321729566) (lf 122055857864726) (lf 117657878806662)) (node (lf 12685107381) (lf 1144050653250650140) (lf 12685107381) (lf 12685107381)) (node (lf 123709622509769) (lf 1135043453861691446) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 1022435876628267088) (lf 2072827) (lf 2072827))) (node (node (lf 15100813465) (lf 1089590) (lf 122060555943968) (lf 15100813465)) (node (lf 5436416069) (lf 1035941170838618142) (lf 5436416069) (lf 5436416069)) (node (lf 1099008066820260004) (lf 9298276019115222040654) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178785) (lf 6936723446222775697420) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253511) (lf 3408225) (lf 999900281875922958) (lf 1253511)) (node (lf 11142328842871013425166) (lf 1117019159478976519) (lf 14765490236) (lf 11142328842871013425166)) (node (lf 1712209) (lf 17046683692) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1022405086275698708) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 95666571690012) (lf 999913476418306068) (lf 3288604689)) (node (lf 31339772698647) (lf 1144016568389681180) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854576788) (lf 123157382692916) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852564533) (lf 124809469263908) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 126452763508780) (lf 96767358402586) (lf 10805780629)) (node (lf 12685090993) (lf 95661135872030) (lf 12685090993) (lf 12685090993)) (node (lf 16980353229) (lf 8855401027962940342330) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 2056414) (lf 2089087) (lf 2089087))) (node (node (lf 88253503491431971867082756) (lf 12483338298) (lf 7231952429390097743908) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 1135030259721961502) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755045) (lf 136354743648356) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 103363488743436) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 6936642382528994508814) (lf 1204357)) (node (lf 1035923583015338118) (lf 13825064965) (lf 122060555993126) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 98959670804524) (lf 121510062301381) (lf 121510062301381)) (node (lf 892971) (lf 9371981942711529554020) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3441003) (lf 999881590580625428) (lf 9597722763)) (node (lf 11216124826914795126800) (lf 131948911771676) (lf 13288407110) (lf 11216124826914795126800)) (node (lf 132506252353743) (lf 7896044228741662457902) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 1022435872735952918) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 136348368306204) (lf 990879889018322966) (lf 10403094675)) (node (lf 1531963) (lf 1035945568885194780) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 1135009369000722486) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 124806381764656) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 1116988374025961518) (lf 6789140497428692369440) (lf 15944730714125)) (node (lf 13758963909) (lf 102258474139678) (lf 13758963909) (lf 13758963909)) (node (lf 123710025212065) (lf 9150512914241415659596) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293449) (lf 81373255860236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3293509) (lf 990876589946519566) (lf 303109)) (node (lf 12416524453) (lf 15435874309) (lf 122060556075056) (lf 12416524453)) (node (lf 1695823) (lf 139646432886828) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 1022418279878557708) (lf 1859787) (lf 1859787))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 990879888884105236) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 139646432804892) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 125356003328046) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 124804905369626) (lf 974947) (lf 974947))) (node (node (lf 12147925139) (lf 102263507337246) (lf 101165136543766) (lf 12147925139)) (node (lf 33539064504365) (lf 1035953265466703900) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526963769417) (lf 15033172022) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466033208) (lf 138003474776124) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288046537603203086) (lf 1116991671687872519) (lf 990895282852429856) (lf 1288046537603203086)) (node (lf 127008023044291) (lf 1135009369000722462) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 9371972922318135263308) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 6936696424625011425292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598023) (lf 3342673) (lf 7231862345302922264590) (lf 598023)) (node (lf 33538124849165) (lf 1035953267681312868) (lf 14765457464) (lf 33538124849165)) (node (lf 122609573945487) (lf 1144026463994478636) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315497005) (lf 1130491476929937422) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 3473791) (lf 999900282278576148) (lf 927820697673220230)) (node (lf 99517816152213) (lf 123151745204252) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449541) (lf 102266661453876) (lf 16443449541) (lf 16443449541)) (node (lf 2056403) (lf 10738229280) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 139646903238686) (lf 6789122479731647971354) (lf 3825410071)) (node (lf 138551150198964) (lf 3624239134) (lf 138551150198964) (lf 138551150198964)) (node (lf 136903762043033) (lf 8265060181606887161914) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065756268) (lf 15235416144) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2617548835) (lf 126452763508790) (lf 14899478560) (lf 2617548835)) (node (lf 7047094345) (lf 1144027563506122782) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 138552827412566) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 6789194529629104635916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3375461) (lf 103363622961166) (lf 1253509)) (node (lf 97318524510351) (lf 1135039056419192944) (lf 999907982081310788) (lf 97318524510351)) (node (lf 62128917192783) (lf 1080989262411497516) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 1022418280415428628) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 102263507337244) (lf 14765162516) (lf 10805715087)) (node (lf 11437512780695877238806) (lf 1026932871938015260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 136351522422836) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 11006861348) (lf 2040053) (lf 2040053))) (node (node (lf 14563942553) (lf 138547391594540) (lf 7674692296060883664922) (lf 14563942553)) (node (lf 103366442483872) (lf 11677319198) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202833862863) (lf 125356808634426) (lf 140202833862863) (lf 140202833862863)) (node (lf 210015244730478) (lf 6124958620587021942796) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 1026913085091496068) (lf 1026922978548154426) (lf 107763145932836) (lf 1026913085091496068)) (node (lf 1679437) (lf 1117018059967332382) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 136354877866086) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506479) (lf 990900779068473356) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 118756651761676) (lf 90119)) (node (lf 30239724216359) (lf 1144016568860000314) (lf 14899511332) (lf 30239724216359)) (node (lf 12249124497688531386436) (lf 1144040757645852702) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454227497) (lf 139654083887216) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646737) (lf 3359079) (lf 114358739402766) (lf 1646737)) (node (lf 131403519221903) (lf 95660598870044) (lf 114362363281476) (lf 131403519221903)) (node (lf 62127843418129) (lf 1144052852273938476) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 124809334915092) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 117656804573212) (lf 6493947550754970746902) (lf 14026940557)) (node (lf 66524279136281) (lf 963883575726948380) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104419007622332438) (lf 8855464075059188760628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007269) (lf 1022431475763118118) (lf 2007269) (lf 2007269))) (node (node (lf 32437673615379) (lf 95666437537838) (lf 107762474844186) (lf 32437673615379)) (node (lf 13356277955) (lf 1135002771930857502) (lf 13356277955) (lf 13356277955)) (node (lf 139653010940110) (lf 139650460008506) (lf 139653010940110) (lf 139653010940110)) (node (lf 3162371) (lf 78074720927756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3473723) (lf 6493929531958414721038) (lf 1335431)) (node (lf 7046766631) (lf 14362001413) (lf 7231952435987167510576) (lf 7046766631)) (node (lf 130306155323533) (lf 12080021548) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 9298276032309361573990) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3408241) (lf 7674539170375017906196) (lf 11476787339)) (node (lf 16174686383) (lf 3624239132) (lf 14899871824) (lf 16174686383)) (node (lf 132506252353741) (lf 9150422825756193669166) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 15234940950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 138546786828295) (lf 6936714444521079078934) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 15435874332) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135804116066455) (lf 1035940071326974006) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 846777891659677752) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477261) (lf 837768495663366196) (lf 91270202834976) (lf 33537319477261)) (node (lf 56630151028807) (lf 126450682740766) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709890961569) (lf 123158993305676) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260685) (lf 82472767504396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1613957) (lf 3260743) (lf 6493974567954688507918) (lf 1613957)) (node (lf 3959808043) (lf 16644087928) (lf 7231970454783723536440) (lf 3959808043)) (node (lf 100949364581849158054887438) (lf 1008908577555300396) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9224444023323630321834) (lf 124809334849548) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918813498284261508) (lf 3375485) (lf 6936714443421567451156) (lf 918813498284261508)) (node (lf 33538930286613) (lf 918833285130780700) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 139649654702126) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1022413883174158368) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84022336846697872777953286) (lf 245765) (lf 999907978994302998) (lf 84022336846697872777953286)) (node (lf 68723570860061) (lf 1117019159478976540) (lf 68723570860061) (lf 68723570860061)) (node (lf 12691900403601495359512) (lf 16912449590) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121531563521802424) (lf 124809335308356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 53328528793625) (lf 112155286749189) (lf 107762877497376) (lf 53328528793625)) (node (lf 8486466157489772093574) (lf 1026932871938015262) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 9298276018015710412876) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 6125057699778824273932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3211609) (lf 7674593210272011567118) (lf 204817)) (node (lf 1433647) (lf 1117018059967332359) (lf 108864268189756) (lf 1433647)) (node (lf 131406606491791) (lf 1135024762163740716) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 124809334865934) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 136348368306183) (lf 999902481301864468) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 927843783054671900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482261) (lf 9371783757939645825076) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 1022413883442593828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 9060139052) (lf 87971265249306) (lf 3825475609)) (node (lf 17047175342) (lf 123151745122334) (lf 17047175342) (lf 17047175342)) (node (lf 16711884953) (lf 9371864826031473524794) (lf 16711884953) (lf 16711884953)) (node (lf 139104664395965) (lf 16846094424) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013854883) (lf 136348502523958) (lf 91270471270436) (lf 12013854883)) (node (lf 14027399365) (lf 15435874334) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 125359358771296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227943) (lf 6936804511016068513804) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 14899314700) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1026932871938015237) (lf 6936804525309719674918) (lf 88858040197222780681601030)) (node (lf 12249124496039062568972) (lf 1144050653250650142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108807456308923179341512744) (lf 8486529217773582450784) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767374980) (lf 3539303) (lf 122055320993806) (lf 7379454317793767374980)) (node (lf 16040452263) (lf 112155286552604) (lf 14899773508) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 918829986595913774) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 16845537300) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252850316) (lf 123151744991239) (lf 999883789738131478) (lf 7674638256168252850316)) (node (lf 11511308765289616048152) (lf 1035941170838618140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881991) (lf 9150666023434607001652) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 11141079078) (lf 8523817079) (lf 8523817079))) (node (node (lf 12483518610) (lf 927837189676056622) (lf 118757591285786) (lf 12483518610)) (node (lf 8338874188302428700867) (lf 927840484519739422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 9150611983537613340730) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3309885) (lf 990874390923231246) (lf 1335443)) (node (lf 3825606697) (lf 1035945571099918422) (lf 103365904662576) (lf 3825606697)) (node (lf 130306960629901) (lf 1135006070465789996) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 9372081032898448162936) (lf 2056429) (lf 2056429))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 84672327663636) (lf 7453250302387237781643)) (node (lf 1466419) (lf 117653515894812) (lf 14899937368) (lf 1466419)) (node (lf 132506252353681) (lf 8412634127599762243630) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919390896) (lf 1022418280818081818) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220629) (lf 9060057118) (lf 747680008495218710) (lf 1220629)) (node (lf 103916399648923) (lf 17046683676) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076770979996205891734) (lf 13825065014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050661371723990) (lf 1022435875017654328) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 18144022454295) (lf 12080021509) (lf 96767761055776) (lf 18144022454295)) (node (lf 98531217785703672605851654) (lf 918836583665713182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8302034753247350751392) (lf 136353133035596) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244303) (lf 7674539165976971395084) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3359055) (lf 7969714093854136991758) (lf 581639)) (node (lf 12550758539) (lf 17046683653) (lf 999907981276004408) (lf 12550758539)) (node (lf 114912858300615) (lf 1144016568389681196) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194637) (lf 15234859020) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863667727) (lf 3473789) (lf 91269397528596) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 1080962874132037660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352149) (lf 837768490630168628) (lf 14564352149) (lf 14564352149)) (node (lf 2007251) (lf 1022425977802244128) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 125353386082334) (lf 118757322850326) (lf 963853893275631750)) (node (lf 68723570745373) (lf 1135039055815114780) (lf 68723570745373) (lf 68723570745373)) (node (lf 14564384969) (lf 1117018059967332406) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 124809469542470) (lf 1024123) (lf 1024123))) (node (node (lf 87046200935750735069642768) (lf 113258757996598) (lf 999913477223612448) (lf 87046200935750735069642768)) (node (lf 5436416071) (lf 1144026463994478622) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 136353267253326) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359007) (lf 990882087370522636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869320014184452) (lf 3342681) (lf 999895883829346318) (lf 79791760605869320014184452)) (node (lf 25841409253391) (lf 1080990363332509798) (lf 118759872987196) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 16107044908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523751535) (lf 16845488142) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 2953019399) (lf 999907978860085268) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 1080966172666970140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854691476) (lf 9298086853637220974644) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131061) (lf 1022425978070679588) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 1089580) (lf 747682207518474266) (lf 10805780631)) (node (lf 1515697) (lf 138546786959390) (lf 1515697) (lf 1515697)) (node (lf 15101305037) (lf 9150512904345811009594) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054572732) (lf 2056412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 29140078370853) (lf 918836587491065914) (lf 792723701350400036) (lf 29140078370853)) (node (lf 5302231115) (lf 17046683678) (lf 5302231115) (lf 5302231115)) (node (lf 1071983720075411622) (lf 139653010145376) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440941) (lf 101164465455116) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548899) (lf 3178809) (lf 5903624714399380570126) (lf 548899)) (node (lf 8486285992611741450374) (lf 1117004866700378188) (lf 999907980068044838) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 11677319212) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 9372026976508780085344) (lf 909421) (lf 909421))) (node (node (lf 2885787659) (lf 3309929) (lf 5903633724897170210836) (lf 2885787659)) (node (lf 62125695688749) (lf 123151745007644) (lf 122060556255302) (lf 62125695688749)) (node (lf 114912858316945) (lf 1135002771930923054) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913489) (lf 1130491477466808342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 125353386082332) (lf 6789122477532624715798) (lf 3422724115)) (node (lf 16711622825) (lf 1144027563506122780) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 918836583665713206) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 936845487771353136) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 1026916381478387758) (lf 14899429402) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 1116991671687872542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1585320401054597152) (lf 9372080998813587701818) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211529) (lf 990873291277369356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3195205) (lf 6789095451536813932558) (lf 1089541)) (node (lf 11879653543) (lf 15301640197) (lf 990906279042613296) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 113254932594732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 1022401787203895308) (lf 2056431) (lf 2056431))) (node (node (lf 42333143965709) (lf 3277173) (lf 6936696429023057936404) (lf 42333143965709)) (node (lf 12550840499) (lf 131948911886364) (lf 1802344) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 9371864819434403758126) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958563) (lf 1022435873004388378) (lf 958563) (lf 958563))) (node (node (lf 10182836931263069331460) (lf 8925921310) (lf 6936804516513626652694) (lf 10182836931263069331460)) (node (lf 12550758555) (lf 1117015860944044060) (lf 12550758555) (lf 12550758555)) (node (lf 53332287348809) (lf 1026938369496236086) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 1022425979681292348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1288047087694594070) (lf 1035926879268028468) (lf 101165807632416) (lf 1288047087694594070)) (node (lf 127007486189767) (lf 1026922976333217822) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013430876934635680) (lf 8486529206778466173004) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195157) (lf 84671790792716) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3178833) (lf 6125057700878335901710) (lf 1630343)) (node (lf 33538393350181) (lf 1080987063388209157) (lf 114361557975096) (lf 33538393350181)) (node (lf 131405666967751) (lf 1080976068271767596) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 1022401787338113038) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198713999) (lf 3383707) (lf 999895884231999508) (lf 113811198713999)) (node (lf 103916265447603) (lf 113254932594716) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836805) (lf 1144013269854765108) (lf 14832836805) (lf 14832836805)) (node (lf 2023635) (lf 124809469231136) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 136348502523934) (lf 14899396630) (lf 1253401)) (node (lf 16980091067) (lf 1144052852273938460) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930391) (lf 1144052852273938486) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089211) (lf 124809335406672) (lf 2089211) (lf 2089211))) (node (node (lf 15100813457) (lf 123154362794038) (lf 120957017325600) (lf 15100813457)) (node (lf 5973286981) (lf 1080977167783411742) (lf 5973286981) (lf 5973286981)) (node (lf 1062975421309026468) (lf 125358687682646) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211553) (lf 7674593209172499939340) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384583) (lf 3473761) (lf 828740403741523982) (lf 1384583)) (node (lf 11142328842320922066958) (lf 1135033558861054054) (lf 122058408001596) (lf 11142328842320922066958)) (node (lf 44535523156041) (lf 1080987063388209196) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 1022407285298987028) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 98964972404764) (lf 114359142055956) (lf 5436088337)) (node (lf 11437512781245968695334) (lf 927853678659469340) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1761367) (lf 125356405981236) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566708) (lf 124805576458276) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12416393365) (lf 126452897726508) (lf 990893083426488346) (lf 12416393365)) (node (lf 12685090977) (lf 837765192095219742) (lf 12685090977) (lf 12685090977)) (node (lf 138553499295948) (lf 9150548933142830039098) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141422) (lf 1859688) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88255274378863047984037892) (lf 12483354682) (lf 101166076067876) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 1144037459110920222) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 138553766936676) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408175) (lf 107761535320076) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 7674512145478718750734) (lf 1335429)) (node (lf 1384489) (lf 13825515598) (lf 14765309990) (lf 1384489)) (node (lf 130306155323589) (lf 837768490630152236) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 9298240002412830916708) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 3457387) (lf 82473304375316) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 136347495153692) (lf 972891875701358672) (lf 11216124826914795094032)) (node (lf 123709085573265) (lf 102266258800686) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 124809334931478) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 136347495137287) (lf 999887088273063958) (lf 12013707411)) (node (lf 11585104750433446281258) (lf 1117010363385823260) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 118211661586583) (lf 1144016568389681206) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 11811971120) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025429) (lf 1135002772535476270) (lf 6936714450018637217824) (lf 33537051025429)) (node (lf 15369609413) (lf 112155286749214) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179345) (lf 9371873843126332932172) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 5903633720499123699724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3342661) (lf 693632414920163342) (lf 565253)) (node (lf 12416589993) (lf 16107044869) (lf 120958091067440) (lf 12416589993)) (node (lf 44535523139599) (lf 918836583665713196) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859755) (lf 1022420478901846028) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 999887088138846228) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 11677319196) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 126455514972206) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 15234973722) (lf 974899) (lf 974899))) (node (node (lf 12147957909) (lf 102258473943047) (lf 990895282181341206) (lf 12147957909)) (node (lf 33539064504349) (lf 1080989262411497500) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526963769369) (lf 15301640246) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775325369) (lf 124807187071036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1318945) (lf 1135006071070359604) (lf 999902482107170848) (lf 1318945)) (node (lf 127008023109831) (lf 1144016568389681182) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876195) (lf 8855473095452583051340) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 7674566187574735667212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139269) (lf 3408215) (lf 7305649321597894688782) (lf 139269)) (node (lf 59927477723149) (lf 1080989263820882020) (lf 14899675192) (lf 59927477723149)) (node (lf 131405666967695) (lf 13825065004) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 1022413881966198798) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 101165002326036) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 131948911968284) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564237461) (lf 8264979113515059462196) (lf 14564237461) (lf 14564237461)) (node (lf 2056371) (lf 15235022880) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 95666437472300) (lf 6936696432321592819738) (lf 5972893719)) (node (lf 1532079) (lf 102258474057758) (lf 1532079) (lf 1532079)) (node (lf 15101272265) (lf 8412634134196832010298) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347516) (lf 124809335472216) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11208532131) (lf 126452897726518) (lf 10738270240) (lf 11208532131)) (node (lf 7047159881) (lf 14362001438) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 139652339056726) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 7674638245168773726220) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3391845) (lf 7674728318260832927758) (lf 1384581)) (node (lf 11879702695) (lf 1144046255673950320) (lf 108864805060676) (lf 11879702695)) (node (lf 53331750412305) (lf 1080990361923141676) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 1022420479438716948) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 112159112134684) (lf 122055723646996) (lf 11879456911)) (node (lf 1515577) (lf 1080976068271767580) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 138550545711156) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 16845668388) (lf 16712114357) (lf 16712114357))) (node (node (lf 14564139161) (lf 139646903238700) (lf 7969840201240773361690) (lf 14564139161)) (node (lf 1597507) (lf 1008901980485435422) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 126456320278586) (lf 140202699579599) (lf 140202699579599)) (node (lf 1720444884832141422) (lf 6493893502061884063756) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412526037914533249156) (lf 1035930177802911802) (lf 999913477492047908) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 1144039658134208542) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 138553901154406) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522863) (lf 108861046964236) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p37072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ef40ce915e9f5b065c0d18faca81f091c159940d863e4c1e98388208a17142c37353cd808601149e6540b906623843bf48838ea6091c18f480d910622b44065409841a479a3f7c88111821fbaa03c5e327be0c7aa02c63b0d5d4fc69a18826a6b315e42da42758cf21c7c106935904e91fd646b87f4a087088478440c180de4fc40604fb98d0a12743544f7b9f7201040228f7b01de410a7dcc041008a03a40738fb8a80707cc8f054018d0217b29ffc7270aae1d0a9f1c687054e1aaa9eac5bf0df6174a9e6c31505d93b6645688829d7715842784ead8cea17823ccc8b90f3201ba74bc48f279a01ba749c06f27aa07d2734c8811182233272cc27f042d15269f185489cab3a4c7348e590a4606bc72a4e93836606c474985231d75397676c8ead1cba148c0da8e96a7fb21943e0c8c30f8115ae2b5808ea7f73aa417a8f10a7c34f843e253f990ce1ede46287b6a7ef30c41a08c4ea7eb15dc7b753f380de02ec9f8d3dd0f2d4fbe3ec81d2a7db044c0a4533782e605323d1c1cd266e1e8a9f5c3c508e54fa6257808ea7cf236c409c8c1102522c646088b10d8d21a645c8868a7cb1f543d5c8c30f554f8e43493e191721f629efc88d104d4f7646287a28d9718dc36586aaa7b70d141a089608d971b2c36993d986de1d129ebc10b011d28ee51d8a39011d4f563ee8796a7a74b6440853d18a961e6e037879b10d54f369e68798a79f21a49e6c8b910b11f7e45c87de94db29ac536808ea7970404047419182fe023a0c7c1910052063a27ac2ab0552023a276c4ed0d9e13d29e4c1c50b294f1e3a98878a76b1c849da53478eaa4d1a430c8c110c14f16338847b0c52226c22253c390f621529e0c17f047e4efe086808ea77b20cc415488d915a22329a6c75326994eee46a88210ef31d443bc86bf063d4ee697d88c690eb232c43a53b7918e213e46b884ea6a716ec9a953b5828a0bf29d9c3ab0bc14ec6052818c8edb19843b653af8cba02e497953ad8fb64eae3cd806ea7531f6440dc8b910354e9e06790909137226c4658850903f21c440f53958a9a4e523c9c7930fd54e9633186a8a7471a1c357489f913e18a29d0c6830f094e7e0a29156a73b1cac3c2539b87564a6a3c5c78b11914e6623d86a2a72f0e7c2185395898214b29c9c6d10dca13ba3bec7510ef94e46043808b03b14e3e33d877c896f12dc42748798e361dea3c7c78f10f14e360918154a71719bc45753898aee4ad29c3c70309dd208e32d88228a63130c26280348a5714c436b852aa70b19f4457538387f20fdc01a53818ea21c5c33a87788bcb16ec2f2537f8b821a2c1df872d0be14df62e085c5042d22663c988990c514dee31482711136232c3fb47658eca4de631488c711ae22629bbc3f507e600d29bac03103194dce44588daa6e3170c2e28034a6df1c643bb484d915a21322b9c5730cd21dc29b6c65108f60fbc05c840ca6d71e4c46a8778a6d31a849b3c8c91196229a9b2d2c311494d8e32893550d424d863fa88d711494d7e3378776a6bb199c323535b8b7e1c0433285d490471d8c463879311aa1dda3ffc2970d451e369a288d4888716ec41188270f161e343fb8889113e09dc2f284430c511e463c887fea6b3178c9abc7f911172304445535584860a5c13852c7a58e18a29a9c3ab0bc94d463bf934fa68209c29a6c2b5063d4d2e30e86270d4609ac2245349848e0ad419347778ea21dda9a3c5710e061daa9a2c8d7118d4d0e45687faa6831fec45688dc829f038c07080290106053a99fc30d00de20743cdc8a30f354cf61c383c285e3011411a81df03fd0b9e17386d105e14cee02a823704fe085299cc7b7266f23143eb533581de0732090c121023e1b9a062c6870196031433180a30496191a22bc3e308ae12d2999c5090a221b9a998c04302ee023a997c5c10bce191a996c1df03f91186228859f09650e2e230838b07814cae1f083e308614ca634583f10c8d4c8602a9320a64f04740a05325801e000411581f4a64704740bb8140a643086401983c4a63f148428d86e6a63b0f8c22a84b8a637477c34e91d0a6330dbc8d753178b821d5c39486e6a62b0cb40c55313808203123eec8c50fb94c4611a805503be0862987c27f261b015411b821a9083230c420530b8946023a984c327037a1f4641188cb0fa14c1e3c99305918e1d92981c0cf03714c063aa86650e021db297fc3170632023a457c7510e361dfa30cc6190eca231c3c98821115e0c7c31286c68c33186430e86c7063e22c44608824a5ef1d4497b92e8a5fb4b54313840ea5f7235c41052f98ea20ad438d832725ef4b6c3bc52f5a5c6164225bc8d710e512c62588087096d4bce23c92f187de1032977c4790b294b5632e92d4a59f16e437a8657259d4bb615b82eea5d716fc2e952e98ea206141a1824506454b9e18a82eaa5cb0fa43a152e3a58621ca3b7c7550edd4b862df839f0bb54b7e379865b06961d7a96ec7510ef61df435a86170ebd4b5e3a8818525ae1e4c46387610d6a1aec3bd832125b7236496cc8cb10454b5e3a8882111aa0c8435f877aa5ab02e413252d385660c7a968c7550ed94b3e0f985cea59b11e42c848578f56230c42b52cb8ea219f412192c98ef218a446c92c79196226a962c2b506494b0e46b88d4a5831e3c46f52bf817206aa95ec38b07914aee1f783ab0889) (ReplayFast.packedGroup 6 0x228c44a4805914620123d8c8a30f61216e451885a908f228c42348459172224a41cc8b910711f9e45c87e68f8b22e43e247b991721ee2419c8b91089203e419880e8fe720cc3f947d390f61f4a3e6c87b0f992276456889e912f22b44554881918222fa405c8c1101520fe4608880906320c441f486f906221ba42ec83110b92126418884890e321c444b482f90e220ba403c871100d1f8643887e08f3f23143cf4837918a20da3c3c8c30f0d1f9646187e48def22dc37b479f916a1bda363c8b30d8d18a645086288f3b2274314406f8f3e01ba3cbc79d00dd1e563cb806e8f131e5403740198f120062415c82b106623843bb538f8ea24e3a18fc753063d0c9e3a9832686431d4c19043258ea60c923aec74f0eb91d8e3a787628b9b16e42e645cf8b72173aa04c05128114cde0299336a133125484c50198cc640623b6c7550ed94e863ab93a0a73b1d5c9ce5435820a4c4a99ec05726794e36029938c8ae71d542b954338cf64dba1c5c05707154cb611a932ca647010c991532780864c9aa18c09f2625085602a8214842f015410b421980aa086210ec05504390f1602b83c48793015c1e443c380ae0f0a1e0c05707810f1e02b83c6a57b015c95e47858eae1e1210dc055043507f602281fc8193010406441e98b8a07a21c7c5c3071d0506021814081bf014406f40e380a2038a2f8c5c10be10546029815082ab014c0aa415380a6054a070c05101c1036e02880da81bb014406e40c78082031a065c04101950536029814c8bab16fc2ea45d98b7e17622f7c5c10bdd17b62e085ec8bd717042f541fb808a07ea101c045040507fe02281fe8403011410043a1808e0e8219cc75906714b7e3a792de8baf16fc2eb45db8b7e176a3b9c7550ee51dc63aa87708ed71d543b5540d80a250329abc74f26ad4f5632f93d4a6fb01549be489b913618a2a17c25b04ae3f4aa16c361031d50ae29c90888f0f1e1c00c542981b6029c054c0a90c8d509e8b891a7036241a2a12d09303624662a11c20d028a44c2882c539229d3e7e7cf9097033a4412a10c6e7025a503aa0dd1c124d6163c937540f8c7e18f40579370a58300c401483fa90ab11442cd84b28eff1d4433d84490efe4b0442a540d8202114ca04540b8d9a1b543a1540981520372a03c2b10ea21bd40f982cf2816203a9f5c67d019e22bc9a08276a79b1bec3a1536b8cae07cc13053578ea238329a8c3ef08f21122972c6fd0ace1d1a6f1c7170e32378a2e9c6fb25ca174a983d17503323f92982d0df032e45ea8afc7270a5a1b3c3a3511d8e4e1bf42a88746a1df00b41fc93ea9d771304278474d8dfa3aea3a5c74b0d921d322b5c5690ad543360cb81a31f6142ce37e84d10dcd426634283f108dd417e87d81a32011417687a9021088243ba828d163223a06d4828505b804600940c650198d0a125435749ff8dfa15943a149b78d0a128435749ad862a0b9a104d3e3041125763a7930691ab235c46a88ae84130824464c6ff062a4f3443ac6d90e891fee2dd86790e3e41722cbc97512ca257c4b485bb0cf21c7c1068247280d110e2cb887511910826525820920b61d3c02393d500e2007c03f9019042a50044ae89831366269c4db8653048e0ad418f820d0e3e19e44138443115a1fec4d6495d80e201fc00f8a4b0412416c80c821528021d3c02393d512ba196c4ff899713fa296c12192d3041a1c7c33c8827088622b451187fb8ff61a14a10827093ff292c104905b2032257432d82b10de61d3c4ff8989048a50324ffca4b0412416c80c895d003e196c379807100fe08543a7940f03e65004022940913fd2576104895ca0bb08342f1505ba7b6269c1a58968a0b319f4812c74f22bd406e0b1933e9043010c023941a8f271e4c4105019841240624aec6f30e9e011c9ea895f12d225744b9450d8d9e14343a35019934a1d3c02393d50de6270c4ec898712bb4b4c32993068413082437f82b7279924de9ab8270841301c403f801f00fa0854a00804500821d3c02393d5003a1cc41b0814d12ba082438d893720320d2c4c189b70cfa090c106901b1f8e096c9a8501b848619f412b9350a033006c03d807101b6010c022895f12c224b44ba820d23ce0b1416590cd203642641b881b3216524de02393d500fe007c038821528020d844ae874f126e265c4d9897325be3dee33e871b26d6231a49bc04727aa01fc00f8071042a50041b0895d0e363dec4cc867d126d3dee38d8675126d29ee40482cf05fe1d1249bc74f26d61bc4329874f2609239637886530ebf1d3c3af4209808a0d844ae801d00fa01c40a6801b00f6036c03f801f042a1d3c02180370042011c04089d911ca26944c38965126e2774329867d0696090c0f98717284a082453d8685139a0f0c067905b20ba409482f901906da0da40ac83cd1ef64cfc82c4a7ba6d6508a4aec01d00fa01c40a6801b00f6036c03f801f042a01144d189c114d627b44ae897f14f60d2c0f9820d284950062e09400a84b4784891905706da06cc8cd54238fd60984a10c2950d55507e8f9912705ea47823f8c8ad0fe150768fd90e905924932a0dc56109d950660ce8eaa8ec31d3c3b052d3848e4b4aa00c7252801505e14a8270a82b4304a09cfc5033a459aa08c1f323f54eee342849d0d5d4d1634086aaa2bf1d7c9a293ba90a722b44294fbd9f5a)) (q (ReplayFast.packedGroup 6 0x11e46b055498e1e5492aa3c70b0dcd551643c8d42aa8702e420755418d1654fe39683bf0bd554f6393953b8aa21d0aa9cc1f30dea1732a9bc341116554d633e877caa671c1496855318e2222c2a97c70506b64b42a96c1f3059d54ae39195298ac21d0aa93d31f08d94d8e3c5875e865f0cbc3735303841a4ed2521d3830c8d23566a18be926062ca41b08e070e3628fc52193631bd215bc6d6865911aa380c37595258eba1e343bd48d5a6062fa45218a3f1652350c1b08e070e364d8c6f485612a4623546ec5363838a1dec8ee88df06e20db41b9878f24be49e492193c90b2608bc0b5834f08ea0f6c9b153ed8aa21bf42608727223a14b4373831927d9548e2b086fd0e4e1d0aa8dc70925d5546604e8034aa0f033c13a53039c0a5464a8393030b32350c5f48e071bb21c6ca918e030dd61dec46c878b2a361d72a91cb2911ab051438d952119f60ac4a91881305f20bfc2b786fd1b5a1d1c32c8725292e37ec463867511a9548e46688db292e185c4575521862a1d2aa8fc2b5068e5352665c67d1995547639286feaa33541c98185991a8615e47038e051b9a544c46c878b16525464a8dc6590ade36b2a8cd49719f6545c70186eb0eb9545e39386fea92f1bcca4b5515869e31baa89c67b115d541e981857b0afa38146a18be91bb237340a283612a0d544639186feaa0f360415a8be916520d1c0c2832110521f4c0de80cf06c63302a77c2b529dd1bfe37f9506aa1f05b40a6550d856e0ce2981ce0526061614a84cd431c0e21e446c878b2a12380c375875d2a17196c63755098e4e2ca437e85512a0233eca83c3150e9154169b987faaa071cb42f652c58cfe4b12a80c34d0de61d82a7fc245068a4d32a7ec8810e7953ee067867f04e553e641687b902614c0e9818be8a75b4eb40e654f7856a4ed2a7ac38709e153ce067867f26a153c63759450a9df0ac467052e78dfe4b9a981cd431bd2381459481c50e9e0d841b18d81198206149a488290fa64c0c0db8dcd028a15fc6ec54ed856a0c82a75c17302a553a608184349a2353a4688833f1b2553a61a6834719c1539e33381fca9cb0fc42c154e38472086aa70c08501120762a6fc17b29bb0764042831aa9b7021c1d054d9898213baa6bc083097553560c28320a9a70adc17554d1865a063aa67c16f029953363db8794a997091419154c98d26191aa63c2b70dcd531646c94c38f161d72a60c6530de21d72a5fc24f0a6152f60509312a97723440d5c7cd035552e639486890f0952de18a8744a96b00ac16054b3874617aaa58c78d0ebd52be34685eaa95b1be439286652602501c2ea835b062e078c0fd54ab870e0f02a54d45108f250eea1d88d0a94f06bc28154a58ebe4ee419054a3819e41e2a50c6890e520f942f5549f8d121ca42f5549d898213aaa4dc3a109d552660f38214a92f0d343af54958726524e418806ea9231994380876aa91f1bb42e548bb910e22eaa46d1d3239213f4890548b85fe0ba2a2fc66528bd522605280daa90f1bf42b28746a90b1e2c45e548388b24a6a3b2c3ef0ec95206091947f82e20532a3ed35528f700c41e1547983ae4bfaa3bc6ed0bea1ceaa3ac8070f2d51ce0bb8140a8e307cc53d546f814a038aa36c121028151ae8ef91d30e6e46daa34c797100e0a7a877d0ef2571519e2b785b6a8cb196c3af54638f821e22a30c70725d5517e38092eaa8bb15743a553978cce4e5aa2dc0a501b9516634894578e461e12a2ac5610e95140638e850111b50a8e15282a3011d140643085010a6a1d2aa29c69127394afe0e292bea8a319643ae544f8cce1c1c1cf92ea916f11e445b544d86ae4c02a25c665268d51262fa92b8a88f040407054458cd24b42a21c68f2739510633485750ed550fe08581d8a87b143c2b6543b8f1e1642a1cc68f0afa1e123b2c74f048e0d1c3b25437a32e06bc8ab54298476080aa03c6f90e894fb6092814ca78b0f0c018814ca767048c0a65363a4864a9c07c8797100e0a829aac52b0a5213240a6534b848e0c9a98cc23b03f54c560d991dca6131c8c96bc68f0f094b4e07f80e0a58b090c44e446b8c7211aa95dd21b0bbe4a52877d25f0e6e4aba7d6c38707893ab696388889cbb1c64a034a7b8dea29ea060c039018139661f793c49cab19fc9a548d78ea64c2230cc74f0c31232e0289428918b008c87748c39caa3972411c74f1045230614b9362818b010406245d38b7e174a13ac5bb04e922fe38e93b291730d1c96b48b78cee4aea42ac41510a9143636b850c916b06947d648b38ea64b4a456c04b27d922ae2dd8eac9147015472c48a18ce64d520a7c053029d21e63a8887888c30fac230489f86e24c6244ac09f26290c8e3a983228b9716e42e54131807604c22f0c5bb0bc107de01e81f683eb00f40fa4395807e0e521c9c03f07250e5e01f8396817f00e405f40bb807202ea05ec0390179052e025814a8293012c0a441478096051a09ac03b0269034602480d081ab012406a40d38092034a108c04d0421083e026820e826f00ec09b4399807e0e62109c04d042504ce01d813291271d4c96243af809e0eba1d8c04f07610eb602783ac8767013c1d9477b8ea21dea2f1c5bb0bc51fb646587ec9097232c425487f919621fa443c8d7110d1f3e46b87ce8033228c00c483b914620ea3f4c8a30fd11e9e45187a690f7) (q (ReplayFast.packedGroup 6 0x4c4483180590dfa580483c90932d231c1c37e96950e6e420c4de84e90592408aaddc1732b755a3e02690692622418c0279085011a0224b4790890a2e0f140188150ad1f0134834823920f2424c04480590a6a1cdc3a589bd0592408c293c11b0281016602790852d1e0164293817102e641e4844873721250166161800900b2149c09f85e72046219c3db81348a4f149c385804d20d2013c8428e6f1cda5a422f3c05900ba05bc0b990552112179c2a55697809e421402c805d09ee145c2a390888a4f149c027908507ca0f84045870b09e21304473c4c502a1149e045870b009e42147378e6d0236149c83c82d911cd149e027908507ca023404580870e16149ab4ac7370b92299ab49c83b10d526d616485c913695a460a88031024e17a41e25689824e0532293c04d20d2013c8428e6f1cda149c10c802f03ce239e28f81508a4f42240269069009e42140298e6f1cda17a4b449093024e1cdc0a888e70772023a28fc51f0a4e1b9ab47c52321214c86045808926415a3611c8218ad17046c0b68150ad1317a43a145e7809a41a402790851cde39b42c6858f210e42441f184552b6e148c1c583c7006200cc2f381510112020c10a931d0966198c35582792ced5a1e0b6817120460b2483c568583be07eaa20c70328815a0e0ba8140ad0345a47e5819d218d59fe0bc93268b971bb42e551f99fe647e412c922aa9d3042ca74567d8cc612acb3dc103086d59e607e9488acef1a9c3528646a9fb53f446d56758d620dec3a556738b821cb4aa3567189e210ac277566f8cc254ce1ac9532aa8f1304aa354b1a9621dda359c4f50d631acc31586b0acdb4bfc3a5566b8cc6129c35448bf8b7622fab34c6f90ed9599e3898539290b1d74a428738accb051488f566382e2054ab30c887118d597e46788970d3d59761df872d0a514fbe3cc93eeacb70fbc22256598c061ce2b2bc70325a159562ba8770a653170499452e18e0e4b82401c0f1053602ec9ee880291771ce445d85e0aca71ddc311831eaca31cec44088a8ac9f1cb42f5564d8d021aa2b25c683273959262be94b8ac8f15f4984564589d613b436b84c52c8751cc3a356418dae1d0ab1fc3ab286623744298444ac7b0e4420346e98d761ad435c86e91026218417c850305fe14d43a3563b86b61dbab1cc66f0c9e120c34f5637848a0c7ab1ac6692a5d58ce1cf93d4ac5f19bc38786032c5d58c6381876eac5f58643bb54bf8dca5814a5f8338a917237446d8ed91102173439d81eb291558b636c82e8ac5719343b15623ac462372b14c87f114d5676ace88daac4f180c2e688bd0e75172e30185ca99171bac3798c8a917b21fc45e5625868e1d8ab11c8970d415886326875cac3f1bcc1a0875eac3b4d943bb561b8c9a1bcc3ae5619a6ca1a7ab0bc4b1097604042395615821616ac0ec561382e21d0439f961182a2049e09381250dcd583e04e80fb2625583600a800d0882034c1d6960b90921ecab04c113026910ee3158639086910ce21d86310865581e217841b0c8d581615e824d0671580e09883090f7b207c3de42118bbe0842b00c17104720c6aaffc7e5041e099c06d55fd81de00e402581130f2a1edcafc55fb805e00ac0c955f9834604ca1ccc8370732171c10155f7822a065c09955f58e12176aaf9c8490f9511c61c0839288d711ac23855f18b1e4abaaf7c0890ad957b608684baabd7020c2b652bba5764ac2af4c4250975579e08384b8abcb573425d55e3828e004e009820eabc31bf4aefc7230e89577636486d709dd576e3158639086d1efe41887beabb305f42b655d78d3a4ae2aeac08d010a12e2ae9c5f3072957460919336a6d319349b455cf87a61e62ae6c417084e191aae5c22b007a012c0ae93aaab9315b437e87250dcd137626684dd0dcd571e01680c6ab8b04a437355c3822604caae0c1e303fd56fe16e81408fc308d410a47a980d601a403681f50fc21ef43d495bd8262003405d55bb8a2e0542adcc115033a04caadbc4550a460f02adac09f018d56ce055818c8f5b024c06980bd27ba1eb2ad8c1312ada052206ac09301a956be04e80fb01b91de696192fb0ef156b644e882711ba1de2ad5c6bd0d8656a63bb95a7a5b60c7aad2c107018d568e11d81fea6d34da43ae556ba70655aaad0c1b302b6565408c87af0f8a0522acfc3db0b1e03dc74b559d91021ceaacdc70b0a6213c235fc6bf063d566608c8146ab2f03ac07491a8ab2b026c069559381ee03b482355918f8a051aac7c3db1eb556363cb88710c29562e36c86e50a59562612382729f5b0f847d655879102236aac2c1dd03e9560e74582cb1ded56063be957fa5c616529f5c20d27d555f61a7957b8cb61d8aabcc78d0ec555de23285f0aaeb040c065557382de054aab8c0fd01c155be098956d8f6e1f0aab5c68b0c8d55a604f818caa7f03ec06548d591aa15c446a83611c0e16142c38b291bd207141ab8d430e3654f4701953f2acf0d7c660556599f60d24637553fa60237cc37685b90ef6237446f8ed90f1e1654381857525a236b4637862b0c924b2c1ff85cb0bea54fc6fd553d8df254f246ac8d51c09558e33e8776aac3202c168555fa5a255763198338aab71bac3b055598f4e1eeaaaad3ab2aa9555e387877aaaab21ac2a355538cb21d8aaa8c12302a1553e15882f8aa9b051417c554b9ada) (ReplayFast.packedGroup 6 0x215e42b848caf570b2409b57a9820e1094ada57a783623e22bd2c8050fb502ae05680ab0c8d5e8e08584baaebf041cbaf57a1857200d2bcfc41f0ba20e82bcec50f0b051f860ef87e0af37117408084b2af331a141f897978cc6191a9ebc16f27ad4f4e15a82fd27a60c7aa63c759298d5e5615c82bb27055e4e13e979181fe232abc7c3ef080d5e3636786d70e8d143629587270a1a14a2bc5c3e307851a463ab86910f0a1b5432353478cc24d1abc4c7ab0f82034c0068146abd7021caf557878ce609cabc2c76f0df21c1467e451f8cca147abc1c6330ee55e0637994b0aeff0adc1aa92e6aef30d1457545cf919e3b642e741b9aef206e2bbec16f27655dee07e945aaef31f4c46f577789fa499abbac10328615dce37594b0aee31a042f555c382b2570abb7c52302a15db632f85d4ab8b04acae2576b81265daa970c66725c15dae07380bcaed300fc1ea93aaaecf0f94047571981365c62b94c15b2e515ab6b568dfaaecb013c9f7576387c611641e0576188ca56ba9fcc13327f2151abafc421018d5d762ce818f06c21612badc45d02020372acdc029004a0074017959aaeb30b0c09a575782fa5c32baac5dd04315d4e0149312aea34f840e8574f833a5d02ba6c42b018d5ac6b5881cc8a9315240e9574b8206031aba4c1312e8f4ce40e6574582064c4aba1c0f3080602f2ba0c09501795cfe07083630b115cf60a3830d2e77207c3e457398126039c06957378cbe1aaab9ac1cd27520c32b99c3e507815cc63eb81d2ae5f0fac2d5856cab9f013cae7572d803a0094047572b8036008c04747bd8f7a04dab94c04b035e4eb2b93c00d01795c960a086fd02415c8e393872507895c860278381292957de0b095f6ae3f0b84991571d8142028c323570f8a265c3a004c03b03a61f5c3ec87b70f320024099571b81ee03b48245685846a5a12b8cc44101a55c5e0da826d01a15c560da9594adcb00ecb725713807605941ed96e4ae2315c4b18570f82e65542b86c0410206023a229c45308be191ab85c3cd07020eb41c9883710855b8623583f108d2576c34996e0ae131bac3af54438afe510a143c65f1f7109f613e82870c8d5c1e27e8148ae0b041c20b80a3018d5c0e2ce81d8ae031e5cb7fc81f06115bf609993f90a85239e28e88e6adf7118ca0456f988ca516ab7bc4c10aa21bf427856f5908e4eac00283acade7073c99c8132ade30f8423294aaaddf0a0410b802b01bd5bb601f83d727553e2604d80d0916b22d47c4819b1f215b7eb6f81a7033638da751c4fd1d455bae2e6887f11114dc60529370ab4303a4ad056d79d6e163c75a4f29adae3ba479482cb1cf95ba60748e62ada70b1c0b181309a13056408981469a0f17cc6e04d058b7e17046828d090bf2341a821d6d320863bdab73c16902c23a12b72d3ab0f7604cab71c0fb2dc3027406d56df9d62066471f56dda7561cdc40e830eadb7025405d55a38b7e1714ad156d981f203ac7314d0f8aea0e82686cd0f1a195b5eb6b8e7f058a39dab6bc2c705923baab6ac101013a109406356d3845a089c7724eed807e00f47764e9383ba3a4ab68d6d1034a066c73956d19cfe065c75856cfad9e1e52b57c0ef01ee390a59bd6af166d56f63cc87950f4a1edcade56cf8f6e04dab62d6c51c7e068c73f56c5834a5b12b66c02300e6031ab65c2e303fd5b267ad858f1ec55b1e04e80dead8b069c719569d87ca5a72b61cf590b1e3d82b60ce850b1e3a0ab5fced1032e3ad2b5ece8109fa39c2b5dc84d08195ae6af48f769cd709b4735562f8c9658baaf4c5bf0b8257a2b5bc5a90ed55a863e68828a7fb05249fe8542abd357a4b5096b58bf2180c59e4d0f8be6343a293c16d0a4d5ace3d580d0ad631f543e0814683ff16fc2e281fead5f16fc2e08b330bea2cc2709d6ad1c1e180c70956ad8bea17e47084809a5f62022b55c029018d3b362e48eccad53056c0a456a780520502b52c6d50dc217042e1852f0a5a11541e156a39eee3d9439b8f32ad4316fc2e08b450bea2cfab4fc45d2b5d21c64388796ad3b17042e1850f07895a6e9ee80baad3323dc47c808e91e723cc47a808ead2f3d947ae858f1dbd5a5620e968787ce0e82b09c2f51d2917a602185e8abd316fc2e08b4d96822d342f98b46ab770f9c083842109750c8646c92d90641391e72381a31d0d4c8676a8e4703460664743967f1d713a8608395e8937b51d414d49b5820e12ca0ffc23d03fd1e6e7a78f6109fa3a822f4c11d013e4dc22f3c10d0971147e380877285e319bc02ec70f0eed016602580592065016e3cd854280b339bc736804f009a4214834851f0bd226d402c87430e8a145cb0940599cda39bc0269069009e421428f85e9136a049c02c95bb2111016617885c700b20134834960120f239b4737804f210a147c2f489b5024e424c2ee805d00b61cdc308887b10d65a5c2f3815085e3016402690692c0241e47368e6f009e421428f85e9136a049c84982f120c64c848448737137a5a1cb48c2c92d1f05048115321809a41a47368e6f009e421428f85e9136a049cadd49b5809e421402690690a3e424c2f480591cde39b436886fd0e0e5804178907920c65a4484484dd09c2420c4da90228a3f0134834804f210a39bc736968f043200bc0f396950a3e4c840a85695809e421402690692d1e086401795bb2112)))) (q (q (ReplayFast.packedGroup 6 0x62c64ae831eafcf0d14bf358af8c065fcac56c80b059d62ae31595db08720f9c25c5331847e4cc2c54c31103f9629e04182ac87770eec1c758a582f60762c2bc34b30ad5586ab088ccb10b621417858a386865f32c50c24510555fee106882510260bdaa59c3ef296611129d2c4952749218ebfd8862b13f51443c69432a7bf17e49a493df0ff562761a594b0a7d7090c9f548af8cde22bac4dd3b9063d62663a9824530230fbcc085897841a178ac4ac66f26dd624e1539018ae97192c14b95390fdf1fbc9b5480d813e5d2a16ac1f32a72203416a43218cf60c82404c2b3048a07cc192880905a9431e0f98349218d4e8e15393a2b1230acc38795a8b11f065c87c55a98cfa091cad4588d8156062a190c18506421ddac45c2972c4562263308770b10f0c9443ed2fb10f9621646c92d92c6d620e33f83ef1131620632d987f8cfa5c5ac3ec65f25d561ee32d9716b0f317d4a9c45e58cea179282cc345048a196c82c58778cb65492707c6031c1d5f261a097c8b0eb192c44e58738cb654dab77c2372ddd61c607e80dcb0df49bc93d8737249961b638085d4b0d702e47f258698e561b9ac33c6610ed55f9e12297e683f361340fc5865832e438ac31c04500860bbac30c5bb0cf208349bd585f841a1792363c7510d8d611e24a9847303961768e9914f035e463a312c8250c491b1e30f86c711624ef4312c8db2ca5187e312861eb0b719bcb8b57c9af9222cac2cd1d921fa068c8065857819e41f2198c3310c8d5fe624a97f8b0ab1054323581d8cc61254c0e5853892a60661f88434aadf044c0ac956e9f5302acc0c4c7f83523ea263ecc7d0bea31fac28c6890bd5613e44b8876b09b011c02285da83f307e42ea584b8e5614a2c24c073006954c62dd9530b08f583c2365845ae3a0322c21c185165d0e562e48394b0830f743cc554d85621c84aa6583f8e4a17aac1ec1b521151d9632c867f0ec91fa602a80570be1083e10787e90f8d6036336980cb0770834450583983be085a2f1c66d0bf21c442f15837890e03bc3518621081960d69f281ceaadf55bc0a358338bf21c4439d45d78cce175ac18c0832d5560be23d978eb05b16ec33b889cb04f19c4c13582b813e064ac14c64b0c061a7ac13c47b0d3d58a6b14869eb04b4d0c13882050bd91e7641f879cb0471a2439485ec9c571a3c7155589914a1fd4ac44e2b87e238aac10c1851659606e016981ab03f124cc0ec3f1086d606e0188194b03357140ca581781721974131581587de103ac09c105018d43968728ff1034646f2c08c65d1139603e0d491bca0f745040d9907aa73319c49cc580d8bf21a82715c49308dd389e2fc82749c3f38ac70f85f51c4910b63018e26883310642168646b017225c35156278c96589ac04d71d018d601e08280caaf075e0c19c58058ce61a82c01c7250bd907e60fc8034a6eb00b49ba5801ae3a50d2bffc1072861221e44388a4affb194413157fb911a1792bfcc3f10cc64264b078436afef027c06457f5a6862052b16c6c92c595fce76c88970b9a095c35057f1a0f2598c81957efa8de038cbf6c0a706715fae0d8907cafd3598c0a9816d05d5514e2bd9452a61712a498557e78ebe4ee49a657e5afb65812bf1c6032b3b56741784937841a24dcbe856238cde192c17886032c455f862fa87faafbf1e3443c57dda5be1e34a9a57bf8dea180cbdf41b98cfa033c0dc8776afb700ac017818caca3594435057d98cae1bd430197bf117a54e27e5c0b906923f2abebc6032fad5bae32585f32dd65f42bebd7bf2b0e0bc2beac34b04860a5c96f97d3a6d61fce3f988d2a7d312b49f45537ac3e4ee4a9b57d18be61feabe7c2b3067e5352b1bc2b3067a58dabdfc3030e2a1cea004c1610011579608395e4ab931704ae4556b8b8255aa457c64d115d5bce0b096f2a7f305949fc5721879a5c82b7ac04f2de959062669640ac07058cb01559f82d2567a7bdc7511ef539663278e5890571c6c415454187a21502bdac16b2f7d5dce1ef97b4ae2f1c3cbb9563f81365c5ab06c0ed2c1957f60ad95fcaa1f046ca8755ab8cf658fa30fc61f2b55230633988c0af9b0ad4b1b57b187be5ec2bd5c1632f554f5e02993d6ae3303b4b8c570782be5c1ab77c0ff2ddd57e60b095f88f5b039c3d6561582ea5852238c3d108e15f2e0af96088423089c10854778e2251dabe0c45d288d5e7e1f3979eae5f05f4b97559b827a566aac2c2212b09172e32585ca917f19dc45f564d8cbe5932adbc3e32b6d035607380d4ad8f08ec0fe559781da565aac9c0f92b2522b60ac88ac91571c5c45548a3846e228a9a4c7532691595607d97c080b3012402c54c581f65b1aa55c6692ca91b2e1f094aa8c5f18bc365533d87c24cf2996c045265920ae415934c915f531445757a185765e82b7ec1652df95f269de88d30ec15f1e39193a0ad27185c30e95a8ab8f10943574191847e06422a2d5c7074115060af838109fa0e5cb49854680d715040358544af8b041c06557c38e0e1762274c3e308aa0f1a26ac4d509d21b9abe0c09d2b5e1a4c06d57bf8e6e0c32a8dc04b02be1e620fbc1fb2a3607f20eec2270b9207740fb57bd8ade161abddc10108ba516abdcc63108dd5ede349846caf6b08ccbd9c16b0f315ec60b587370a95002e01f88390f32002c1c957af820a50c2bd6c0ff2911) (q (ReplayFast.packedGroup 6 0x65d60f08250864b0614192597386aa063acb8c4150d51571e31d8663014250d4ae3596f86aa0ce2cb6c6a90d560434259596b8c8a10c2cb4d71d2625659e1d1949eb2cb17d445559639a5e02dc6b448bb8bea22eacb0c35f198964be301992eb2bb65746c2595f81724032caec0b71a8d34b605b8d2cb2b7195c962595986de1ac2cabc0b717454ea60b381d327520c22caac3431875654e05b8ae2b2a314e4282594f86be2afaac3c70f05e2561cb2c4b1f8e322c7ac5dc3453175094e3138252b29b0414ada594b869e31c235fc5791b9d188e3be877b0c461afa74bc1c11d2d652646e9534ab5b1d4433d83ef2b5925761a3895c90c7218c28359478be6300aca2c487082203c435159438e363512ca0c66f0ef9235e0a288d6b27f043425a5749822a0584ba4593d8e3662eac9dc24711ad64e63879562b26f07145fd4c538cc6314ac9ac7110c9a17e4a4256618c9a178cb30875cb2670574b805931970e0a5c5b7592f8e1e5672710c5f90be63882c96c56110e31bf43a3440f8df621c2129c253081d21c634187230ba5184e4388612b2570bc424192f4b2531a3c234592788d264961f283c4b2470e442755921a8d208bc118873a8ba7197cb9b93cd0ba61aa49e0d3c10e89647e2a88582832b02940ca591da12206cc8ab591b805e4c62c8cc7070ba9645e1f39616abc712742da4e9387b203c43f3c16904624eb213cc4d70875079611b81e504f20852226c853089908861108e928f8b1f143f395e2b22b024c068591382a605343938126b22305d499346c782ca0454363590f8f7604d2c86c3f1092a10c2c85c0c92fee093c19c59098052020c0a059078a7252a2c82c249265162b696f834b03e662b446654c984925322c81c1eb26b563de33198f6898713b426183a0b203044cb7258ffa6b65a142f658798cae61e21cac3d90729603e0d1980eaf6b08ccbda563f81d658fab06c3cf2c1912f62bc84bcb17f197cc5f45e58e2e1792c29c66330a554e632b9538aa571bf4a9558fd8cc254baa45c6ed291551de33186aa917b195c2fa9539117a51daa76c1612dc925764ae94eca0bf417c8ea57fb856a5fecc7443b98cbe0ee2c7dc6c927410ee639686812a821aac35485eb05560ee425958f98c564b42c7bc4a70d5d5f9e32d97e6b1eb0cf464358f3855a0df2c78c08b31e11eb60d187acb09b08ec1be58378d0659aab50c0f5306d58ee6fc964d1c011c16382963aa9ab0ad40d783268ccb1994c2652bf830a5354b5092bea5ab1e4c96a40b38ce202cac77c89731dd63c604184b4a7734ee4c7454d5856a5352c77c67108fa1a7ac28c6652a5d226e1f7889aa7871a242f69851040a0e8c13b844b0ffb4f0c3fe58eda9825984bf058eb8722517ac74c2b51105639e2bd964aab63044cad858298ce211f4c144625870e0e82168c7b92b8502de9e3862505a202dac72c68508d9638e241864f0d456386337869eb1bb03bc9d658d38cf66042b2dc4792cb563261a38ab0b17f1a043564a438d0a290a9fec15f27f9628e38584eb09de0e74c6957e38dd622babc7c4ef09e6157c1d046258c4a0d1c55883450c494bae31c8438941b1bb415a830303e658dc19e98ad10490b46c6482f111be1e3c46e8897109a19bc16897110e0652ac5068b2315f2193c241869f2c5e17e45928b270cca4bac1c8978f16125504c5f8b18941b632417888dd1db20b44a5598dd31c2628cb1785cb090600fc50697e2b1c30b4498058a3b1920bc446c92d9314631aac6ed8c905e2236496c98a305a26336b888c68afc70bc446e8ed911b61c5415a87530b721bb4b1197e32c5e172c45880f9060e0c14244838329294e3e961938eb193632463782d1048a6334c6e91851652637e0c28be8b1bb0d0c59458cd856a060cc668326b1b707142418594acb31bb4b2c58d981ea4eb2c64c775063a63241b358af8dda62bac6bc3e909e563565f681451bb9634e09f808eb1a30e4427958c78a9a15e42d64c2bb18e30ac19f8ab6b18f0cf41a18aceb0db1c0c3b642d186761894168986d278d62fe29c8590b0db236496c833b318d5efe25398bea5e302e432e92f0aa8714b4396933c958313042a6852b0a5a1b24396873da67a13c2312c7150c491b1ea6681348c4b1bacc5d46218bf222fa25ec4c10a9a5972168c33b06b60b4437798d085a30d6c19d82b50e2a1894440880b0d8e12f438198d106060b44167873d025e07ac29a84ef09e21da42ba839130da2b04c64862118de5efc63546218e2a0ad4b498245310a5f340f9882b104e2cfc3108db895830ad4b4995a9182e0914be681f31056209c6578ac10c4318844269542b1a3309cc67d7cd319b4ef447093c6a74b1a149d258cb88fa1642c64c66127c5630e12298c2b18f5f3463958bd830a2d92c5dc2b52d261d7cc5d98bcb18b63041be58c38cde20aa0d5c1ab105163060428083063562fe33193a2ad6706847e2564fa6760df29ccc4a70d61081e10393ee90030a9c1b340b791b24b6463998a3165902ce1f7847b26da4e6434f840d046202dc059964f05360e8c40096b3088d553e1218297302d1c26181954e83f3197c38481f8affb091c1a180b9052e0c7c3c997fcb17b5a4ca5858bb918e188c97d934c918317e410688c0b173091cc5858b7848e62d632998b0ac9f1a34b2754a38606528ac59c12502a9) (ReplayFast.packedGroup 6 0x240426b8e890b3a063c1b085869d131b54370852934122c1e3cd8b069203170458785bf161a18d43168e7f1ed507c631e83a30c6a033423a846d1e922404023862d281e68440f88437314507c67a483a30c7a18d4066847508da2404023940f34221b5437086cd0dc61b6ca108aad022203b402484d703e239147b0816f0b7e1714b81859d29c204240fe8f1904b23bc20f8c16f155a16fc2e281f12e061674a70810903fa66e20f8caad0b7e2c342e28e892e26087c0f881fd1de968461d186d50dc2137c08d852f160e13947af84fd1d3d628e37085bf0b861b341d083e909dd39fe2f986a9162130b67a48c2d1cfe628c76a85bf0b8610ac1d080870195628e71c941909ca3b5273fcc2d1e92628c7b684e51cfd6126b518e031d633ddccdb8f5c9cff3d240668f6d1d6218f431f80af008e1b5437086e30db61b34d08859d1cfe04b4a10984900ea076273fc0cd1eda39fcab95a119d1206747254e7fb41e135c02386d50dc267dc297940f02360db471fce7f033e067471f4e7f9c66068473f5a0fad2a011c31a863d0dc21b8c2e08057267a3eb4a07846f09ca148c0964eb19c6e3d247b684e51ce606a41b68eb0b41b18d431686a8873b011c37085bf0b86022c0448075010605f41ce83a0b1473d24b96c103341a3db21ced8a30dc21b341ce84ef02ea5cb40a05a0d8856032acdfc5bf0b860f9ccdf4c2d985a3dcad05cf5908823d3ad04c16f2aa1536e2df85c3013e10aca6d974ca6fb014c091937c985b67e47a486e10d9a30b4b4a84ef1daa681e2cf9a05821667fe0be81d8985b67e47a486e10b7e17042e186cd1dbe67fc99e83e11f5a5a741d085792ce253841b686d50dc616fc2e286cd06e60dc4175874703fa5a8ccdc8f29185967fe06686350c7a11b4bbe86d50dc216fc2e186cd33fe0e84d01852f09de16742c15a038c7a18b426b85a102fa10dcd00c10303b167fe37086cd010e022c1f4970309dd67f6a87852eb3f705d4a1f59f99e9213947b64f0187ca3c02cfbc6d50dc2014c02b852eaa330144a8c59f582f267ce1f5856c9aef35fc6bb83ab1add384e2df85c11c251dae31686cd0ed567c60838425019566262e085c3331165f607e81d8a6fb17142e1804132f90a0611b828126f967be04a80f1017508461419488802f08442ef8017076167b602682270f2967ae04e9434b3d317d42f98e02a7cf4f9c17e59e78606312a729d9e7035e06c472953678d424d9ccc348a38b8217144514ec59d8a3b22cf3ce95036a396acf2c32d0329610ec218beeb3c70914c5858f58faa0732b09c5bf0b8a1b34b6382e89b2f584c1a6833f1b2d584e5ab834115e94fde9fb8d9731ea3452762d6131d89674ece98abcb3c31584a0559dfb3ba3d2acedd9db1d9d563eac783df07ba3d52ac7d58f1ec55a562df85c32d2967767ad85df1e0d676e76285df1db53c367868f768b9f194c37885cf29815a362e085c52d193d167a285c91ddd3c3678685df1ea567667bb8f490b923beacebcecd1db55aaea39856f2d556756ce98c87157a313e1a38c4eb3a7674c6cb834f15e9674e1a2834316ad21f6a9c887d2c6d6746082972b2625673e1ed8490a8335064ce6c1a3033239ca9fbd3f706960d1467359cb805251cace4c6350c5a1abace3ce391d8e096476158498b8a170c03d9848b38b09b40dd4e579d22395c0d98eaaa833506473a59c3879e5b92ce0c6d50d9a1d1a150c22f01ea0a82cdfc42107413c062e085c30a2e0f12772cee50b923c02cdec56f07413b367668ec2b37700f411593eeb3733bec79082591c9d3cce77d8f3305923a32cdbc69d1e4166d62df85c52d8d3d1e77985c91e8d66ce00695f8a6e3048c9b84e6b9cd63c22cd8c3eb09715d2e121974ab35f18cc31d86aab35b03bc0b081a303994f2e1f593cab35746847e28259235d66a632d97088fdb1fb43fb59a7a3b24ab42c792a4b34b48e4900825920055ee631597b8b347010c020804521963f4c0d191a0b34324941a489beb33f0d2c1a79698a8c70f64a315561aac21d7ab2fc6590dd617e4b2f9450b33b4a8c8458441252d64d63759934a5374a9c94d84412121666e34783f108e556ae1f795aa80bb19ec02e58ef8ca64e042f998ef11b91fa634487290fd15096a1291deb3331a1431884510d51665e1f283eb08d13fae01883c09faf3f5c7f5999584720852bb3c05300ae14ca22bc25f0175113e1f18457096a113c32354cb80ae5d9a1ddc3f107360eea0d5c343017206aca6557f58846191a46bd3b52fea09da3e8c2b511ad06de3e881b6a9970d0ca65599386b65c42cc8c3572e214fc633c93f0b31f0d14122998d8cfa4092c4ec65b3139662e32d834f0ebd66261f183c4b0eb05149e953538e3a4d4abfdc71f2ff5569e2dc98748d8716e4329937911c91b0646387628c331b0435b86bd0d861862208d3bd11a61d8a191c24706451026208861b08114b769de88d311c24b72812d02533121aecad359898eee1ad481259878c9a1d7ab29c71b2ca54fc6c74820d27e209c2cc2c70b0fc2085411c82e8a97752ec96f5983a28606cc83e5981a0e606cc89b597fafb608029a9c67726a5525e32c9496b2fb027c01a597b8e16011402182ecb2f30d846c25977a0f244f40d991b6913716e432a889b26a122ee38983ab0cee22eabf8c0cf028a5fc2cadc5b932b5))) (q (ReplayFast.packedGroup 6 0x87c2e085c51e62089410c8f0880133d840f880ef1e923db4b4a958f123e2cdc27280091d152cde0f88f4903461394745491f9eda07c47a4891f166e068c2728e7c966f3d247b69695123e3d840f880ef00721b5436687491d46563c59b97651e55247e7b081f10daa1b343a48ea31e923db4b4a958f123e30b42728e84985b07c407780391e9216fc2e187371bd630b427293d1009e3a0248fcf6103e203bc01c86d50d9a1d247518f491eda5a54ac781a3166e3bc439b891f27dd3bc67788f4c966f16fc2e183e1074215bc59b4f6183e23a8c7a48f6d2d2a563c2e096c32d9267e4b608f611e5e08cc7788f4d1f5a148cafe8e9c9de308cc0f881a301de00e42df85c5009e1e543db81372f560b0c1008ef09ec307c47a48f6d2d2a5b24cfc96c103465b0c2c680ef00723a8cac780470b1e3cb439b82331ec24f3c7a5804f0f2a01bc3db886f0c6a18f4ae185471d3613dc029937108da160a9e7c1f11e9217047d685232bfa3a6a7b0c1f103463d247b696952d8603bc05885c12dae3d847a5933d08ca683a7b0c115009e5b92539ca7333d2298a71dce3b2d9638f27a7c4f709fa5a2c74d4eb99d72065c74342d58dea0b5279cc3db091a4f3c2a14f3783625c62783c4fd00b53c0e027804d1e053a8e0b48e7782ce3cba738c1b1306a5e9a71fc0f72dd1343601d803d1ced342e7b18ea31ea134162df85c11b7e37043018db6920317046828d0d33d2180c685439d82324ff2168c42b2a7d07c60f88edf1e920b444808f071eda0e7436a86350dc216fc31685c328161aa473680fd09ca3dcc73898a52722076423296a3074205bc701842b0a5e16141b1837306da52247778e3f1d693c1e7b68ef58b3a3dca777d9b71eed0b467a482d1073b0e74744c5ab34090e7626b84df314618d431e862d0b8210dc73c85a10a9a3eb4234839c9cf3040ccff42d192020b42686c5c11a1a3412738c0fd01c20d8c2c34e139c2637aa616c3e1337924067a496951ed90e76ad78e6c85a318d4316890084431aa4b5c41f19e9230b40f882d11e9218f42df862d0b860e74110817509ca39c41d08437020607642e0843d267a6834cf08e889ce3170421e933d1cf239c476bda0d2bd139c636a89fe8443170421e933d34161b843668e7109de167436a85bf0b864e44a7083a12ce2160c2c3852f06da05bc0ec80e5021250b42e285bf03fa170421e933d043208842208eb51e0e3c5479c8e4301361e86111825b04da200a110c0491c823d347408f031dde1e8479b803907b60594165825d044139c62e0843d267a39c4d054e89abd239e67ad84411ea139c62df85c307d2680c1d0439d9e920e7437096950d9a13bc0858e70961b0564ad8439d9e9266fc2e0843d267a03340238175073a014c08d9421281d0e767a484df0b7e170c1f383a107fa66fc2e0843d267a1b54370852f073a1e94bb58b0d1c950e767a484df0b8210f499e83e7337e011c73c839c9cff3c34517439d9e9e392c1ce8f609cf3137c2e0933d0dc21b542978b0d8b46160a583c5a333f50e76073803900920f441ce951b1d860dc474c439d82ea042c2df85c5043e023c02a81fd20850b462e0843d267a1b5437085bf0b863b3c2208ed11dae0f9cb4a99bf074238e41fe803901ce5dac3d287b910d20b4426f8ed307a2543c74a852f09fa546c0af8b1d0a8e180476d42d18dc21b3473a84ef2b86167c74a85130b0507c66168f4903e20e747678b070b7e170c1f083a10b823eb499e80cd0c6a18f423785231d2a0b442158ed485a30ff431e862d1c7210dcbb584e50f4a0b4473a4b079d9e170499e84551dad0e767a485bf0c5a17042e18b0707ce5a5408599bf074239e41ce981f094e2c3c58699e133d23d4273cc5bf0b860f9c1d085c1267a124c085969507392c1e7a480cd0c6a18f4583846d1ea218d42df862d0b822c3c73f8b0c9cd71e9c05d4b078c6a18f431685c1267a11bcb4e89018d52502cb5c47a1819a18d431e86e10b7e17042e186cd1e964cf41f08fad08de0e84b4e852307fa3a6c3d08e832ce2570c72187bb0f4e5daa3d0c6350c7a170499e846f1f5a16fc2e183e1074215e431684e52cf60e720f8cc2d1e9207c44808f5d0f420dcc79047a19dea16fc2e183e707420ff4bb587a10f56035413387a50f724f740738039009203342e085c504da2c1c7358217047208d410f8f311dee3b0cbd58f6309be3a2a583c10b2d2a0e8c37086cd07a608c43ca8b07025e13bc738c5ab07392c1ecdf80470b8217147448b0700a6503c08d821d1cf12c1e73884df07ce5a942df85c3074266fc08596950c5a0e74c0f85a3160d3a260ab85bf0b860f9c1d099bf02165a5431693b31ce2137c1ce981f0b463a22738c5c10b8a39e473882170472057473e5421b412042c36a86e109be14a42d181d89e330564c804ef5b37e393a1cec39d03b13b0e1e897b2920316fc2e18ed107ce5a54cdf83a11c720ff401c809301ce02f43d287b91066012476d83d312023b4c26f8e752b863a547618ec902c608cc3cc4ec3ad1a3b6c1e983a333b60ecc27b966292030f4c02486e10d9a14d4bb984ef1d925b2c761822d2a36543c74a41f1874630b406686350c7a11d423681f10746170458785bf161a18d43168edb33b617cc58888a30d5907c67a4972d1e9230b431e83a30c6a033423a846d03e2) (q (ReplayFast.packedGroup 6 0x5b6472f80ed1e29150e03380e52ea501a602085c50b865462033ce4f00ce150c03480f10e663b1c072890f10bb00141c886e10d9a13c2034c0690a862174cc48e4f01ce1ccc0728005072216fc2e0886911460dec74a8e5b1da63b6cced8ecf09fa37841418ecd29125b2ca0c8b1c90d301a42a18733123e228c36a86cd0e922174cc499b52d4616fc2e08d4f1aa234ec4348d0a923f228c1b98ec490bb1b54370891f0a5d01a60348e4e8a87019c07299ff05031ccc76f40679c9e1ccc03380690b56169476a406981e63d72033ce4f01e61b5437080670a5e14b42bc885d1eb9019e72787331442295403480671d2a16a474f40699da616a47af40678b1a03c4073873300ce01a40028a731cb63b1c7678281070213f4ced83b1108221942a14a738b523db252ace4f01e61ccc7688f570b3a3d62510ce4f01ce03cc2e085c333120f2473184651eb1247e1f196a4921f05d40ec484982ea5c0a399c84901de1ccc0748e312d5e0a0cbe08e4a909303a44248e6c90d300141c88f450bbe3b9242ec5c10b865e2a424d9eb0e6520ce14180da8f670e041d6420f841e051a399c0f51e41002610f8231045a0022002cf49000a135c7b6448fa7ba1edc24744fb81ea074a246c0ef2bee556450743af879e4eaa168c3d3275507c609b87b72e6100262df85c503fa3b9a002c005043e00242df85c503fa07c2108c0ff042107c6b469042800b3d247b684e5000a3a140f896e700120b441d78f491eda5a547aa80f72b1e343475b848d29b63912246c00503e23d247b696952b1e5b9c7428f5501ee002416883af00761e543db95fd2bf23a74088947e85a30b440f88f491eda5a540028f5501ee002417f958f0b7e17042e1933d07c210f41d084e50ade0ff421596e71d0a1234722883303462164487879885a33d247b6969503e206fcb4b40059e923db4b4a81f1166e07c4002858f00123d247b696952b1e247c1d781690b7e170c168803b0f2a01bc9ee87b7109221bc27d83a1010e38f468685472dae1cc439995b51c851cce7a581a32bf257f409b80151d360b0c1d8960133bd13ee7a48f6d2d2a07c42c783fd0856390c0d1848fb36602f2168c1f1000a3d247b6969509ca5b02002c0091e923db4b4a958f123e0ebc16881f102d20bfc2df85c3000a0ff41d084e514aa123c419805b09ee13ecb3196bc89f70ebc0b482ff10664f4402d808b1a1a13dc75f84fb0346390427e95511c6913ee3988ed6891f3db47a496952b1e002448f85c30b7e00141fe84e514aa29cc1d0808b010e0ebc16881f102d20bfc31a863d29b654fc063846d0052123c01d8d0d00b63acc27b84fd02a23a42247c1690b7e3a047398e5108823cdc3d787b310d21e6442e85430a9600f4510848f09f61cccb134a73875e07c40b48f492d2a38f4741803b00b529567a4969503e238fca9f96ae800b3d247b6969503e22cdc7b68f492d2a563c00482d1123e00141d781f102d20bfc52a8a731066393c3ca806f27ba21745078c2d09ca3a02616d69509ca10f47418e730922110434e8e511cf603fca2d4a739e925a54272842b1d063a04220953f1ca129567b68f492d2a563c00482d1123e0ebc0f88169007601bc3cc885d0fb22954727842b00b64f4471e873109221a542fc8d0494ab07c40d181d2941f0664ba04833807600f401c8e3b1c650ebeb468f02800b07c40b48f492d2a16fc5398c2d1c7a123442c88690a963d4c41995cf000a0ebc2fa8a550ade283a71ec4f703e205a47a496951e96013c27e8e9b02e2554475a8d0d1e9e3a0a686c1971a1930b67a4969503e22cde0728e3f2d5e0274ba64a7382d2150c432884114e603dc07a8e3f1e963c541d9828133b929ce2a1886b1e725bd47a5491f9e923db4b4a81f10b7e17042e1933d07c23eb421e83a109ee13941fe842b0ade29ccb57891e94e73db47a485bf0b860f841d0842b09ca5a540f896c30b1e5b049e78e42923f05a42a18f3910de390c74180390346243c03742d183e205a47a48f6d2d2a16fc2e085c31eb65b2407b82d1267a0f847d6843d074213dc1fe8f3885a307c40b48f491eda5a54b6482d11c9a3d6c07b958f1ea2013c01c87950f6e0024272805b1d1613dc68595f902e204440a842d19ea2013c0f88f491eda5a547ad80f72d9205a4ac784e51d1600ec53940099e923db4b4a958f03e216fc2e18ea3123e00241688f631eb63934b6480f709ca10ac74583a100760f847a8804f14e7016c3ca8d0b0f6e4df4afb8ebc85a33d247b6891f001207c475196952b1e16fc2e184e505a23cbc7968e3d1cfa163c07b842b00760e841f08f2b009e016c3ca84fd0f6e3a64afb937d1d5d0b467a48f6d2d2a1394539891f00121b54366874903e23a8cac782d11eda3d24272969503e230b47aa8e851c8a03dca6d8b370f2a5b5c3db95f6985b3db47a484e52d2a07c40df8737185a163cb608e430856536ca9f96bf2dae38fc686c1152dc930b67b68f4909ca5a540f88b371bd603dc71f856f2a7e390a539c6d50d9a1d2431a85bf0c5a170401d8d0d1d0a66d439b86ad14e50b467a48f6d123e002436a86cd0e925a5431a85bf0c5a170402482d10e6e299c53a86a933d10b4672282d11cc92cde7b681f11e921e5403787b710de5ec47428e452bee536c75b491f8b7e171410f891f046608b40fe8ee8923f) (ReplayFast.packedGroup 6 0x63f44c18243008a47ec3bc88f706da668a3bcc04523f60d5c0ee89830cfa296c48988fd123a0acc3bc87eb0df21c3453d4a5b86ae01040228fd30086432c00e801b033a064c8b6491d930623f4c48891c946b0104022942e8ccb010c0208045219609747ce440188020cecc368401067601c402180450cca26fc38582e725da27a418a8a05016e2a02332c071080225bc16199a0880301c4200866513df176c53447eb856656a2332c071080228d44df896f008a07cc332836b23e1199602291fa880361b44c1867d12de090c51a81dd00e20d5c20089b3163a58dc15988272b524d0c387871704e229947288a5a88031d444c1867d12de090c51a83570082011402386571cba27bc3f581f30cca3f4c20091fc8fd7260c121867d11ee269c3f598169cbb104400f801b12de1d444c1867d048628d4330835704a21d544d886570082011402381f30cca47c477d83ed2cee10d24f7c983048619f44d589ef26d61fae3bc87ea946b63f450bc98312de090c509c67d00e23af44f4882b1409274637680451ce647a42e4873a9167260c33e877d11b24b6445989b0932765c4cb6499192d2091c41589648baf011402385d68d871044361895e80e327444c988c7258601c44c8935e93a3264c46392c300e262549c289d11326231c96180710086011cb7b82f113c926364c696209413120c95249cd8ade282a4c9c0710c9a242c4b7834f0ec5263635a935e930710444c942cf82d6016a038c071148107e61a586590b7207cc16792cf25be233c3f881f911390b3e41f88cd25bd01c62ed8411132601c4167897312c239f447288c725861b0e9c28964859f01c41678ecd25be231c961938513b10b3e03e807b00fe0204ccf82430cfa0b3c3a8807d00f601fc04088e50d86233c76c89830172100496796989307239446392c3270a233c3f882cf0486196413281f3134907e6200826480e310440388ebd03f226344af41f9859e01c475e86590cfa07e44b989fd04860c020fcc0711d7a260c378905903f20d3c47e41f98de2416447288c725864e144e1407180e2007400d802103f126462088043008e1c3c38c899d2dee2642167c2cf12dd260e208898306763acc44c895f048e66324c1c043008a0b9c4b283151d690b3e2088045059e260c4cd8a1525c2297c37890591d7a28024c1c5db08223af44c1898d932e26244c386f11d05260e32d867d048627d4180c34520490b3e32d8411139a1c6c167899b137219f451a42cf80fe104400f82150eb601f40218041003a0084022804701020b3ca0093d50412198c4c689ab1422284cb7b867d069607cc106815114120f147e391232186478472e91e306da0c041d495fd23350b3e2088045008e3b3c523898325be0ac4181834b119a231c40592c3059e4e140f997c3132d273676389e113060d2c32d8411139a285cc3f898c939b4b7c46392c30082011cc298a4700ba27324c1c65b082201f403d807f0102260c4dd867d333e5c5a767c6eb0de626ea766c5db13653b1e4f0875b0412198c4e44ec58086011419d89ad27b53af602180450e160d549764eb7808e4f54a008a5a9d6b1c2c021804512f602dc75992ed12d13ace1aa89689d5f4d7c751c78d2c413a7ec5089a49d3b237444b98e09d371c2ca5b4e8b92fa07744b94e838e3662ea734c66f0d41391696f8e69259d28ee02180451c89252605c8fd2882301f403d807f010225244ea841103ba28ea72fc5711041394610294008823011c4a48045082234eebe18a68882325bc4a4865b1a763944a7f83450821394672f80471d164f547284d3b808e25240228d3b068a3a0a74cc04b1e3134ee69d866f008a011cc508e83af86394251ac34b2f0125267418a3512913a563928742946b397c41085712982292a4a4c9d5129228d2514c199032e3e724a4ce5f00fa007402380432dee054469d877500f6242c5148585129207640e296649d230da43a34e8b86be2802742c6f128a13a0e4ea97df1a753a0637e952892eb25e4a0089749cfb0d344764e7b86862472739c041008a011c8fa8fe904b2489a733ca690c0629f2732c4bb1cc7010402390112522100c9544e5f948e34ec4ea80b706be27d272dd2cd25c60172728c35f13f939362fc8a5a8bb7011402387070cbe176a725c041008a3f3a682cd05087139161ad89ac9c8707cc7e54e4189fa5c2a71fc1b5223d38f62cc87849c77010c02290b51c6b467416591b09c63010c0238de18d921b5c2794d518dca13c269dc36314a11ba60a286e89a0b0fc425c4c2d9f2242dc0cc90a4966f09744b04b1d93fa07745024a7393b207744f448998ca6196c4b947ef8dd6599a3f1c9e9137e0c0c54047018cb6678a332c5b911321fac9b54533878614ca1cad539067a1fba0eec7010cc902fe078825903ba1f8c3ef88310f4a0e5400880be8c4b0f84312429b84da0a6a52ac69d07ba51a2510c08501125a9c989491fa5ae52e41e34869835e056cb584733a7c20732140c4cf09c21b9a034d283088249f2033c06900ce583cbe284250e660dcc14047339e3603ac733406980ce01a400283910c7a18b4218953f1eae03b4733406980d20a04072800507221b8436684f10a8705f41bcc5a703b101a6140806701ca150cba981750dc616fc2e286cd00d2050439996c706f20ba22a1c28100ce150c034837b0e67))))) (q (q (q (ReplayFast.packedGroup 6 0x826b1b81f325f629ea01bc03703f30d8448d41ed80e210444d185f53046266201bc037017e0d7201bc0bf00e2011c01b93d503da27044df896113660d8437889a52fce269a0f6c0bf00e207b40fc8a8312fa0d8419e8a0483f301c4762834b12d20d844bf41ed817e0824331804727aa104400f807f042a50040f689e9130e25944ec89c913ba1d3c121867903f107b603f8411003e0854a00804727aa011405f81ed133e25f45348a77041a500a0f6c2b100fe104400f82152802011c9ea80450d2a01c43a781ed12fe257c4ba897306c208342cb91e10b92484a0f6c07f0822007c10a804727aa01c403e807b0082011404081ed14da3adc4cb8361041a27f47ea91e104b228020f6c045282100de02280bf082201f400e801f00fe00dc4dd897b15020d2c10a831b13ca176c53281f3029a507a01bc07d00fe00dc18d89a512c202fc4df807d00f601fc040999f00fe104400f821500fa0074926921505ea05348a14037808a02fc208807d003a007c03f86ef03da085418d85db06c200dc0a689fd140a25a44e1834b03e6507a0f6c07112fe02fc0388a83069601f403d804500fe02044f6831b060647cc0f985db14d90776181924c806f104400f807d003a053403f8215017e00dc4f4898730e6259201bc01b082201ec06d80bf06061c5401b897d12be24b41a09981241e41cc71d826d06e6489201bc2b30ea6010c0208037008a011c19e9637283e3f9c92390db1e4e483c8399137104a07b412c88b1009a024c089922507061e1c1b987b52bf246c205fca130086011405f89ad129102fe48581dd017e199448d875b008663f44bd8e8b141622cc88141dd817e246c47b81dd00f6020448598fd2c6a12ec5058a4711fe22cc4f78a5e91ff01048088e63035223fa485c90b12360d844d389bb03ba26cc05f8a130e0651043b689ab12d630aa05fc90b142607740218045008e47ec93180bf05ce26cc2e4927a817f284c023926300823fd402291fb11ee104403d801f00fe020450b98fd2c6a085415684bb24f64854917926b080602fa50bc07d00fe0c6a50ad22f1fca09748f84a1386b62522508c1a3032e3eaa505c411003e01fc10a98229137033c44d4a01848e4fc24f7c8b31c99274637a952c93731be439183690e8925be301974a929326c4485d4411216077451c8041008a25bc50581f3129126462088247048a257a4b5c3fd11ee01ec04086950c06399248dc07114a1244e106935280d301a484048f79cbe4d1c0ee88f7122610444cb807100fe01f403d808114da010452f9441142215c47189439055a25cc51184b5052e02e423d8fde91ef260c52388f7288225aa47bd3471236180cb889993067623dcba588ec92d701fc9a3841100f60ab44c88a1512d615c43018297247d26464b780b90ae2664c72581f3136122ce30185f514dd1de633086830d55008601080812c921a2439494b90af60f042f546c3868607cc96a963688030ad4bfe407180e227bc20089830cfa1de44bd86c311660d5c4c848b38df201ec020804701024b447fa92630cd225ac201926b1cbe12ea361ca0113de01c43bc897b0df2260c2008a1313a225e432588b3137219f40218041008e0cec16592d11f3a43b433485c912d61b0c201961894031de40218041008a432c7e98a0123f606a44764a0193de1de452d88ec8ef3260c2008a13116626e44f789d1048607cc51a8778937326e414b8960916710044f78a1300f6104403f82ad00820114500896123e23f9412e922f06ae22cc4d34a0180f61004208807f055a010c02291f121b20b24165922906d248ba4e8c07b082201fc15681dd008601040228a5f12e626cc14b91f121b23f9459b82c9245e48a41bb8913034646ba038ca1313de07742008983082201f403d8041008a01fc398807106360ab450b835713a2297c4b989b3052e0c0c91291e904ba3f724e8c40113061bb44e88a01052e5f5c4b04a0180fe01f4398831b008201144dc897903e60c0c8f9825b1f91274603d8401082201fc1568983270a236c440807d0e620c6c3879623137225e418189d080e328044f78071130619f4509870f00fe10041ab8a3b00f610441568a7d163a29ca59bc043008209741658f8e963b010402286ed0c96180c8f796511fc648b41628b3694fb10044f04a3b880227844c1829712c928063878a13130601c40218045140228ec14b8e8b12d2258437686030fd6567416282c7219128063878401130628044dc87eb067e246a51dca1300e228ecb118e8a947727bc0ee80712c462c74c4289b2942727bc20089830cfa01c4021804506b63af417382ff14261c3c50b89e114e62594376864b0c060a5cb284a178802260c03880b7140225a4c458b1c942727bc75e8a3b130619f44bd89e5140639ecc5049ef942627bc200841100f6011403f82ad23e1284e038840114fa284c4c149ef80e2100453e898313de284e14b897c93df01c44c18041008a011c4f78fe512fa090c12e8a13137e07cc69d4a139426260a4f7c07b0802104403f82ac924b011402385d8923b1c2c976440180e225bc48e8401142e26fc49281f313dd249648e8071124a01f403d804533464814b8192068803100451a896e923b10044b78043008263f451a891d04b23fd47ce83571cba0b241b48fee9cbb260c33e8e9f134d24764b78401146a) (ReplayFast.packedGroup 6 0xfe403d40458e160112263c0ff10650eee26383ba9333039cc8a49978cbe314a4cac70b29a5264638594c685d31c2c17442ef8e160bba175c70b05d5263e025915693131ca49e149878e16522a4c1c64b2fe525fe055818c92fb18e4c55497b8e32529a4bcc3f1308d24de336893692eb1c2cbf4497386864afa4b5c75131a5202637a880892d31bccbe449658dde5f5a098c03f2e41007636796408023193cc17400b822604c2003c40300161e9405e8007002200724b0c11d27610ebe07b83ae92bf0d3c1a58ad092b31e2c96c82b32c3e187418f49559ef65142191c185064525268a9908d0366476249ed153036a4232498c1b1205d24b60d79152925701cc0119312924b13042a88404923718ac318846c8537088ca3a829a92171c9c29748ffa28e11048a548fda1224c548ab48f78f1a62522e9c01b0d0e4c443929685265a1c2c2e9446788ce118c32348ed833e5b4a176c70b05d9232628994ea82e305c40a681530a4a049a459c8b320020f447fc48b3879e0f6c7fd4899887210dc1f381010971225612d81a133dd211e00d92fe9043503407080dd097212cc05386872f2d1fb69c8856c8fc703a473847b19fde404439b9006875b1ec442380d300220eb23c3c381079a0e5a3aec03901ce1e222edc0ef01ee400a2ecc243052e22843f698168b2f048c44a44478eb20adcb3944118e1e1c5c6fe44058dfa13ba1c1c0ef141d0b3601d80391f1509a638985392cb1085e338885308f652ca0fcc3ef0ce211120f6c4c50319064639386fd2a75037e3288243052e098206cc2b10606274205fd0e903463fd2040c3d7072501fe07580f11f05007e0cc801e80fb057c0a4407b849603640574071890611ec6b540478df217cc3a187251afd01161ac92ec8083006c020404380364f02020c1910e890086385836f05ce0bac11d81e303f9007e01c80ef2e51007601f840307aa525200dc01b003a0abccbd870b06d2618a00ec9d500820e0c00f83450039007e00e804101020e0a00ec041003a0e0c47288c725f6010c466888100420bfc03f8411003e085437898e90e2a07b439d404380fa10444ce98e913c90106020838329820072020c1f9138601f45018411131201c4503807f003e085400e88cf111a5f8401bd8231afd008600d807d07060074378865303f201c4208804300820114173833b006e281c4c489c314063acc47e875f119e22341b5836d127a5f846bf802113f60714cd540378036011402182e706760e0c00e89910de262d200ec1f900361c2c0228047003a17644fe401d817e0e0c00d8045008e00dc00e95f512e60d144ec98e9277a234c03d807d14c901eeb848382803b01ec00e897281030d1c476407b806e01ec03ec8c9003501ee1c18345017e104400f807f042a037c453807b00fa63a49de88d30ebe1bac00e8a6480fb276432f89e080f7006c385807100fa01ec03f80810d2a19cc14b86a1124a29b4532982313dd037e1c192d90f1663a43af86eb13c902fe00d8411008a011c4cb95f50c92257c4c88383068a10444c382b531360e0c1a28762806f0e0c00d8045008e1924afa8898803b0114023801b0e16176200dc217003601ec208859701be00dc05f807d008a01fc134831b003a0b345128a19150225643f180cf25c2399c83b42cd803a01fc03e891b04d20c6c1668361003601ec208859701be26c420289f11406528c49e44058bb6193400e95371361007603f807d123609a418d89b1059a0ac400e814d06c2176c00d807b0822165c06f80bf133e26746458931131219341818341294a41e40da913c84d326c416682b1123601f400e814d06c2176c00d807b0822165c06f8037017e020420284b904d2267c4c7899512622624379864d08fa0d048a694a5036a421a134c9b1059a0ac448d83610bb602fc52589b10c9a27d43798268880b085c4e68820859b246c1b085db136202fc20889e9130e19944e14269868262e210bc2170b2e287a10bc07b010200dc2cb83fd096a1044020804500fe085c4cd847b055a66944af421780f600dc208807f055a19fc040859707fa12d44d88043008a011c2028269019e111c10b82430eba3c5c91890d523da3c4c1659811119e0b3210bc037017e25e410b897c880b00dc23d8a40859b011403d8081006e165c1fe84b523da26c402190d5059a02fc202875f12b11d7601b829712a9111e20880430082007c0228f951f9a3f7c164826d1fad09a603d8037082201fc156867f07de02042cb83fd096a006c06f89b1017e010c0208045008e41fc7c09061203e41ac224840504b20b2c166885126c625f210bc64f13621d3c379875d08f6193c33f83ef00f6020401b859707fa12d448d801b0822037c00f807f119e231c42988970d461e1c2238e610746620ca4f8269042e419a3c3c47b0c9e104400f807f04d609b4c4182151e09175e32284348b2f01c401b859714fe26c4459878714b225fc05f80711506193420889a30ce64b7cbea88cf14d6225c35184830bae286a459c0710822268c14b897e8f0f02fc0388597150610444d189b100fa01ec020804700fe02043c38a1b09260fc421a897f0cce0d2c12192df2fa629b23c3c0370b2e01c4208807b008201fc156897f30d624aa332c64d2a6d176e01b8a408b2f00dc52083831362260c326953706c227d21c1c0bf1495)) (q (ReplayFast.packedGroup 6 0xa5c12198248fff1c9406f88db102623749a192c30df251c419d92d1280e18ac17f85ed040a22843ff82f71a2e0d7c64742f78e360bda3ffc0d91ace0d8c64c40df98a2037c3ff80d91506356c161868b15021c94b1b92fb067a0acc37c94711b512a0e3ff8c5115060acc59b4a8381b229946b38d611afe0d8c64c829704862a0c68b89371abd2cde3ff8c510df20cf4b1b92fb166e370c3919471150636da59bcc512c6e209440992fb067a1ffc06f8db3166e348a620c5f310f92cde37c83630e46510ca388a83163b368c5e39303195d2a0e391930106d2501a540c72531fd1ffe53287ff0e36650469447ff94ca4d7c6d640df9b4e299462886f915020acc19e9637104e4bec3f887ff1b362a0c6cf83630e4632aca3880df32063662541ca651b3619bcc508d208fff31445328a81150629946d68db308fa19c41b18cad0ca258dc41388970ffd2a065408b1d01b2356a58eca65150719ecca087770e3634a2540ca651b363564ca080d894ff1c8c74841b798722d940c297cf038a05140db4a7d856a334253dc247305929deb8680232e892996b3483570cc24f8c532836694e719ec3bb943327021c6c69c4a6fa77a2384ab14a6d83e63112535c5c907b25632534c3690e952996b34836b0ef1297e66e82b11a31296e68f82b119cd2966145940d0c8d2956253946686b31c2c15b83592f05294646f878f25dd292e241957e948f0cfc3f54a45857207f22b4c1d5148a15a42d586b2948b075c4fd84ad2ce9290e37384eb07220012389c5f32a7113e6389888b110254c42f084f90e71036606c83611a9129060fe8311309928f61ab986c907f19e4c2f40d9947a29041b08357260203641af82b731fa54cc324990b1c161c5441f8c751c0e37e459780b90c06404241fcdbd1b8a32dc62e8603107e22a440540d986c203646804a4181b20d841ab87312f0a34041ab82b7062a28fe97384db0e9520fe376883f1102173439d81eb05fe0ba251ec357295503661ab930101b1221693490f5059647fa06cc88501b20d8463a81f306ae1be4a228db305862fbcb888def2fca2cbc10081c51479203e3929343101e17b2442c3611bf1203e10288a081b30d841ab880f1bf2382c597834901b261b4703480f86c231d23b8c76f0ee21b44aae40d98c0654e4442880f01b2352251ec34907fa467caba8fca94770a5cc0588dc947319a47fa97c524d528de04594d6946b45342018fa6944f3a8cc4a4a1db1ae13ba505c6750cde332a4ffc6610d061aa24f9c2e9057208524e3c1132da526fe07e96f892b30afc50747c586822562107c23114a9003611187c50f5e0344006800f041d26be11d82e893531c944c2c6fb0e8925ae18a940692c71c944ff43b9a89e0ee24a9c35b159d08d611a9838917f1984357487b8e0613c2435c591309e1a7a42cc65d0fe2213405c92fc90170a5cc0243f387e60e3a30ac141005e07ea2e7c2f510d1141632695793129124601c803f1469112e37e856108171c8c3a342d5820e12d2169cfa7200e13f47ff4065807200fc1f7864f08f6102a031c9bf117d018608282ac80bf28f416a8a49148a017ca958a4e80bf017c50e8a450b9e28dc2b0828700c20644513406193a628fcc4a88db10161d2c01e803b05fe0c5403189ae80bf173c51b8a45007200fc505943311ba213402f944f138e1964c0a405f947a291450583ab0cea1c5ca1988dd111a178446d88611016214c4f985cf1382017c03081f9007a00ec2b0944f0e960bfc18a89a900c71bcc16940618b1a0194031861510f621ac030814512a5017e5228a3d075619d438b943311ba22342f0843d0b9e1634000805f00ca018c01c869527aa197c9f186151f5a22447ff87ab298a112c068908488971c5c3bd83ab0cea1c5c2dd805f00ca018c46e88db10a6223443085e10c2a211443d885910d601840a28963130a090c067896b0922112a030c06100ca152c2824a0b944e27ce2ab87272799173e51e82d50b9e2922169c2b105a525b618c831713de282c2db45cf807a00fc2e742d585aa512c51b42d592da00ecb88833b06b60d5c4d789f3268e0acc51f85f305a928d62418408944b53c49db94f2944700e401f9814943f0bd4ab74a1b823a062a50cc2c72c05006e00d93ca942f006c9b84a138036532a207c01b081d1ace00d86b2941f006c5214a0b80364c2a503c01b27d1281600d93d69407006cbca49fd80365e824fdc01b2cd927d600d94be93e3006cab542a380360a8a4f7c01b28f115ae00d856a89eb006c27a49ed80364e0a4f4c01b26ed14c600d8530806b006c01a408f8036023a4f2c759031d27860af8f0693b31c2c1b6837113b227524e0c20d138127661b8837313b127766208c61068e2ab24ecc74b2c2a1ac24eac87525cd27467fa825923f5273605683fa93931b84c68800493871d5cc3449c1a6a626fe9b994329377538c3a549b380360fac9df414782ba051a4d8c34d297526b632b98ae9357193cb5043af809e0eba2e9c5d30fc11fb60be87ec891f03bc2474869823221a2361c2450d85269e0278ec284a7187412948bb8dda22ea4d2c6f331590b5632b82d492f31a144bc41f988f607e24d1c75929910e561228394933f05bc0ec499d82de5c0a4cdc6eb2cc1202619e880891db1bb4c97400b82b2002a419c11511d91ece1e687b280f7) (q (ReplayFast.packedGroup 6 0x28ba739c7570b0939c6316863d0869399e16d82809ccb582c3d94e6381e61e243cc87ab0f4a5ce423c80bc9cc31c2c16e86e69cbf1a4c1b34e5d9cba0894119822f2415397690882232451077e0ef933a9c9b0b1c1a84e4bab9a031a71fc1cd27ca034271dc7bf0f0d38c60b399ba9bfb08ccc204dc38b36108c51b4dbf846e08526dcd73b061122d661681a711693676701848308fa36726d3c72d0a5d21f6301887c9b4b067c0d08f8a985b3ef4616400d84da0032532cda314ca06bc8184da3a2ca29948294d9fa54a4034201928c942b41c42209234800f0f5400349d1942a50bc4e84d9b862a64b2226c20d075611326ccc20d133535ae15b8ae89acf27a421a4d618aee49d26aec2d926452946528805c9ab3155c9ac4d3b8c9e2134c758406860309141804d39a5f64b0c15a96529a53196ccc7482b848a0d1441548d7aa0a4e1240ac4c10a9e13c2313c11d2ad11136067867f276a235c40a86270899006e028801a9a4f057408982c7026919060f081fa873b0f6c1ce46378c6e19042364d258c7a18d42364d21807656f2000c04b2f12034c0008788802f1f9442080169a3f10acada4d1787420ff42464cf59a860c0c7014a65836238fa4dcc089314d1be681a915b0366441a202d7cf25b64dba0dbc02b036d0076023835b288226e4a2585710ac21be400e874b080a0ddca3985b700625a1a4dcc0471372299266bc14320a206bc0d9903c99972dac5dc86c3172929b60cb910094cb54f42c2804706ae063ca208a65232e0db444d91dd19ae455c0d78a6d1995335e0a994eb146e28fa536d53d0b0a011c1b691dd06d2497c1ab818f232e0d6c19d81af19ae0bd4910968526b6481c53693c711b24b64be68b6499af06bc5d14a6d971a29b45db4ccbb0862efa65bc2b3056a335a659c02f028132be38d87170e3234e253ec58f2315297e6598a7d14bd1be637c85710ac2591264cc89b232d152e1ed854a9883163c87b4a3b81fe023a51cd0df218242bc7ce90cf213e06642e7496bab8a32ba44dcbe31af606145914885a36e49642c79256901f40248c8819d21f50b060c281c5035508261f8868b08d906de01482c081bf44040cb91dc808f1be498092d114ca037c51d81b72e22011c6f38df309062c941a480b91471011e0db8a3b01be22144b586f925a218cc98094450ede299410486c3101e011c6c0480fac0a0ce410086d9057e326437ac4db2c8508260db8a3b03e61bd437c92d10c562994594820915d203641af8abf15b65bac9c28b27101e2372104cc4104121c9459341b7b19a28ec9808c6b14ca31bc06f86f925a219242418cb701b231d462283630ea6305c5b282470ce606dc63294431136317a0dbc1b7156132deca08c8b11ba14d444b98e10be61d0c3928c6c808f0d2493d86f925a218ac98094450ede011c2f984db1afe3264392932d0bd928ee4b58c2714ca25ac67d80df0df24b44b888cf51592120c05c8a3b19ba0d0c51c4a3b94ca25ac67d80df09061be4968864901b20d7c3378cd1191228ec43c4cb18686461264cc34903e6431c8b49681032e55d48cf4c1584060c5c3a540df92d61be4a228ce92e22037a442d711110a305429a896b0df251145328cf519d233ec2418c9919174bd4ca048858df21dbc60a84db288a5fdc96886310c5629946658cb10b4e16942cc888519162be455887ff042211bc584847b165132c665886f9288a5fdc4b59301196e037a665c96b260265fa65bcc691bce2c8c0f9997f1f95078e0f1820099670acc52f4cb1a60225accbf8cb084130acc19e8208996332c493c86f90ede32c460a84db2602511426b97f7240e0b2c7cc90eb150243fa658cc990eea163460a85510b0932bea5a8192982b5c4460a86f9031e03643ba874319571c9c2c24c9981b2063a647c8d517d1305660a86f9260225ac3a5831704064c8ca2297f706e22ac46138c8b95fe315c7e882cb1f31315e0d481a7217d305637c930112d61d2c18b8203288a5fdc60a4c5586be063a629c49f0932023a60ac36f0ffd28feaf892a692d71be43b7831512d61b6451f4b37890611e45884b1d8342403a585cb3515f611ec5854aff9fe6439c0d191be9507167493c4a8184ba172463548a1810e023415647ffa3f250bc921407180e2552c6c4407180e2357423e8d588e2745d48c582f78d3a466206fc0df11b24b6417b963718a10bde06f88dd05ee0ac461a8d171db2299437c835706be4b449808d29191e18ac692880f0e26349a17bc0df11ba223453287ff18ae30fc1ab9301186a31ac17b872511410bde06c8c350df20d5c968862b2602299462b8c6b11b6204c46e888d280e0bfc17b82050bda228662a97d106be30523ffca8101be1ffc45088db102623749a18a831afe349c06c871b06be32c45e482970486501cbc3889f05fe06cc17c4a8381be1ffc45088dd26863b643898d5b06ae4c04692983b06be32ba540c0df0ffe22846ad872701be236c40988dd1db20d5c1af93011b561c4c58e8d249143236c4098a651ac236fc1ab8d2911421c9c1af8da517964c0c65948a1a60236e496186f928e20d2457f47ff81be236c4098a650df21c9445087ff1ac203641ab92d11a5218aca0385ed05fe081417b48a18e4a17043aa9491295a42cca2f47ff8e4a037c46e86f90ffe357c06c83570cde4b44315835f195e) (ReplayFast.packedGroup 6 0x335c39187571ccd42d685a92a49ccf05e47b68e66a14b429454a50bd820a5b3402050b5a4821a7495b50b19e723c1482081b32225428ea75892ca08f0fac25d5027a0823edc7e391129e0b06c40d790328df31be478281b1035e409a782d047036a445266bc5650dfa1c8c66b80511e0a40f607f80409e0b428c66b845d0ac21cc400e836106da0da42bb909d29d60d74161903d246e43cc7829252a07b40f4496c92d23b1335e2b094eb003a0db42bb909d19ad413688c904d036a4582856d0d90d3a440a7a7cf4f22e942a6547864f214124b64969192a14b462487981972399428e2b08582a1432a1c5468aa12a6e2a22828d1d121ee065c8c5502fa0de46ba66bca95126340bc66b893120a131fe63f91d8a13b43f48ec8197232541de3899015032e43da837d0d9032e45d280ad31b235d402e80584d90996135c73886e6a017272480a47ef8fde2a1432d8aa09fe32a643f78fdd8c062a7a7e0d4bd2c0d1fbe54f8a9715261fbc5504a039a4a11b450182809f7f26448004fbdafb6416c0c689ed1fb93ec634787571f96232c06d8631005a665cc9290589f5f402c0d092728baf057483b43f58c66175a057c3f5015d3e5615b990a9f1f3f047c78ff1033246027c7c19b1f6128465088f950d3a3e3a7cdd06b18593e3e7cd8faf215928468378a1103323e3a7dac6cb293d3ebe0d18fb49f2b3ef47d78f950332429a7d7c19703463eba7ded1611f7e06747de509b8c5a18f421850978c5a18f421c4a45948a0baa84ac4d72bb5423e2119854948b2914173508193fa0baa66cccd90906337a83fcfff05960b1c8f44bc59e8a2f1423d8bd2a0ef0bd40064af783462bda839c2b905d940be66b910c9f2f5284817949e9b4b44cc0d791729a0b34142194c7fa19a42a40cc8f96985b05fc18d48b5916a30b46d28c7f214141be50890a2a0d70234af74443885a383c32684430ec53e6e0cb81991f3538dea0c8e391c67673471981971c6d405e80b8bf89407280c800506785020b6c80050619f5a37827d8c1a71f613f068de8fc10342458a82cc68f2c2e64a2692d69d1a4940f65478483152d40d6ac486a29ccf399cb92502fb0460f040198214a04b05e409095bf0501407e54d85f9153d3ea6870819722f93d5e54d8a9915262a4445d8a9e9e5f3d5c79790bc9eaf43940d381a51f2d3cbec078fc09b6f180c2fc8db6969b1a545a64b379e5e3d5a585c7571f512bde34a8b0b166e11f457b4b4dad6a2d321f2c3e5078d405e0e28e0ea02b13742195013832e386a800c17928d938762dc85bb1c393ffe8f592250592434a6a6cd4d08fa34ca71acb5f06822dba298c0350a620e3a710ce35216242d416290b69c373ba499c95f6885b38842168e1a9a1b05846864ffb82ce5cd27f9c08d04053e4e01d803f00723e4a7d5c1fb2b823eaa7a4cf491fe53f3e0728fcf1e2d3d5e7ab909702ba42d25e2cf4517893b46768908e9ff3087c10d8e5c9e9303d47a44ff39e9203e40788fbe9f1b00ec01e80391f193fa619a86e69fcf46540d791549a0b0fac6824fcb88d60f947e54fe3b3ae671c6354fdd814a11ba5fccfdd17fa17e45fc4e1987ca50f25d3c3f108d9181628785f08bf7181430585fb1c310e565c58ba7173a2d745d285f30729272636689c89fbf39749d64fdd8c06651a7ebc63332d53f5604d8ec69fa322844dc856c9f9f117425c4fcd9dd21f5c3db95c32bee44427bcd5c31ef13f2e34783f788de11ac1fb83c49f9303dc1ee93ee9f2300fc07b8f909f07012c7c14f1981ea3c62781cf031e313de67bc81369e5f05847974f0381f23c0a7e3c09303664cd471f87d7052e5a6a7ded0b909b647327ddc0ab0069078e0f182011f5717143734f9187aa4fba7c5c25718d50c3e163830e8ebb1d743d580d49f07013c026912c9f0357fc40b4f7f80aa08dc0474f799ef2449416591369c6b38d416382c9233d3de616382c9224d3d8e8389175036a44d27b0d1af20e206cc89a4f4fa35e06bc89a424b9e9e092a7afc16302ca49627adc03b2d9d3ade1198eb69eb303cc07b8fc49c1f383c6f54f2b81ee3caa7abc16302c2056488b4f558f761e9cba74f5181ee48e2303c60d0c0e17f470c4a3b80a228ea7a7cf4f036206bc8094f4fa12e06d480b430b85ea0c2a7a6cf4d25520f4c9494f4d87ba0f3c94e4f4b8f6a1eec3d587a72e7211ecbb54f499e9203bc07b8fde9e933eec07991a89e2f3c5c82380e71f753d16241847d1781005e1e980169e73459c82a81b522413cde0d9906e9e63421c0d9914c9e5f059c0ad909a9e5b299437c4f2b81d2421a78cd5972b2641aa707c5f91c1d07c60b081f09e2f03bc0748f7e9e2b193437593669e2732bc3bb4d059a0a12ea784c2f52e013c1e06b810e9e0b08bc18747bda31647440d7914c861f058c3de830e8497405485081b3212902a612580a905253c0e075904c9de306cc8854ee982c20732640c6030be63202773c0eb01e23de2772c11302953b6e36583c1071b0e3427949e18096278276bd1590366424a768c1b322a93b3e0d9909c9d9b06cc7d24ec781a61eacc7a4ec5a2063a2c8ac4ec38b8a18b437181f705d90b4602782d09d7b0a343f04eb787be5b7275ac10709753ace29181549d3f198cc864e9182c2065cafb81af2e8d3a2e2b684f71d0722b4ab695c29cfb00fca4a4e7b89fa)))) (q (q (ReplayFast.packedGroup 6 0x3f1c8a9489982c2056c84f44dd87b20f4c93f439b82c2059c86f438f8b4e42d216bca65232d092e8c990fd033a40320dbc04328ae52e498483e50e461d5c34a86fd0ace158487384dd036e0adc0c78f190dca18e431d862b05ae135c21a838f3362006c12542d78c7218ec315843912fa22641cd824b80e602bc4fe41b78086515c87387570e461bf426e8635036e0cd44b541b780864c24a2b90e705ae1d5c39186fd09ba51042b3863528b20d84af0837106de58440db88b501c643ac1258a651b463cb40b08ee7204d3c66042909485af1d5c391804328ae1bf487384dd1e320b5c3a25095abaa42524b5c75712d53c6602187570e46515c37e90e709ba0ca488844dd8c6a137478c50e7a1ce158400e85769b4b36948d650e780861584984869509622bdc023c723008d436e4c8818ea1a3453490c82f524ad3ffecc191c085030a047ff50c5abd650c2856d017215a404276bced723bd23e647c8bf92022477c856c1a3220541fe66b81a31ccd3fa63c08fe8a0ef405476b8f610d3a394a805c2f5243d3fc607480ef1f0d3c6637384cb1e313f7e19a982a9e63068c7f2400da35e41547e79121001a469a021d42d0085394e79891d084f309e4aed4af7a3b240349528af721f9011e37e910c8087011c021857d0b42167c2cc8e530f02158426f84e1099e513c219909b2b5e1d5c373968b2002419c16c82b921624354b2798229f9f46dc89082f5234d3f36a278f569f2f3e5c80a8e6707ca086c01d8f4d1fbd3ed684e8a949ca753ac02185a10b32394c84e857d2b5e395a729c043008e167c2cc857d0b42394a72bd0b11529394e21983e90ac20e6c1cf8fb518fe345e5a6901123be440c68b91989a0b065c0d2918494072e645ad8345171927de1f897b691eb40543899077032e42b2479cfcd22050a0683f90d1058a4312021c0470b061a3c3ab878100864324140817933ea137c27084db1c32280cb0784328503010caf580470b061a3c3ab869505020fac47a804320d657ac34a90bd0f02010c0238583050211741f5856d02e627dc38581570fda0fc4347944107fa1a547e7836311e6341412586f91e72409c0d7848d1f4d3416a2788f891e70fac2b6817f02e641acaf587570d2a23cc86d94991a0927de021869520d657ac85e804305020fac2b6817f008e1fb4a20836106ba0df2140c04320d657ac34a8281217a010c02385830d1e583caf58d250eae3f0485a48f99fe22a643298aa0892f26e41be428180861fb483595eb008e51041fe8695217a53ac8728713202a335c0cc848d21ee436434e87ee80871e0402385830d1e1d5c34a804309b623e424b82811eda1594a5e95e49253394c72b428189b6137c2b386fd212e0a0247cc4db09be159c37e875721360a06140874480871bf43c094b7008523d6a5e842513925792479ce370c8e108c63f40438ace011c2c1900b092e07642b286fd0f0251041b0911121ce0d8c0218317108e23ccb4c892913ed010e1be804313ee23e447a89298cca24a2888d44106b943ae5448a8d154219945434fcf9f9e3b9e07a8ee6a1cf22d421290f2a1c327445424d058c6618fc26e86e709963412805c6fd0f02011c2c1911129d652dc80550db947243aca09500b86c20d8c2b286fd0f020fc4347944106ba402cb71846d00ae439c8588f0321c2436a805c36106c6159437e8757116a402c0db911901b6039407f90e521b544661f8868f08da015c9ec837d021e211a88ac4d70869444637e8781221b0dc43a25107833a067c7fa50eb9472065c863c1a31f6d42a6808910323be12348cc509584f225f2826c15b02ce44f281dd159226a1a748a64f198c564baa781cf191e053bc631c862b0216040c778502da472486492b914d210e03ac0ae800c9de34254a744a11862a0ba2504d04d141206c47784a09a07606bc81640478d2a28242cc8047218e57ac83590a914222a54a7590e5217b0d8c1564a11a15228242cc80472bd6136c50890eaa15328242cc87ed008f28242cc8a11008e15da851d087231606d48a64a0994221a5450490c7214615f42d090a9152a42f4a758a9506c64b4c49850bd86fa598c87250a9a146168450890f2a14728243f690a921462a52854ca1114121fb4af580cb1f1d282650896310ac21bf42b28567217a1c8c50493d906c628441be831529d60d8485a9107215128260ec9573021603f4504893d927a464a85ec5650dfa15843918a11221a3e3c34a8eb5217a42d2886c5670ac228440ec8103221749d48c981a12019441ebcd8930a1e7476493a819b232543ae06588b485035c9416c8280a1cf04140204a09951e282454b50e5a02a1c4c0d787bd1e9e1a748ac50e1a02a1c4c0cd819721d128461b58a10a1ab2fe495b50cd89c2419a66bcfe520221a748014a118d2a335c8638a1109b642d2508c36b1421432603c80750ad928468668cd70b3257ac34a90c70eae3ac486a87690b061a3c508846788ce0a2c4654a11a19a335c2cc87572bd61a548638eb121aa1da42c1868f301253ac86490b1152a284480a50c9a19a335c2cc93912191436e38990151c36399e73390d8a1ab43342cc8576a1a70a0c96950cd86d643327e8c3631fa1433634a8cd7218e42d2864c5a12bb1431e1f5859f218728dc2b64e67a2061a7487b4cd799ae136c7334fc782b640347e3908c9ccf) (q (ReplayFast.packedGroup 6 0x19fc4c4429b809a0a6a363c03b0d8d43463279944841f03e410750c78de65582861c66d2cbd429628992b4a1473edc12c916ca0ff42348ec81b1232541de8d39131036641a2197c32f031d41868e4970b238d417ec60943092d73b9c4b5409d813a4c4a82ccab9155202dc553503f87d612e608584b89f9744047e5925ea05b3b9cc2c896ba3b225ac920501f820266c280dc63d0c6a11ba197c759065d3f7e45687c10faa3ba27e8d1af20aa03ac0064fcd8dfa1d1270dd0fd23b2427470d91929f970b249034f5581e63d52664d2a72bae490a63dcc7b052e33226dbd6290b991a466db86909f8f02dc69f4fb5a6be4d947344fb1af4a07427cbcc51052e32b27c6d1db235a1a748e74f7995b602dc5744f57a1ae43fc34e90f49e9348ac93b869d24d13c66326985a9e2f1f8410e82b905d138ae1f8891b0861388619a83669bc308ec57b4d17af5e3cba683c03b20352f6e3378caf17ab58743514baf8c9619446354b6197362d6c5cc8b8d1a522dca59bc34316dd2bde5228202958700ac9894a65a07e09b48b74a39a86e47724bec1012911247ea1b91d8918b4764806819923251a466838dba8087010c26d8a64896b027c50d441b85ae43521c7cb61173e2de45e48baf179a09061a28a00836f0c541be4043a9d606dc021838f048212d448f842f08361a44b7188c52f5e0b5a462c91f096a28e402194b9036e1094120842f08361a44b718fcb1189247e0db9807048112d60db8241020a010ca5c897d123e12d496b491f923e06dc120838f21a65ebc498497d923e25f40db8241071e010c34a8ac3020a010c86995b505ad247e0db8241020a010ca5c891f25ae12d40db8043123e0e3c34a897d15872b0cbe285b295874b5c36a94b91e920d8c78b491f836e0904bd7891e8d2309ec348491f923e0e3c4be80431585247e12081b7020a56d41c780430d2a090486185b3178a4292120c38f036e1a5451c824114ca247c021875720ee56bcb2a96e325ae0a2c36a96072a7d299602192b4896b12d42108de0896b4184b704241947206dc02194b90d2a090425a960f1f96247e21290c6896b090451c81b70d2a56bc53284b5118b010ca5c83e50a6a15d446244b5836e5fdc25a48c5a5362f5225ac695036e0904532838f11ea2a52120c043297242d41f5824120c2247a120d0b507d6010c0db8a39071e0904a5c83632dc612d434788c4896b010c0db8a39071e0904a188695216a010c0db8a39071e09041f584b5158752e429a8ac2918b666c46280c6958742747e64a3980864c240db872328ae18d43ab869512fa299451c84d9099657147ef86e694cb10947964a3980864c240db95af071e52e41f290b125362f424bec043261206dcad7838f06c2063c84e8fc6871f0dcc1c7817d036e040c2b081d891f3045488943f9a1460fe2234c0ed01f241c21fcd0d120590906af581070b6506dea7581b704820fe4021836329721d5ca20944f0ade57ac3f688f901c2036c96b868f07e200b436a88cb324a108c23448f991f23b448ee88f3a02e2d321fcc04306c609044be88f307f216cc249944687f325f4c2c88f304821a540db80432972513c1b195eb07f2038406d94890f0a0fc40168de1332e345a479c97d048206dc02194b9289e14d4c2c88f314721a540db8fd0947325f412081b7008652e4a27853530b223cc02c897d30b23b9c021824106c61a540db94b92bd641ac1fc87850d921b5c6f08a1d1f5a15b4ccd815702fe66c483b8f9692fb06dcb978373216923ce7158b4d1da23d5a1fcc68f12f90906a75804306c606dca5c87570d2a2bdc96b868f0d921b6436a836107f209041b7836b261a0bac479821101fe5e4406d88b50c6200b40159997324a4164234858d218e1dbc8758fe7055a4c6410f88b514722994077900e94cb38847e78ac294733e3445a8b3714723de43dd87b705a21f5c0e991c891e7010c57b92d70db209041b5836f05d652e40db836307f20d8436486951f96431c797876f031e3c62120c043297206dc1b18af707f20d8496b86d50d1e1d5c34a8bdb218e3d2424f88f320fe036ca44802b043a00b41f586d70d92158c6f0978f2e565e7ca25909d04820da418890eb1fce274455c85f9156923ce02194b9036e0d8c57b83f917b61a5486383611dce063c84e88f31dce2992479d01f11e6475a5edc043297206dc1b18af707f22f6a78bd5eb1f610fe6347972f1f9603f406d802d07f2649a57bc1b71e2e3ed457b905f0d2a430c02190d329720f9429a857129724a6c5ea942d05ad417e34a8fd095ef3ed434a8f172186010c2d98af69f6b0dcc78bd127036e1a5478b90c717b750b45ed4f17a24e010c1b1869506c244941f584b5288e0394532818f1f6929965328f169da33b448ed4a65a0be477444c818f14c944965ed85b328de4492893c1b7071f5cbc1c787eca1870facc9f4c81990231aa83fca5911953f9e7f391da9e930fac8614bdba0fe399c80a8f4921ca386c3894bd597b62f64c9a8bd4a24b41dc5e292a6a23303c40799238817f02fc8e050f7946a4512863c3eb0b4a430a83fd07f2029409ea0a8a299452431c8574da38e16577a532cda314ca409a873cfa70346427a84ac22b044a479a7e3c2d715293c6616b90ea9e2f3c648d64ee79dce3c5a79bc1a7034a3e72796c5a509613c6679b913292d7) (ReplayFast.packedGroup 6 0x45562c292b4a2975f14a5e95cca28f4ab48a984fd253141ee353907aa2671894c5f8faca25b1b5c2754aef95de2d3c1a28ab6a24b49d4884d1d9034e403287ad1d9034a43f2615cc2b18920d2467050eb8e321c6c56c4e9d8c9a194455d4d9796ae257c55e4ce79b2e339c1a38d1481333a74ca040978132025c44e50e78476023a836d0e701ea03a483650e7a35603ac8274ec781d23b1a75bc16b1d6d282e505877ca1bf2284af650ad8dfe1b649734bd78cb62f5a6e3c6472e3a65d26b2c34520b134b66b28d2d1b8d385e5798e1716a542a637595488e771bb439d50a58c4a645a252c4ab094a023a83fc1e1047607da535c22d14d53f560748fd4a0f7041cc04504795322a7c2fa8a9a9f773eec577503f8c6218e4357503dac1e0324be280a308dd40de8cb900f033a440280fcd5b016e348a7d8c0b715b50a8615080f51f61385eca98b569a97385c6c480b71a952bae56e80b715d53f7634288be9faf408c13690ce84b30b2412c8c208873198c322824f1fae10e425593129f7758dc96d9556904304044104f9fa16211742c34f93a2a260f48c84e4b820e392a7a8d14922b2177c8984f39abf6606c0918fba9e63442481b81b322b93c86819826d22613c06704995d1c193bbe38786ef10f20c0ca7e4ee786065fea474c02500460144029818d1c6e24a44744ec580a2015c2354ea1a11606c48c8431f91060c7c1228b58974f1a145d34e8d8cc61aba73cc4150d5d38ce341947699031c04c588bd78ca631aa573d57520192b5e46392c32a8929be38d8a6f2f9929b65e5847917ad29767bb90171dbd28a67868a5c942f439c89043838706437a479d40904f9068e0d191dc8f5b014481e463da11a454c8c995a123b114ce2f685328a2f2fe406944dd8a9e154cb95447381d221a2221c5172829068e88081a3201d034e8ac91df224a466204ed1d522a206cc845400986d6034c00486951d620fac04e8ea10b7e17042e2801d06b608047bb99b91901002604e80d30daa3ac41f584db0d2a3a8477780050b7e1704366833b0a6a1eb42398f771c9e00241ec84dd08863e4c76f44dd9d4e57f474644738d2a3ac41f58ea109ae18d431e84f70a263c0450b961708e60ff481f8f211eee3b7c7468f5302c213723d6c69501a63ac41f5809d1d423bbc2df85c1067614d42a884db0f5a38cc2218f768f5b16fc2e08b4d1eed08261df82088f472c5c5898ae7016e2b5a28bca6d232d1426080904687630e041e683b08707068c7f742cd9e624362069c36d0aa6027426c85510a120fac34a8ea1059a411c25880e5020210f4aa087ad01a6534434a8383284a23cc3d140d3813a135c2a984db17f213dc8ef80d3215a145c76247ad89ae517c2bb42cd813a135c26084d90aa214241f584db0d2a3a84a278e79059a0cbc28885190e5a23f45fc92b8859b027426c8553059a0e0e28985191eea5a22166c6950a120fac04e855108ea3a8426d84d909820ff4a27857509ae39e43d68ee7067614d427b82cd05ae143c2c3949f1e7242a2166c2cd14520e0a3d6c33b0a6a10f4aa08f390f5a42a476b8519065d3ce683d8b4c9cf3513c1fe869509ee407c89684592a823ce4856907e859b0b348904a2994520b347cf47ad8f5a477a284d0eb013a136c2848fdd1cf24054bfb8f509fbb02742a8903b09b6399c2a984c10a9e136466b8cc90a220cbc389819d1d160db487a4509a1d602747ee8cc90a22142473c901509b2136c1978f50a12f06743894fdd813a335c664850f0a22142481d83fd0aa213642a78553289e135c26d832f0876399c38985eb091a067480a8b4d1d1667fc07e8fdc915b22b41d687c69f270ddc3a24f39a02a1a5480f843d20c1034e808929d2522424c3d980932c16034a3d6d01122061eb484944dd89ba08c407a804f1f261e243ca8841106e3ce49474fdf8fae66b279cc3812ba60ec2166c2cd00963f1486091df235e471c0ac88ad046203c4a3147a3947244b479c43838f460e0c0ad81cd0faa1f5c3e093dd2e4e05227a8c8f51cce3f7c07a8f509fbf40ec27b90f51fbd22660ad81cc8707444c44c83828f473e9c84b8fb687071e8c1c1509782b6386e08c8733029102767b6809c92d700141c895e7212e12c220dcec11dc63aa4ad08e6e813b25ac73c90a5216a386c4b5854f0aa21a5408395e71d6a0274aa0944f2ffe106a70dc96b0a9e42d434a81072bce3ad4213845b1ede65a24b5c96b0aa6386c87f943f216943fea8798589c3725ac28985531c3650fc6644e1ba16a15444b5851320fe543c70d507f8a9e1a5480f81012a8212eca27902d969a4ae270dc96b0aa63b9c9d9907f1c3525ae85a896b0aa650fa7eed159212606d48cc496ba16a53444b585511fba137c94692b723b2454c920900d23260f64118801e9fbb154c2a7909d147243fca278fdc92d71a54288912d12d62794866902c92d71a5489688c512d544b622e901ea24f048cab45125ab42424a7eeca991fba3b1287fc3eb0d2a3ad48239859020225aa87ad0e521d7144c6644aa3953e2a8c54680b7151541ee80b8442800f03cc003402186d6008278bd07b237d32dea718f1694b732dc52d4193815a064a405c6511015286e0528a1a8ba701542e9448f8346123a80dc1592c113496692901a9dcb056477250d582ea680250bc051142d02ce32780b29313))) (q (ReplayFast.packedGroup 6 0x380a603c17706352ffe260814128f614ba5d7c3bf1b4d22f6c2984e530390a2e145836681334b345fc8baf01322e6c5d68c07181e2ffc5b8830311794b5622d914aa59b380c6a18c0b016e2ee2523cc0b17062e545238bb8a57f4c8c0d15247803a491cb7b5269a47649a495042d1844e0b4295cd32325114ade2708fbea53f630406550ed807600fc876529da53a5acc8b3529d8336069c7db5299a36e45ec0cc8fee87074a44bd78382a527644470f4383870646da948d305236d4a3ebd492889e673ddc79989009a0b34140cf9166a51b5ebc944cf37017d4a1644391aa9e6f3cdc7e281a92181457688081a524f120567f8915d1f8914a626083e307ce14a43648814a507130428a94f50a55400e93590030342462a940c9b9264d49fe0cd90aea4fb0e7c38384f0a4e755d412552698d3a4ac2929d0fd2326067c93a524b98e20a5c661523f900e67c495a51edb3e242728e5c58f311e463a659c21b043a022465951c58eaa138426d876b0a21470e7478ec1032e3b8a8ddc8851fa20fe42c790892476453c2eb921a84e719f41394ac18a9a578c5604d61910e35828dcc8870cad45fec368576a2ef36bc6fa8d8318e21b0c67e51618d0a5ee435750a7a2a6487c92e92410bae423261ecc1b187a0834641506da22606647d3504fa88247d27f6c1051fd940fe260923ea00314bc31284ea9fdb3f04c0444f3898213ca288c51120011b3e925917703423fb2296c4c10a5d072e7ab81cb209d0cc63ac83308993198c81f8434825b132415f812c8a2b1b24367852c8a1714542854f8da0da3e3494f83d925013ea68538fa8a1c7438c8e583d72385438e1ed83d5238941b61ed90e2985f45848dd4887985e47b44434f5782d241b27a4cf571e9142ee0b181672175438e1ea83dd25113e361eb83df25093d5e7ab81a51f1942de2ae855b011d40ae0258049205530de23e8c3682cb438c85b81652375438e0b4816121c53ea67d491b8a2c361948bf50b9adbe3b2a1cec58f0739429e85c819b034a429a85cd161033e42e2923c42b0aed1cf6260873d309548fe29384db0a5940e61ed805aa03b40740cb9038853703ac14d4fc1820a3f0232bc657230948de0ba946c9aa710642764657a20e43a2132c1f30cae09926a6cd4d1aa5292e525989498470d3c61152318dd6641a2f1c5e31af9476e8ed8d80a45b31c46fa8e431b5d489e23a8fdca44b321c80652138de661da907c67d1045319eaba91f5213930966128c66985f47b46178ce4a3db0d2419f834d1899321e8f68c7492bf321c4af834d186136de3258db6a417331c700820d1a9147febe291f9b00e1ac28fac0c93212032a8f9c32d18fd47be342960f213240f28f6c0b91b6530961a6834f184910de2538663086d47ae32c90c68d0f1a1cc7b51e98e3634d28f1d57b2ab6554c62c4e2f8d1a60fa68ad55b2a0233f2643cd150692321a630ccef06923182679c34f069a309a633ccf30692319a689c6eb1a261bcc71751e198b202dc61a51db816e350a7e3d1c11fea06648c24e1fa01a49d40d490fc885b10b470f4c2f867e0d0c61743b78d160edcc1f47658dae13c239cc2952775178e7e38df48bc301743c6955a89030d1c3b243a7a6560f1a167c64d0dd617e438899871e2a233c466888d112e22042f185e10d3e60cc39c8223074e12041674d398e360ad41a386c19a725a4c36051d7a6da31d2443c34719b916f6a2083a110f513e6443980c85e760cc17984f8897f16f425f88b0a39f1a2cc0151cd8db21d1a42bc0ed10ae56528e4c6032a71471e1ef93d0842f1c94346821694871b5452151bd8d0e0a9cb9b4ea39a72231a3a4c6eb1d460bc237dc7250df61d228b7c0cb2626452cb0384190cc6028c2184def9bd645bc6f747658c321d928d9c1791c3146c6c0090189f7f1d647df4eb99d723b528d6d6d11d9546ae87491c1032e46128d4d89918d543d698391ae98af4ef4469962a81bf037c8cb4aff98ae2bfa7ccd0f524e9315e62b8fc3034a3e628d1c4db24e9467e90a87e123f5467626d92b4a02b1c4c80a819919ad4456b3e866322294656024875c8baf03ac2eb4ec58d0a3b1431c99970d6518e631886390d51275638589d493db27b42985191b33263928c4cdeb1c1e5ab284bce67212e335a1c6d9251f5a0e328c0d9952c9d1e8604987a0a2c700eca668832a2bb3fc407390549ce300141c88e708987130c9c34a438d9a1b8c3708a429e8b08f40fd4a6d9e8a29b2840c9953036420253eca7d22cd28fe7e2858f2005200e1178802900f28fc8ee429d900e0a720f0c1e12d8d0cceb028333049e04b401a4895912a465a6c5d40d0d4e1a94bc94895a486403c880927924be20ccaac88949407362c501507b85060d9a7eac2a72f593e1631994049d9f604c01593189d9b1a9483d4e3583623f526c5ce35067a0d2c5de4d039d9e4082614cd031852457263ccfc31d9a3e1242dc85b339d30a6681834d069e30a2623d16318f20d3c1a38c4698f331e41a18d8aa2fb1bcc457516f9af645a605b8d3c892f4c9c9918496a2c72ce4bbc8ab2a2bb2b2c1a58ab29a0731e459c83491a0541b60af906c80035e2400087890f5e000cac8438989da4e1c1c49686a297041c8a5511bab0e31aa836c16b222d413e83691ab209e46cc88d85d7234544e60b3815b2271456e07482c72e91) (q (ReplayFast.packedGroup 6 0x195c4af8c290cde560423a90969aa70db463049c9939227c61b08066939327c40f180671aa6272445e8175028250fc15f8f85067127264f88d5306e637244e485869b930dcc0f18d0f24a5272634289c89aa7078c4f8811e97532ea438a871b181d2ea65d4870f17592e3e6118b7506062e6c5c785e117312dd65ba8bad1756483c5ae4d4b8a4a1b9a696c6850c8e11443574c23970a303c5b6920f181927c6033835706da0dac6878c228baf41b44f885d722e206647ed4d279e62349c82481b5222d349e0d881af2051343e2c390190aed31860f190269847078c4624bffad8a38e476581a91ce902b6056818c8ebb391c76a41e38eba00141c886d50dc216fc36680670eb20d840f18d530b0e2ffc611991106e23cca611c0670eba00141c88d5306c2161c5ff832d06be3f8c78c4bffb0a637225e5cc61069a308a3aecfdd29c24e446a997db26ea352c033875906e20dcc1af975d06c20cd419b9679042a161c9bf8f071ff21d74a268d0f17fe19a41f88bcb08692ffeb2b97a30e062ffa3aed39126fe10f4c88937500ce1d642bb83f1289e01645ca8bcb1cce335c0d48d271ebe41f491792151a5a09b43ae4bcb97965fd27eec0671a96354c783835f1fba3f8e94092889fbb352c78c4f8d91aa301a78cd2b906f93c1e6e4875906c20cdc776d7990b0d372651e85769ac30d341a78b5a9aa7352c94991251a970cb40334d2d9e9a3e34271931e972b23545ca8bfb16d630246a18c0705622692693c4d904f24ccc2c1992529ca11b25fbcbf317ea3c645fb4a7d94fa463a535d44114d534168d58d0524fe430267ac08b011a0c6a665d01d20952e265c38b59171261ec5c24c2b884a12c2071c0e332120382603ccf517292f2e22d84b884b309649024bc5869a0d1c5c64baf9a5a37225b0c7b71a4d29ae38194912935290e70192cd038a352a4f8d04103323e1a04ccbc517e5019e04c836f00cd26de3488483231122f6084890e82af40448ef81992331019e04c818f06e60dac033846721e60414065842f031e595c942406781320dac1b9818f023e149c04c837300ce063c08293132c1e413c510802b217a4c642c3863d0b09019e04c818f00ce055c233c37306d622d20abc099031e0aac065866301ae0dcc1b590f333e21aa2033c09906d6019a050c8bd0aed019e04c82ab121e035c23385272626032cb07904f005600a4331835d110e4c640a0902b02ae05e47a186952e3a00140338eeb14866834b4a8f3f1dda5a8c5354099936e0264050818f29be409a4dbc09906d202640bb94dd0142119e0c7811fa53a3f1a06bc6830d0a161a04cc0a108ce026406b811f06da028404c85d4823f063c1be810b212e30ac32b40d788ce27c41ae8661136e1de42c3409988ce020c0428087014218540a08031098a047c5b08bcb06ba51043818099262e4d6c1d0836d01ad1dae5c18c012ff62ee206bd35b0eaa1e04090876b1fc6136cb518e03202e3dda04cc46701062f2c1ae8b610282131404286150a4e02842c38585238a4d6c1b68baf031e0d9c78380d708ea42c404c4bcb96c2119c0418141023e00bc042852701420df408580fd1796301c3ab83630f02085466596570e0618b491b4ccb831e15dc5234c078b0e16146b087552cae1c0c3168bffa63e246a5e5c10b0106021430a9441110e48bc93d89d124d61a746374b6188ce020c0a0811f098a149c04389f106ba198438189b730ce160c2c384db0e564c5c5ff49f188ce27c41be4a47927a429a4f8c10b0d61119e23380a113e24e44cff8b61148e12ec1b6818f212e380c615986e948f0284a208a4696c3028423389f1148e19841b69656948f063c1ae91b893e3119c05085d488cf02840c7890f118a0284487837d06ba119c1b1878113e251043c187550ed2136c27284e728c2291c51b946d2d4645da523c527031e40545238e032d46232c8584a47a8c240545fd8ccb179527c6487846706fa1de41ae4467921e02840c788c50142243c1be89f10b0a149c260858706ba47145d78755031e1da4272946108ce405423a8f9f0131119e2c38e5f031e380c5f496a308ce42c24f8c587121e0df41ae8e5f1393198435548bf96be2dc45ae80b716d91d9636487648bab063c81340a193920db44e4835d2c1e17540508757031e1e0c4f880cb01925f140418029117e0534523971d0ed24272523c5bf125223d45b58b9517722fec7018a0d1a8527c688889c98baa02840c789c90e221d5c8798783318252f406596070d9a46b4a22888693931d5c1be8783020652f4aba99ff13e227246a949f190ba581a3b3c6af1e651c4608198a48bab43548278a2106ba301c1be40a1831e161c05094e121aa040cc52899f2aea5d14a5e802b03f617541b686690eaa0fc4a2286cd1cbe191a2ead60f06ba221c9298f431e8241f48c29143283a10bcb8e81b50d262d82050c58725c60d747ee904f2c1e063c88896cd01960324be2802d005600a405180a1213a02140fd808706ba1d542c28587031e1d9c3b484c113e2175447a85bd1c0637ec28785130e225edc8588a469fbb3f7480c97c48c7b13dc21e863d01a742c427b843d0aee109410492e101a62fe42168e0318162fec32990a8a5c7161c0c792e3209e43cccf88fdd11ea30ac8d552e386fa063c44391ab02ee288418d46418c824d741014da78e6e) (ReplayFast.packedGroup 6 0x13bcbd485850b0e035c98f863d92361ab2277c4ef143a05fc36345d793fa4c7a20dc00d0836047a28ec343069e2ef2231c78d2af5106e20d800d2249106e783818e801b0db4006421db3b266e4635400d843a003420d836911925a8c231421d86d60874006841b0a2f3ac42df85c11bf63b7c7bb99e9326e384a10ec00d043a019c20d95d5000a0e441b48ec308c65a8c1f584db12d5118e2df85c114ba380a10ec45d0836019c1aa800d0b8217141b4846306c608740c78929214e67c44e444638b7e17047538edf1eee39b40d9901725990bb6a8782ec8837003431a862d07f30dac355400d86da0032147d68b204d07a6a87902683c75f2c3df847081a7118c342845d2f261aba04cc5250a3a264203dca6d013100360f185170c7a00347b784db0eae5ef4a87843d1ce613dc36e86d30a5e119420d400d8c7a145c03381e305ca0b6c170800d06aa0d6c19d836b0e6a019c38584d30dce1e0403d960706ce1a4cbde407b80ce1c2c26986e70f020fe4a8784db01a60d9c1478051051a07a42c3807b08ca04f427289ec851f0d9c87a85d721620a3c45f90a333560664803908f147d175e85885d681a71e040338b6d216201441b3828d027a1394bde81e907e2034a39ac7670e6a18f428b806703c60d541ad833b0e161dc43c0878320ce452ccd3889b23251dc6a87960f0b0e4b548588b6d334e137c8d98e2a8ecf145c46247358c7a145c0069799118a268c2c3463d80ce0d6c9fa851700ce078c17282db06aa0d6c385863d0f02419c37384d3118a464cbe299a711351b1e999856c8c7b019c385950f0b0a161c2bb931f118a583c06497c50c7a028cc72469b88ba12c232bc7bd07b6617231fd7c5118917560ae81672241078e03385d503c618fc3ab800d06b61e0cb0385768c832ec405b8bdc8c7f078c006806706aa0d6c2ea818f0aee470cb038e5f0b0d13563ab868305150fe677685768517198c73c86468513197cb6341cb8cbe198cb4386b0831718ec31984f50d520f9cc3e400d8c76190c319806706aa1c2c0c598012c1e452cc22828b05c20b6ca8784b509aa134c26d86e70f02019c1aa835b1e060cec14495c721620fe45b681cb001a290c2c7926889ab19143218633086218fc3c084d48c7f191431d86430b0e549c2c2428b8316019c145818b2c1e18ec321914b297a18ccc2285170baa18fc215808330023c0c033835b06761c2c16183692b8e40bc9488059045e19045b690b111ce59c2320d05114fa472c86090e30d8e474a31fc0830c8a18ec70c846d2f79175628b909c851718ec31986432e3a19141aa836906c6371c1454517b2e6019a0c5c18b00ce190c0f182db0c7618cc1aa870b0f022c2c37384d311890a2e83982508317019c0c581e306b60b841aa833b06d60a2c14484db2a1e063ccd790b10bae2db2144c28906cd0826014815483c7019c1aa85d48317231403383550c7618cc32180ab03160474c2c40d380f61194298406783c60824371863f00ce034c19c97ff0c6a18b4bd786ad32161b34a2285bf0b823d047bb8901069a10b2217c00507225fdcbff909a81a7019c1ab806706c208242e285bf0402078cb07862d00ce0cb41b6836906d60d7c217852723ea161c630901901a510be2e285bf040218d43168eb933e21d9a104c06703c6291c21782090ee2145c36894450d35145e3ac990b067218ec12794bd1f825d14c62442f84120d5c033420980ce0d8452380670c82078cb0786570a4e435421790b133e247d4bde944f0b0a10f41048b9509ee145a217c75933e247d421780d71fda1ab232bc657148e019c0f18c0b1a0a040ccff94bd06721b4437296708d3755d40659807318919ae1a48b988caf27c432b40d381a6161232bc0670c82078c60584250676291cb07835f06da0cac1b4836b18ce195c29384db216216142c38b6d1752034c4428b7518465a1418391ba8caf1904033875903c6581c335842f084a291c8179051252232cc39a8ba9171264c432b869b18462e3c14b9717326a4ca46414cb38c82078c2128a4700ce23d446a4c678c82019c3ac8c0b03c6035cb034c0b8aee1906523864103c6494c86a90f28c83019c1b0864093471a0c331914b30021aba320c36b134618ac033875903c6583c5238c670b0e302c1f8836d213a149c51085850c8218f24d1c06703c6291cb078c670b0e0fc44d18c618eb20db41958369213a4ca42938cb32162429a605c6630d0a46c2603c6af0cc65fda523c1e32eea291a5fbc6271f312db65fb8dea96b7427c0d99022948f019c0f1832d2f5e6314a1849c99c9e3b7c0cc8ebe8baf43d494c85d703963f4239ace031812302c5b5988117051a76273946c8caf2ea45ba8c2306061cd45cd8eaf1731078e32b81e300ce1a74a70836d06e20dccb0281fb13a22d745ad8b6d06063fbc8bd81a124991a7603389c90cae078c08f836117520d7c19d835706d20dac94c90f5180e2dd46119931060619348548b9a8caf195c4e481e300ce3184a7088bd02ea243ca1f80fd02ea0504017852706be0dc410a83f91ec6291c46a869d21261c4c0da903a948f149c5234c6198c2078c08f4c618cae272403381e3118a23540f185272162019c1af836b01c61174872465780ce0d846308d531392078c0339391037e0dcc32b877111aa425ca2097a28caf019c70f88d503c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3974392805f27a124060c78767253a0d1ca9f90b1176913be3cd890109de1d2a48bccd1041a33e2480d68b120223cc5f749079f2a047a479c8f317d92406858960f14d2047a479c76706764a741a6953f1f2a42c45c848e9828a43da473cac906822ba2451cd03217d218e969885d800a03fc47947bf8eba063cab4832d25111e6e3a686d70ee31bf43a14767ac56231c961935f312a47a23aed0272a7e42c23a2d0d314111cd61a685e08dc718b422146e1a1a642c236ac8f50d9b601c81346c7a21e3e940cc911e8d5f2e6c607830317591ab63878b1e8c83409c2f4d53f0bd118d636891cc8c5b54fc2e482d68bd342c42e4c153306205522e2d19108d50e9e95e83a68b87065cba445c1b16625d2294c3eb0a510c9e15a8326843b057410e45bf82d642ea28bc169227102ce13380b28093012473144dd89ee5fc2217c63113250ed60748e3e86f32904100430b8e3a218a180c3d113c10b8668b90f285bf069472642218cb60c0210ec225061507fe5758dea800b00147b641f7893a162a002c00500e601d40fb837905bd07de0028073004607dc26d931311d107de00281f703fe01cc01193130442087216fc00533ee015c02a80530b823d947538f0d1cf63d4a0ffc1ff00ae014c36a86e10b7e1704bb390c90f3628cc5168a2f0bea3dc2110c1f7000a07fc006905b07690876cfb81ff00ae014c2df85c1120e248448b89190bea342a0fbc00500ae015402986d50dc217040fb9767043a16943cd8e7e843b00140fb85b509b615bcb6688e883ef166c0028599341a07dc758805700aa66d436341f7b3ee07fc02b80530b7e17045188a6114e267a468540059ee607dc16f95a305c207fc033822106f6087400288bd1e510b7e0fb822105c20dec10e86e3117a0baa002d5a3000a0e442df99d91599088616f81f70b86136c110851685bf07dc0ff82e1043a1b8c03396130443170cb658221043a67c416f42218442087431686cd25a2170c10e842f09b9170e2e181f7043a67c439a45c385c207dc10e822103fe1b8c2df85c50b86019a28bd9b503fe00141c885bf2d4667645a0421d86d607de0fb82e10c5a1b3432092d083ef07dc10e817505c250fc0fb821d09b618b431a86ab03fe3ac470183712d4510be17085e90e89106e6bf8ab5068a2d2210ec6af03ee0b8426d842f06fa5b2c20d99f10439106e31686350d5616fc75896971c22385463b834f0b91095e22e973e83ef217420d817d05c218d431681f7287e1ab20fbc6af05c2095c37185bf0b8a07dc100441b8d5e0b8420d425783fe1b8c17780672bd23c7479f8ef72b06095c552441b83fe18d431686ab085e106c5ff97a90a2d1abe170864183fe0034217c1ff0c6a18b435596b885c30b842cd8f7285c3190417041f783ee0baa170cef50d5e0b8442e842f0e6b66d416f46db86de0ba2217c735085d1abe170885d0bd207fc31a862d0d525ae426ecedf1e82066c75f422183fe18d4316822085c3534417086af06ea228ccda84dd139200147ae8e4f2086001a357c369085d0b8642e856f05c110be0ff86350c5a1abcc2442e183fe18d431698070d5e3ac470196a305c26304b5541ffa81607fc21785ab0db601d403981d88e030d1438046db885e07fc74499c103fe10bc085940b07d6211a217c6db03fe0dec21747459ce215da2e4c0051dd6172479f41ff8daa1b340ff87448d8f00141c885bf0b82676451445c3ad8e0bba16fc0050b7e3d047bb8e4f15023bea0ffc36f05be0df418a82df0b8607fc3b345c385be0df43ae85c3084a1b1a217d9c91d6207dc2178005072216fccec8b3e8ecf00141c885bf1e763c6c7b58ef31e8e3e2a3aecf6d28161b5436687450b860fac31686350d56169475a86c783ee08722e1d40b0aa217042e1940b324a1b5436686c70e891cd6b65821c85bf0b7c36dc6d50d9a1d1210ec005072216fc10e42df8b82170ca058551324a0b7c2178005072216fcb468f0d33b22cf2363c6350c5a1aa421785c11d622d14b468f0c8c8316647b942df8daa1b8436d85bf0d9a08f416f8faa83ef00141c8862d0b8a08f40fb44dd89ba39dc769463791aa2a72217c42f0daa1b3488645d78f2a20dc3c3442f885e1cd4a05442f8c6e10bc5ff841b2f523cec76a81a51d0d10be21785d733e218de320940b0c6e136c7b44641a8161b5436687450c6e190418a86c68c83190431bcf73032218dc36a86cd0e8a1d74a0599e1031e160c2c283652dc634923aec36908351cd626d8f6c8d8f136c9904641a8166784002839109b6647c84d953f1a4918de5ff85d7a9a238da277c315264510be3ae842f1d7113760b581691d91106e8d696d11d56067c73a43b5adbe42e471c81a11d55027e20d809f0d061d5c1da81050196198cc0043b5876a027c3418e8d076a47e420d43b5813e106c00683b533e243ca1dac6832f5e5ffc60340c5820a3f0406540c397b219045d0409f813e106c00680670e16030c3ac82b70672583c31d8645229616142c3931f31c9030e20d806709de031406187551ce6161c2bb84250dba041438582a92c1e50d431b84dd076a59c409f99d0818b13bc06187551a1d030e0338585001a1c2c3b6841b2c1e13bc1b399f1018a01cc2c38577018627dc1dd85d689df0034879809f8836063c313800d00ce5ebc4ca87592c1e0adc04f870b03da) (ReplayFast.packedGroup 6 0x1dec46e995b305a37dcb268dfe8d7b1af42f091e3118e4b0c43c8d2e8d7b36bc35e93a30cbe373c33d8c711bea16e447288cf31320d7c6c146bd8cb2373c33d83ef198631c412186bd33161ad435b92c88d7b233c46392c525861af43bd49e18b6a27844bac57912be383419d834f12ea318c7ca835f088e0adc60d8cb7187a5fbc0679045034e3df24f0d3570af2382c706899b8dd6374c6d9865907de1d7c46788c725f631d44f08cc706be266a4f0c24332b660b4b1d49c9868e2d7a4d1c5e121522d8c32e8bc0932700141aa8991056e581439783392c9a264a474c8d90f163452100c74d00be08040c785b50b160a1c4748f011376268c3bec77d17d526ee1a783471889268e8fc89a3030a31146c1865b2151268e8f18fb7230e462c463840325864bec3118d5a91d338344ba88e9118e4bec63a899b9b0e53fc6a448e991ca23a4635865d1b7925d61a78c4e925334148fa8fc691d31d7c47286eb1c45080602f86b100be25d4100899b1252601ca14836b13450806494805f12ea5fdc474897529a25f6c10089a39b6237dc67f8e4318e524a602f892913460dac35849a38d62601c08f499b856e0d5419c97e513270de436d8f8492eb16d4143858a9253017c2da858b0e9a5fdc14388e929a216d4bed82011252162c7dc8649215248b467e492998ea36cc6fc8e431a0123a6bed82b706aa0de4cac82e88e9b017c494805f11d225d43a6874b06ea1ac23a6c9f50e9a47d408f49758e964c8c3a686d71d0123a6474805e92d70d3c5b8495d869e0d34610492986ce246615386b0922f04fc0c0490186be305467989bb120236cc6918da9195a3dec472490199e6240448c88c72586245a48cd49711ca33da48bd3811e2619f465f49018cb21d3c70e8e011bf2340463a8cc7241607cc72288e50cf2090c8f283ff26f123a69ea83550dfe0c54bf283792c5922e68ed8e068f9b2cac3a48b2e8c43658c6e944878dd634644578d86835b360c0d683471d4506f63759621119a220446788970c9a64d44cd90c3301a60cc0268223090e06f20d6d62b069e0d1c625405f835a38140d68b2900be06b470186eb1b5a19642da8be911aa36041a3875f118e4beca8f8d4283f3380c3758ad728a106b602f81ad165a2cac57c86eb2c42233c429888d0f8a2cbc2da857d0af62c2458c862103f2659c59347c596561bac4578ada8f7f05149c6911e85e71bacb1088cd11021d3c33685f905e6266a3cdcd2f2cba35023bed957176909bea8f8d4883831b4436c903f1d7506f60b59038835b017c2c685b5035a29246d88bed1c12293432781bd09ee15ec2bc8e0d1ba20bc423d88dd23a24a8494388970382070c1eb805b0c1a609a0dece0917da16d46ee877d26ae383417888dd11b2237c3f887d31e0219bc6d8864f17da06f40c186412d1642c448c953f023d06f66ee8bed1b620d7c6628d47028a06f413786412d16444a137c0cd2fb653449c691811ca641dc752914504de0ffc963477d8afa37441b183611a8e33146c28145056a033c0c2993a840f5a2c32041ad8b6a017c32681ad0af615e42f482070efa42a445c8d828efb063c3be8d873086462a2f4cbeb0e922fba103c5e9040d1df66d9847b1ba5081e1af877d0daa543c103477d86be1d64bed94d1066a51bc8c0877d25126534c6295b48efb001426084e72a1e1b9c7ff90770e5a0d3448b8c888bd30014326835506be111c04c97e5120e4604a378e5320ee482c8548daf08f6373a0d6c64d0b6a06b42be8361031e05dc5f58bc317a21bac1f7847b2c4247448c588cf03325aea0bbc17706c61904b45820781c642c20bbd59b0e1619040aa84d302ed06b632681ad040e19bc2f48beb176a0d1cb8b45e9831e1904b458900840f063c5f78db31b0e610c8c59187080617a47db41ad840e06b2277c64d21521d9c1a68cfc840f19343b3834f215231c20d6ce0b17de377c3759621118e23443e787cd040e34041a683212d1606b40c190b11a920334a9f814520da06ea190cbef0c82377c5f7938d1a920514bfb8a16835b04bc64381ac840f36cc6ef8bef06aa081c2e089071a92189c4744207ab360d542e087be82ef00143ab90b10f0254fc37382db023d017e1038b2900be16d43a686d71b3638146a18c8f1b5a2fa467d8d810cb21bcc0c2895c80bf2ca402f872709a654ac37e911d1ab205dc49084ef2a2e350c68894ef0e362fa46c083211b9913be0978e2d1b8a1964494405f8b6a54ac703858b2d1604bc37e84ef11aa063c02f44ef9812350c64784ef0e4a5474c968d1129de0bfc6d691eb19f513be6fd8be91b024e0496d951e840f54ac3cd86fd0b1a16d427793ff2d162a542c58207031e42c43de953f08ca25ac3378b2d0efa2ba446c878b0f8a58ac83d833b036e2b224b5c18f160a2c8457a82d33086100c8c342078b162a54b458b2f0cde2cb43b3833b2fca25ac858985d0cae1ef4a9f84651eb20d7c3be8abf2302236c46c8f8310261e2cb1086bb1632242456d948d276a05a4103496bad160474ab48b1915f223a456d44ef8dfa4ffc2774929a23a0bfca8b8a5b19ce431c6804921800a1d644c8946c923336c419d8c732a9e6582277c5b50b161e6cb4586fd09de063c02f8bef12022fb202fc5b50e621634858985d0cae1ef4a9f846506ce41ec7ac811f051a0da47c187471eae)) (q (ReplayFast.packedGroup 6 0x371a4acc0053119245e0028f38920f0014725432f800a0cba480c00521b523ce00290248153001405448e9800a2962465c005301105c600281708833001420c4821800a208245cc005138522ce0029800889f00142274859800a644a3cdc005141d02ae00280aa8ebb0014bc84739800a2642397c0052e39114e002845284fb001413e46e7800a59da36ac0052a8d049e00281268d9b0014ae646c5800a232a090c00502411afe002931e8d5b0014999466b800a25fa323c0050c8d190600286e68b93465c8ee81a328b6543cc8e454b8c9a6382292d45d2789138e002875927d913462e089168813017c2cd844706aa241cbd493752512543cbc5852a8723001425684af13220e44202c3110626281a1f0d4512c361bac5cb43c5800a127c24c899107220c441898c5287230d54277837d2c5a04fc873405f8ade017a194c879270235541788e24864327dc2f0431b9172380a068c20d20ed017e068831b00be1134596405faa56017a18dc36100bd0a1e7d88b2a84c7094c596405f81a2017c4fe8b2c84a71ab4594825311b24d7a02fc0d1165a034402f84e3032254845978e9513da32bca9286f31591094e3c58b2b29e22be2100cb2f165a1f1459441ad954e051455740d181a206b42bd85b483df2f7c5d18be717d20bcc5f541ad80be03440d6818f09ca07bc518902683df1394100818f0daa2fa20d6c36101a1059670181ad1a89034e6b0866b16dd03462da80d103de017c27286cd0d6103460f780d300be094c06884e50daa4b32068c7310b1a1394a908a0306ba22d47d48a1d185e059406480ed0a96024443283670f56099c068425381a6017c0f7825309ca28cc8138d050d9a032c19d902f010a020c18d929106be3e34357994111d264c2129c4e503222fbc81385c911e6323a0f7d7f700be1394a68928881a716d402f832101a6063c272836703de098a100c18f09ca19020f7c02d0192409a069c32100be07bc10080d30af238341af82532c9a1cb4312977084a737446398cc51a8e4fac6ff40d389c61344272858b01a61894129864081a700143ac865f2c9a034c7d6872f31ca1b9c32282bd12b108060f7805f09c6139419083911d2a06442c582871c1a378c100877b11ba3b646398cff259e37da129c6b11faa17120f7c05f064207bc0c8857909ca094c4f88329078a178469788e910f10f16ca184088653656427742538af24d5c4ba899b1c1507be190858b0d0a017c27184d109ca0ca40f7864109a21394bed825309de101418983e109ea44ca129c253184a0f146ed440998e2484c67e4253a71a1e6c12983c591d2555a131c2a703964e8a129d7f718e235146d780b9028a53447d041ef8b160e440f7899312be344c6d986590ebe321c63a8d01119e391442c884d0fe237e4129865f0e72098a0f7c58b0d0a1a540c197db26ea5fdc0f783e1078a593431241ef8b1610f41c8858d080a257c6898db30cb21d7c5298a4f190e31d468088cf1166216442681ef081226c40e18e96880b00141aa835f132246042f7872e86533a54143820112010c8602f832106523c04a9081911c1a10143378e04880b37746c2840519fd0ca62da8525000a1d6427184d109ca19043ae83291a09149635f84e309a213943628579000a1d641af94d11c425fbc37385250f363ffa362c6bf09ca1b143cdc33b1e6e28ccca698c51a3d1b16272938d29a24a24a9f8ffe8d7f064427282012fb6235435f833b000a4e343ac835f1c424604859870d0e4a1b146ab8de51c52508c66646c58cde1ddc46d88131bba351c6628cff1bfe0ac498146bfafb600149c6875906be5344710918121661c946a38cc531aa37fc106912a86530ca46a54321864216d20fcc1f91b590c86190805f09ca138c002818f0eba470c81386410a4a049c0a6808301950c86190805e89df0d544ca4321864216d20decd4513a634d40de879a8643139446a864d0d8a0c846d98daf0cde28cc4ae971686430e4446a8a29119e213400888c7258628cc19084ef05e21afa190cdd30af20c82519c3551f2a4a22514d55328a20d3c3758c708d8b13943628db31a46080445786f319d11b16272839104021b1446788c7109a4b0c0088a290af233b46e9917d1a5d28a6514834d0ece0c82514cd01312a33c2362ccf32aa508061aa90ac80bf017c596805f040254ac1b0844d96561bac5748ab12fce2b6a185c679075611340a2820d0615017e02f8a2917d91af6c108d8486171b141854177856a113202fc6bd0402017c2da857d31ce0d840c78177178528c600286830eae03143584a2f800a1d5c7f446bd84020d8451486bc93930d3c4e446bd84020d8c35e85b512522df45f586eb09022ed2516c24704862d7a514c20100be16d4c738361031e15f40bb4a1d916a54fc66546bd8d7a0802494c57d17a11af637e836114fe54440c78887125108061008b2d00be080435e89fc942f2cbc59586eb1612017446c878b28a22be24fecb2f13da42a459549ed8cb61964555474d94e64e0458746bdb2b21d2a100c2010e9a017c2da85790d7a27b45f689f7869e2d924f6cbef17da2fac4f0c5e117a11af62da93570af2278435e89f11c121c3c6e88c731b620d0c32e83ef13d927c61a7994b0dd6317c628805d0f1a514235ec6bd1c121c3c6d88dd10cf60fbc639865d25ee27b66c299610486) (q (ReplayFast.packedGroup 6 0x4d1c2a6852500862ca2292c56116562cbca2593470a6a2ca4ac38b248a1b1a14b3544bd8e161c9ca5b441fa17e40840d890aa8827107c2098646875b03b422083ac895315542ac84f489471baca42449f80be16940f785590aaa1aca243c18f232e1026c218d8684c718e4ccb42018b32017a0f7c40907c2017c2cc83a10ade136c10081ef0eb62fbc131848729a25fdc94444878eb6121c5f7420186c253ac3ad820111fa54fc0d1449984220df2204c3e100be16641d0856f09b610240c7875b090f037c1314409831e53ac51c8bef03df52e40f743e180be16942b1855f0d6502ce0598a3882ef36046ec8dcd1bf605dc66043a18ac2017a1c8c75b110e239a194c22d23f50b5632f86a882cb12740b2429d8cb2194c6d4428fad8e0ba2137c7150e1105c60b8874684a7007459541c3a3c230fa02fc57100bd05962be85b482a30d0c638406ba51e341202fc06b00be0264129816502a2166c9d086d70d92129c24e868331ce12b4a5c875706c6511c0e182d72a1e0554014802f00624b0427883a10cbe094432341c395422a6c5468a9315222a3c5458a870e9e16ec33b82470cb20fbc756891282a30594129809900d6017c2cd829d02a2166c1b194b916560a3c55f41518b3652e4391964702a2070c25484a3108e09bc286429d86c652e414e82d5288e0b5c5508a9b15162a7454f8d99150d0b56a5c944314722a8454d8a8b153a2a4c1798a9e853b591ca88944705ae2a8454e8a8d150e199454441c3b1e2070a147cb2716522b6c6cc8b2c84df0f0c292803128fd094e0b2818e840f4dd44e6416586c201aa061c8fd15290266061809900be166c0358363040e12bcc738361094e032c5f6818f288e0592103c59b06c6511ca5c8361031e2fb416b950f040e10948134207b1e20b5ca8781c302a61b2439e41c3aa1e054c0a6852928f90546b31874a8187026402f859b00d60d8ca2380c302a212bcc738361094e032c0e18beb0dd62f445e18bb509022df20e1c18f02cb0a3c16b41518ade166c1b194b931e2511c1b0818f02a21cac9aa939507c64f120a8c15305ae07ba061d52b00d5026602f859b00d6591c24e94b906c60d8404c8dff1c0a38246a38d8517da3314c1093de813301ac02f859b06c2063ca21964709261274a5c820703dd01ae0358b2d00d6017c04c859b092612a42128bed23ba403c0cc85c8813302640a880c300d6017c23a8bed1b6237441f78e090e1e3c043bf80cf32c1026604c8151018601ac02f8475093a12f47048db11c0a37fc32785f931c22294961832882a3064404cc05f00d637745f6859b1a8e05140a8856f013105460a297a9271a1efc7d281a729a24502061c06b1c1902cea4488fc80d7054402f80b3094e12740358191142d01ae0a8805f016612742cd819104a609bc035816501be47748cb950f033628e42f080c282cb094c24e83e101be47748cb8527033628e44f0406b832213dc253849d0d2a16346d78dcf17d619640b28d83068e061430c95ad22ca46348c18245048e070c035836b10da0a748b94165893a373c2538daf07c235140b28cfc84df129c7058db317de1bac32c82d51b0e0d1c3af88c725f609ba16ac49d1ba6129c6d983ef0cb211d41f08d01292e233c4268c870819094e26084a7093a063c16a839129024c8c560415182a2017c12980b285ab0b540c74253894e27f41299663094e1274257859b141e101420484870c5a0b5c81399cb01b9121e5f58bd10e6a2e42204d7a9257d094e253859b04a6063c8778ddb17d635140a2809884a7166c24e84a7141e0b54204833b33e2409cb45835f288e0b5c129440985aa1d641be8991023d0f861aa89f507210b563ac93750dc6273419b86e684a7268c5f541f9a88e0a44474415180be054405941bdab562c9a0b2d4970f1a544a0a8c4ad095e27ea059c56f016605440c884988167017c0a8819104a6059416a81f90b3611d40de8bd117d62e8c5e183e10d8e1bac4678955109a214c44b80b316f90b56129815103220b540fc43c587de2134b1e42d582ca094c02f859b02a206440de8beb1746102405b8486837b63c424f8a392a1e14a416a902682cb017c2cd815103221304129858d02ca07e421e84f7037a5f8c6a2917d19f905960a8843d00be166c0c884c104a616341e2831b098213dc0b246c797d62f0c8618be682cb059424380b7037b06f4691449f943a4ecc47e425382a2017c23a8db31c0e094c0c88e0a84a71bac86194511c02233c25e884d23ae374a0a8c56f093e05441298b19165223dc594961b2a422b2224fc151165d12663e68b2882a31b1c0a8849f17d21d9c1a695211721054602f81511452126424fc5e917d1126602f849f093227ea514c05f0b36081cbd4938d11fa02940c6811d0345081e1038a3882a363c42cd8a291472543c0a8902700525692514ca1d2aa223f250ec10128b5283e6ef8bef1a92051404c97a9271a321c7d246c78d8e017a371c32d06f91b1e2cd8ddf17de35240a29157271a026631686e32d161b1a002c0050131031600280c48517001414544d5800a135234ec0050d39027e002809e93ef00146964331800a0cc2285c0050a1527c600292b68a23001428849d3800a51b24e1c0051f7d26c6002916e933700146c54993800a39824c8c0051d9925fe002914a92eb0014866495d800a) (ReplayFast.packedGroup 6 0x5de910820d194e329437585f90cda4da2068c36104ea35fc987837306c60dac1b7803701a222844dc817728864b4c17988c90a464ecc2aa42f38dc23b5ccbb90773036177c17a83c3229105de1b0803706e60d8c1b5836f05fa034413a930f114205dc4dc8d7f02a615b47e78517085a0bcc10896e32f82119451d811f0f7a617432b85db1f06087c2c789f927dd0bce1798d7e885b4b4c17941779afe15ec2be84f925a60f1c24c8177008610b22aac55525750bce83b820d194e32941798c9c8aab509ca1285df041a494439b8ca689f315ec0f7938d21e62ba224ccd7f194e35dc6b7820d019e4192216d9771dae1cdc95d427586e60d841b1836b06de00dc06894b90d121ca438f949f3046593c0178eb32bf642c2068cbbb17721bac32680d12986229a12bc2370aa9034614a8b770c9a03446bf87290d1252e438f8673127e24ec35086a30c1a182ca4f9823046e593c3f089f3005e2e347598303227a49348db971b02b62f149d640d189f2625a01bc36b06c60d8414a80370d921ca46bf80d1177a2ddc980876d176e2ee4516893681a30d8401b87291afe1cac3c0870d0d920dbc1b5836306e60344155876d189a36546548d790486083433c81450ece1fe4409870919ca170405940d186c200dc3948d7f261e1e041b7836b06c60dcc12b80d1260209d4cf4887d1b1909d67f384991da1034614a8d951952364c06885f9019a09d212bc0370e560d8c4dc8152806f0bf41b5836306c20dcc14a82570cd200dc96b94b91afe10b49808d9519522ef46c98d71019e389a216c361006e52e43c2862b25ae0dcc1b1836b05fa095c33482952cae35fc6548bbd1ae210b4a83403784ae1fa401b487d8bf217cc6c747e98f06543c1b087570712063c3a2c36b06e643cc0628466806f095c1b9836106c60dac17e86692a1e1d14579803708cd1d164dc93b2806f04146c98ca91b2a22844dc8c4d1efe230401b4669a7422324334874531ce017c9c690f315e51d1604f8af28cd34e8434198890bc20e2e04f838884af0bf41b5836306c20dcc12b8d7f29721a241c58d950cd262242f0809f15e119a65dd94b90d121c7c70194b92e2237ac43e8d630906394caf683e3293d0e2e1b9836106c60dac1b782571afe1fa46c28bb529720e2ca21857b0cd257ec43e807109621d1243ed63500ce2ba2334d18130450e2eb8894b90d121c7c45094b90b061d5ca4f98230716115411b964f0fc20794afd89f3265e349c50486690606336467047e986e60d841b1836b04ae35fca5c86890e3e0bf43f48bbd10db063c85847e98d1252e4c4485e10f7f027c574471fa5a611942f5425786d60d8c1b0837304ae32a45bb8ca72602328c2fa986d194a3b5c10892d3288650e464e8043194214e4c2e42578bba4c3c1b5836106e60a5410687bf1b2a2eec9808d8f04ae1c7cc7e87e9189650a467181f323351c7ecf4871e8fd3363cc7e8c4b2852338c0f991230366415a12bc363052a033496980ff04ea510ca1c92d733d2095c4ff47bf8cf208341b7836b06c20dcc3df8bbd26022edcbf0888f0f2228b43b347bf841a1774987836306e6034410892d325ae11948d38f510eff06bc8b8471f841a1c7a17ec36306c20dcc029805100aa1fa417e8d7f1316250406889c48e3f09d48d281b3225d0bf61b7836b06c60dcc3bf82fd0f7e007438f89ea8f7f1fa417e89df1272014402989e70e3e27ac98089db0bea3b5a38fc34512cd0bf63f495e105fa0d141a38abf00aa0144029897701a224ba17ec07300ee1efc17e871f13411efe039807714f21c7e381876d05590bf612382b50e3e083433c87670ff21fdc409888b25b20bf49a587bf12b6255c98097e1129d1efe02a805129aa06d4822477f86d60d8c1b982950f7e0144029877f1ffe24ca3f9d14305ea48523dfc93900a60dcc1b580511ffd1dfe3f4805100a628047ff89508deb4b94a4384f48243048437a439187223614639833d19fd02662ce859901311dbe32d94650fe609823b3d41706f90cbe197873d8e4632aa39ac12702a91c76260870311711b1e224885332911b0e02195108ccb4c0463546538e065c443b68db48c5b017c2d743258566091419246198c061c3c15b898705e1178671e805e8ab31c9c37e84c10c810e262f0852528821784316843d0c321ca42ac87550ae21c14a4887032e220db42db98f113a60e22316c6190bc2592458445e18ab22ca455882530c5a2c641b18abf052e18b402185591646178429c848307fa48ec86f92a08c5b1864a5c857b28860d8c55f855906c22ba45948b09152a2c8c12380cf08fa262230ccb2715b62ac42e48559003a0d8c55f861911822ca230cc2451c060a5c500893706764c045a045e1a8822be22acc559164e1984b2b836b26890fe61fc876c8b930d8457445b5848e1c7410698748ab363f433083612cae0d8c19d8abf15d2094c56d97fb06062b222aac7e113e514a6637804318e9149629285710e061dbca20944b268e1584cc8835b0aaa14a46ad8c511b5236bc43e8ce88a5315342b0857128965104381876f0a4a66441ad93470a5215540c78559244a14d42b0857128965104381876f0a4a66441ad93470aaa063c2ac995f223631c22acd7c5300e47d4aba88f48aab36046d68c6f19f61b0c6f945298086380c6a18d8118de33ec5068df28a4b)))) (q (q (ReplayFast.packedGroup 6 0x234c13a8247104e1fc45b2865b04c207ac17390a0871f2a141a28aa085ab0ad418f93bd11a609d45008c03180a66a45b44275970a2e1ccd48b5884c70ad4a5c92d7274a1b2436c876d05d60e3c501831f277a234c1318a01170a53c45c34263980653c4602402185fa0dcc13a802102cb07740b2402184ea0bf427a836306de00dc02080d102ee0ad41b5837304c6027c1c48a9704ea0d8c1b782fd006e0104068817706e60dac15a84f50936098c04f868f05aa510c1b087570042528482387ee80430dac1b999a72836280c01080c50141098e24d868f25ae098c36488070eda0f266f58bf516ce0e56375870084eb510c0a980d117d2510c021837305fa09d41b1836f006e010406881770d1e0dac1b08bdf17c62fac88285390716496493782f51406095c90d4177a8860ad414a8723003a1bf437a840b008630245b58b83068a2804600870113521bc45fd40d1806e0bf41b7836b06e61dd40688723003a447437e94870dea102c3d680431c0a14a41a2817684a31c0460b40d186e603441b0836b2cae18ac1c540d186c60944a2180d1008200dc14a82b5198a374412394fb07921fda128c0d1006e010415a836304a21a3c1ca8cc51bba3824c6a842d0e4260849a4882510264c0c2178dff07465924ca88dec885f0ad4a7b9303040a37fc39485f0885b01041ca80d1006e0ad442f83c9a5b260849a5439586e60dac12883610d1e0e2e3ab9631018a063c08f838884d31d5cb1880c509b6063c45a838884a30944a75836106e6063c370425185fa0dac1b0837304a2160c02f85b7031e09a42b983892f8a3e3a134c361031e0dcc1b180d1008200dc1b5829530420e2c66282b5048e09a49a5438b8b821b82157c8a1327d09461b9836106c609441b192d306e623f49c682fd05e60d8464c4251a5a61d5c2c68583031e0b5c0aa815329d600bc014808b100e4ad42f38683085e09443734269904e20949a1881329f6372c6ea8cef028a09ba104ce031bd6010c40341dd8ac6157c27a40d1806e03441a298c881a30dac1b1836106e60774a2192d3238241f40d880d083bb0dac1b18373238205dc1089185035e450c07f820901b505de8e097eb230a4e347ff40d1831e4612020c03706de0dac1b1829501a201046488d451872091c37583450cb654dca32876f19a2231c0f592fb05d20abc4414127824e4cda020c0d1006e0bf41b78363008205dc6a18d3d085a1d2a0bbc2ab0552103c6d1817717ae334ca9b8c9280831c8c17e836f00820f2437a8d4280831634068803705fa0dbc1b5836306e6510c96984991a861d2c1c5855b0bce0104082811f03ba0d1461c41dda4d641f492691c1230a11f40b38e3480830dcc1b1836b06de00dc068872328860d8417e84991a861d2c2ad855d0716193496982951efe01044c281dd0e1609a41ca83452162232493c449985560aa485b874a87170d8ca2192d306de1634068803706d60dcc34a874b0ab657442f38ba31ffe394c1a28c3684d33074a9b8c1281a309a417e836b06e60e2c6a3868301a10e2e1b9836b04d212641c58d4684d309a424cc01d1a8d09a61b582692e22351a13ad4430afa09d2134cd3d1a8600dc1b5836306e60a54134861d0c2e186c3258499288613e464b8bab1a66353406794fb0ffa112227cd3011a7d12666a1837306c60dac01b82690c96010c24c930109f2353c6988c95174a34dc96980cf285512666a1837306c60dac01b82690ca230ea134cd43052a09a424c8d4709f3510c02193011a9e2e9469b853923a607141c444999a8612649808d31192a2e9433f80cf08fa40d224ccd43192e2eac6998d4d048e19cca7d93610d4509a66a28d431922180c14a86730d4222a445288810fea2e8c14a8269048e53ec69a94431a5d00de1b080371a310e2e3b686c907164e8213ac04305e503463b698890d92178201bc36f06d60d8c1b0803701a209d424c84f925a6145c2aad11d0791145e5dc8ca518923384c2b8d6c89f3510c1e48d80893300dc00e9978885b155c02143c980861d2a13ac03706de368a0eed4b90d1218120bbc56b0e95034617e803706de1c8c37a403785fa0dac1b1836106e600dc06881771afe09d40ee43c3aa1e42c213ad4b90f7e1ca434194b90e3e13e443641dd86c22eec0bb8d7f006e1d6c1b7836b06c6077412b982283bb2e3450181dc82ef034434180370e9e1d6c1b7836b06c60d841b98757052a1774987817717762ddc49d893f145a2d7c10686790ece196c90a91a724221fe4c308a031392059c182888b07da1c2cbf087fb176e17fc32f976d275a1d744ae8ff082ef0344155803705fa0d8c1b0837304ea639c0bb8c9d028a0f0c05994eb05e50f0e1b18361193a177417e836b06e615f427c8c9b0dc20eacc0d83c9229105de13a85dd261e034434182fd06c60d843ab820d244215f496981771b0509d62ee930f006e0dac1b1836104ea329c6258af1041a0d3c90a427584ea1774987836f06d60d8c1b08373193e083433c91a724220c0c1e182430ece1fe444587fb0e6e486ca759077226208443bf43c39886307c0a285c1226109d6068868305fa0d8c1b083730eae510cb2592d3013e360c55f81778bba4c3c1b78373041a4844a13906920ee0c0c067950f122e336c32f802081a300dc1b18361052a09d49878d7f01a205da179c05f0b61) (q (ReplayFast.packedGroup 6 0xe761c791752f5248e4197923b0596025c92184d724660f54b87913509b6436407490c509ee143c4569234859b0e3c8ba832f2476490426d82cd08fa490a1c7c39d01de03a41c7439da4820cbc91d84db012e404c86c438f871e3f92197c32f012e2a52197d2430a6a06fc165839d1fca43d41e481a7245e0034bc6832e873b490492182cb08fa45d4837819b245e0034cf8923909a6543c89a960f20e2490c04b82cb0b1e0f6c1ce889b09ee16142c18723087a1ce442b83fd23e911f616595690c4e04ac86c81a5245e0034197c6fd065d10de2678640885f13dc70d42db85b61902216c7b70fae3ba2205c15b2b310f267f291af059a43d40d3971f245d0f1e22e8820872b0db491741638596058c91c810b133d058e1b6977d22ea543c86c816f037e0b2c917889f2452058c41987b510820534ab9802f09ee490c2918513246a48ec02783d129c207649c880e501fa0e548b183b32eaa39721cac43d142a490cbb785231fd50b2e92083c9059644d40298535072a017a165d241059648e42cd924285970f1c91d83db081641c416591af012e49042c6805f00ae48d427e960d27f90f1e1e3924088170b2c9208051078e017a1e4d23b078f166492143b9811a087c1e0837f1cf90e562ce92428597490c2ce924082370ff4201880d1fc90376480991081831f5c3db95c2817b416455e4097837e03747a78f61012e583c4b082cc812f49040df80dd1ec20f2406e9135037e3d3c7b0924312c24364a68922f072a102cbdd9239023602941e3804b07723c8c78f92450d6210b49f7879927561e943dd800b05860b2c8f8823d012e57ec0fd40978586235424186970d32030405e809706962374101994126020d84706442d845a089c8f88ebd24190e5606e81bf1ec2102c1ca9229037e03747a78f61081644d492197bb2472046c05283c700a2012c1dc858f2476490426d94d121b2420491789c70f76572c9d591f12d0a3972205c0390793583c7f2439581ba44d492181bf1ec23d3c05283c7077248a4bdd92390236012c71891f127de3af472e411b87b60f3c1ea923b246a48cc08ac4650a1e1b2a06ed243037e037408a950f205e55a4166411581ba06fc08a917528fe53441be41158792046c291923509ee0374a3f83fb072a48ec1e8804f022a07246864115a4760f4408a96fc87f748a411992448237055406ec3c9247606fc01481110236048c8179175036241c41e380dd08ba119491c92350b1e013c1fd966302a6436491d808301b60a3472e971287f748ec1ed811b21b204441fd40dd824645d40d89071037e046c81790d9022200a41e4923b01ba020c08092390b1e0f6c0a983fb89ee5bf21e4c8c924850f1e07280f701ba117491c43b982b6058489a8395aa1e43621c7d60f20e10e2e91c91752f52490218fc8cb0cbe151217ec1132b960b24c8742d5858e08947ad427589b2132c517426fa0ea4954220924e84c723fc8184241988243e2104d8fb0ed907560eb81d5011d07963318685116640620b2c0532161034606885692732129c31c856f086e01d403b807933a10346253856f0ac216da020c6930d1a4cf201bc57b05e500860688041006e0bf41b7836b06c60d841b982950042050ca5c930f02ca09040f2911d273a18acb2b8208848352e414a97c730da082650182d483cb52e414a89b91142054c1e381e508965c44179838b1406010c5008b8283cb22844dc94b90bce0794391801d0dfa1d1c50180430fe61daa0b2c14329720344020803706de0d8c0b2911d273a18aca97829504c60b520b2c165028652e401080d1008200dc17e836b06c60dcc14a82412e2208241794241a9720a544dc88a10bce079400e95110413010c5c18c0116d6090460441e5a97215b4104880717e62dfc5b388c117e105960a194b901a2010401b836b06c60d8414a97c730da0b541c789c9166d050e068803700820ad417e836f06d60dcc3c081650dea61b40a1857b013e2a145508395153d050e0a1816505fa00842c182a906de0dac1b981dd00be134450385b682870dac0b2986d0f020bf41b786f50f0600840688041006e0d8c1b08373052a280c0a182d5052a1bd413787573046593c0f280330056191c2c181dd14aa0fea137d86d140615ec03382d507722a2454c8a85141a2a7a0a1c36102ca03441b5986d0f020bf41b786f500420d8c32481430af6019c8504143806e034402082b506c60d84501831f104a204c3c0878306de0dac1b9875704ea050ca87938d0e8a2a241378a9e84eb0a54501865f081628041e48275261a593cbb880330781102e5c28b5916e628345c043c98d4e0ad4501831f104e4d0c14a8247140209d4102930d04e2528433f941b12522f4a13ad82304ea0e2e15a875317c2300c5b48b930e420c0c3779637067a44dc7939249104a13fc4584275b0460a5427483e513fe280c500986f180509a683482f52065098e1308bec82cb034401b8041056a0d8c5f4816517da098462b831e84c30d1c1a28a8482ef15dc952416586e60d841b58783071500861b18021137200841b1836f05fa00dc02080d102ee510c1b5836106e6059413084d130da280c14a826328360b54a5c8455293d098e15a83c884c30dcc17e816500420d8c1b78037008203440bb868f06d60d8414a817904c6027c134838f052a2a8415a831f277a) (ReplayFast.packedGroup 6 0x1ee29585150982550ca4e4071845e08cc3504009801215d4198801d00e20e2403b858716562ca459782f111ba225c57c96390bf25504593407180f601c400e82d51bdd01ee038801d001a01ec004857505aa07140a181c30812361c17b8cb118b90bde1608c74838719bcca0958111b2120c96c81c325d2356a0a1c071003a0cc416a831a80e30074033800d00f60cc4004857505aa1cac2bf871d02860d8c06482b90f0661440e2835900e236740c2800122ce4614a708343042a17b48cc82f718f90d66004801d066215d42bf84b1001a0e2a03dc01d066200242ba82d5152a00341ac857f096201ec1c5d18b24d6400c0cd957523a10d6600e877d17dd0cc633080d70e060fe217ec70330cd002638198672c620bf416a87030012536400e800d2a1e01dc551836d1f3e669a004d63105fa0b542a88009001a380c4a98b511f762ada197c0fd121d0bf6b1887030e565104a4882fd0aa200341c442fda9b2543c17e42d586c20cbc15b82d50aea161c00e8a3d01b25134033954100ee18dcca08b4d11ba225cb1c8b0115aa2b1c4b28afc865f1c0c1ab955e85ab1c0c16a83572f050b561ac87030eaa1b641ab94ab0a3e0b54a87851105fb130480042d58e061dcc33083590b0e1304492938700ce14d406c835f2a82282c03b8abf11ba225c16a8adf159e3bbc70142d5969a202cb1c8aaa83ff270ccfe4077803a0e2459d81ff003a510457d8ab30cba0e2459d8deb06ae28f49808add166a2cc403b861915950b361988958843b45040d791be83571d54330879a82c70b5ca87841e824f45948c181a5034e42ac7d9950f024d0326064811b30a20d8444d818f06b663f4a2081bf27225384bd18371148a22f4389865318ee06ac6c440c982360d840c7835b023e61441b0889b031e0d6cc7e8be3288237acb0780c92f8a601c1b1802b00520df4a3f8cbb2302608c38986f92d5a2992093d60f05ad046e1b08067031e3262063c1270a3253aa05ac551008501e62ac858480ef0074bec8dea80af05bc02ad50f029a0aec17540278d9244b200ace3b0265000e495800320f20da40019079002a41547c3907d034e0dbc000825b11e10056001837120f1000e01380032046014c819807900aa09a4772815d20d208946dc4003816a01e402a805304d241a4112903302ba015c842807300460164063807707fa058c3e4883d0296000c00a87970726046c84190552ebe3caa0b1c02700aa014c1349069044a40cc0ae96fe816b009c02a805304d241a4112903300ae421402c8f87007201dcc9988fb016a259a03bc3cd07a2420c26f9088804f009c03b82c3043a0b0c0b1407980ea009403c82c32d1e01e4161802700ee0b2410ec1fb20c501e6029903300ae421484884fd211213dc02a906900ea01e416682d5103a0874398856d0b32423216ac057210a421c1e7805500a609a44719033212213f48449069044a057402c83af275641542d089d708fe122c24289cf13c62e9c4e542cd80aa014c8198057210a424427e908909ee41a403a859f33e61cc410e88190f6e406c81182cb89b642320b1c075004a5a420a3c3db02d61e5a095d5bb0d0a26d208dc175020607642b7908c812f0b8cb424049ac1e047a000c097235e058c89a82cb000201247b183712452490c07e804b1e4a4e441b6890f33fe583c1e3922f21b248ec7f29119058e00ec75b92448093490c9208097235e058c89a811b21b20564bed82cb29c2063c02492350256042cbd49a072f7662947f2923b20e248a427780e707a20bf40fd91f08257025c8d7818f247204ac1af96788257012491a83cf012e46bc0b19135023643640ac97db059653840c7804b1e4a11a41b8836d2eba315419a922909de48bc2ac8215148e0b54906411b809248d404b91af02c644d4583896109ca136c91c92332476285408d8e408093490404b91af02c644d4165975d29a23154a7097db09ee143c290851b245e0dc491d80dd245208540af90d9241a397416382f51b723b92000c097235e0e5492182cb012e46bc0a390d921aa3f9419d80492482243c07e8175287e06848ba84e709a604ac91d923907b641c407294e102c644d40af804b031e5f941af89210f02227c10a85872452483472e843d05ea0002024c2cb012e46bc0a390d921aa3f9448780fd20e2024c095923b02ea50fc91c83db0072058c89a815f152e438402482cd05c60fea166c097235e0b2c0ba94e10c29051e04b91af059604ac91d8163226a0b3491781471fca06a454b832f058e0dc4914432f825e2a2458690ad0a722a7a0a3c2cd245e00ec04b91af05965384095923b02c644d402581030e22583c91482c7028e0bd49068ac3042a49143a5835f06c63adc5518469033e0e2a0a3c113028e2d843e142cd812e0db48d7412b812e46bc165817d248207640818fe509b6436409581a9072904ae04b91af06da025c8d78163226a05f416593911d1607640818fe501fa41c4a1f9239025648a491790e1058e271c50f8f4b241a174c54e412b812e0dc48d741298e66342204bc38f22ea0cbc91d812b065e48ec92084db21b204a47f280ef059a025c060c0c11dd104ae89a970f248504a6b07924120e20e3c8ba832f247606fc79297a92472490cab4812b02520f241be847d073a1cfc3a0864088fb0b2c21e979d14290f261c794d122e9))) (q (ReplayFast.packedGroup 6 0x442068595319658e474986a28393248c49383ef0ce211142248ae30c9e1c6c9c583f90792237446f80eb07a2225c3c796390fce16520e3c923124e1cc41f786710c9e0b5419896390d462afc1188ae30e364e2c1e488dd2b020f7c42981c9038e1114aaa83a32b5638bc5a441778aee13b20a1c1432a56017423d83fd0d2a12c40bb414396562c2423d814307de19c432794f1119e214c44b84450d3e0e8c2fc949f164d050e596805d8712007459581432e222c241f7847b00ba34ec299405d88f62c243ad807700ba2c243ad80773052229496183bc80bb0fbc338864f1686244448a870f00ba396c52888dd07f214f429f80f5109a214c44b8011088a58e43c3860d2925050e381847b07fa1a540a184b10712161c953453391ba0ef602e8b2e828711ec0a1876900061a541fe92a71e5a5adc02f41438676007458483ef0ce211ec1c4835706b65244299814315522b141de8aec82870fbc338864f0aba19c4b17861f2352050a2aec753157a2b445a182450b721e748e4453395e22ae467e8b410ea60914ad388272c6d13aea4e933d0a59125e72a8abe88f711ec584407780ee2ce2007c0c508b630aa005c04b04560b24690800b0f521eec0078e6a89233e9c7c381b31f890e4e58c8b2b0dd61d8446392fb07262b74a7f8ab28727231c97d853906c62afcc748aa70cb60084358847507250ef6377860303e636da1a9d38b15b10bc63a484830c9e19bc43988a50b221654351869f07be05a407a82312aa90b569c788a4847316a402f41ff8c063c520e0c4c5057e1902038d279220206a480740458382007406c99910cde07fc1b08585289a01141ab94ab063a1d6c208855d0eee237446d88df1db2225c440878f05aa08e43768603291e1cecb2c85cd24ee39a434f803f00e2260c162835301f225c4417814685ab37ac5f58b2b31b636ba147c35f249507fe022801d01b2104427b944d06ae52ac51e9991038219bc0ff8deb0eee237446f884d112e1e3c16a828f1bd658e46958dc111ae0d7c65a428f9bd6181c5fc8691136e17ec2f984910b2a164453a828e85ab1044337877711be1e3c46e889714c6299c5fe8dbb31c6120cb1c8c8b046216542fd828f838e0724aaa41ff803a0364cc881c10cde0114208944d06ae52ac0ff877711ba225c11ccda91bce37c42fc963883ff07041af82f101b10706022801d01b228f47018dfb1a8607042fa88d72acd070651e944d1be501161ab8703008a08e40e08237051d0706a26804504721d5438184c10e5a190415f844706ae52ac51e999106c20b541de84eb1d7607040ff83bf0b0d0ef639686250b9614bc4dc814c85ab1d54381804509821cb432082bd04720d5c2a7855305460854147d8f92a0508e63aa8703008a13043968641057e0af42238357289a664400e96570c5608e41be835f066a533ca7093910bd6550416a8215077a14ca11cc72d098233d4a3995030bd608e41de8c2d0b7901161ab944d295628f4cc880d906c25f9424b82b706be3e540228585051e174c17187ff0b31174e174837d29c207f2147c2b706de0a3a24bc35f092d172e31294ae892f0d5ca55944d2fca6644b2b862b0c66174cbfb83610c6228f400e85e10b961b5c2c284970bce41acaf58f9b31e5179ea558aff10f601dc85288068bc351341ab97e53322595c31586330ba60074c8893750fda53849c885bd042a1b5c2f645d386ae52accc8801d08fa0d7c19c86d9057e17ac31285cb0fda5a0c43d45cba30217b2022c2b706ae0bacc5480448b3300746388c6b05e231ba1ffc53918c90bc617888dd1db21c3c1ab85b90c96588cb1785cb332252ac7cb848307fe32ec9658c68896f11e445b84b70b2100260c780088afb2374178456b8322160a2b4cb8d016e2e2a0cfc19f237d158e339886a8abb193c3258da88ab707bc2db455789ea1ac42db82ab05520e5213bc34324f509c644693430d0a1c5c33a8243041a20fc13b82710746033414a863c8a8b0d84597453187122cba294c6ef0e1e6272274c63b0c66040436244078ac21c944b184e93259070e1fe8483080e15dcc9140038006070a0eec00303b90806001820085e7000c17941d5800607520d5c0030355147e001862c8133000c04c4037800600da24fc003093d0f8600183e0880b000c20244a9800612a20f7c00303dd017e001805e8743000c1d0418b8006062a28bc003216d0cce00183328a2b000c99844a580061292288c003122d13fe001853089f3000c62944f5800615a2274c00312d9134600189b28933000cbab448580061aca207c003081d11fe0018a0688fb000c4fa42a380060a8a234c00313dd0e56001856a859f000c27a4165800627a201ac0030069023e001808e80eb000c42340738006139409e8d6680d7453c890858f2299014e2c3852a80a301ac7cc40258ce20b3a001c94d20b6000a011c0090b09000e03a8073000607640b24003872a000c2ce802500460144029818d1279000e0118025031a000a20fc5a10b4e4ad21fdc6830c8d0fe63378bd487934bd43bb414b84da0002009c7c10fca004c0a5439da4ae1104928400380a2014c0019157036a465a1cad05b02cb01440b241e983d228e21c9d43b0ec50e3e8da913b035e45e21acc34727725892198c67b019e1b1a17bcc1d068a33520e1c59d0401050e41388dd0c45) (q (ReplayFast.packedGroup 6 0x3fd2113d7a924e903761f58eb5096214247fa843d05a903060888fff2f7649e203ec01f01ba01f411380c124f1089e1f5801d2bb10376d02805081835eec0889143003e43a4089815923823ffc1de808480fb49e4bdd8111340e47047ff807d24e9025e0889143003e03048744085885a04ca03ec01f21d25ea42bb8ff507fa123c7ef401f803e01f4935810b01ba49d203ec07d012e461411380e5003e042400080fd20fa040c7fa8039234649bc1ed8301087a021c2209267078200cc0889143036a021418f8f892c7e099c10a9214863f007c11381031fea01f404b918501ca042400080fd20fa00e48d1926f07b60c0421e844124ce1b2c9318403010e0f041bf87af10720202180c11122865c543d784452a3508b6194927a844f49d400f80dd909249e204bd275003e01f4bae927880fb007c04b91a300fa6444385949d1506007c0ba807d012e468cc88870b293a06f4bba84c103b203f493c818f01ba0d8402285210b0e15dc48d9818837b16a4a1f407da4f2007c1139185037a499c93a85210a3604448a18119012e498c8d1926f07ae13dc00f81751e861a74116870b132601f435f91fb0f8e0b6492695cb01ca243a0ded185012e498c1c08111228604648d1926f07ae057c27b822d00fa06f43e187cb106e21bc1cb85470bea49ea116c01f0222450c0da890f01fa41f2113c59d24e9007e00f91a324dd007e00f9263012f139493a401fa38249e41de801f063e493493d822d044e47ec04b9214803f14d400f842724f20f140889143007e0c045f192672ec23ffa00fd1c11fea49d426d84e524de498c1eb8449230a10bc000801f088b08c493d401f8222007c8a1442f885e49d426d8445283649bc272926307ae47047fa80ef084e49e4088914302b6012c086847b09fa499c22a83e307821454259927b06fe49341fe82331cf911ee2178449023e2c62217cff5089246148e08111228606bc08f80ef02b610ba224d27509b61114a0d84e524c649bc7fa842724f204444b0907d1ffe11242c1847b15291126088914308aa5ddc224447ba382044493c927509b6139493784e71fea03bc01c84272286012c7a1847b24ce1afc6ae924d223a019c1618eb724f511ee937811100de450a224c43d08aa5ce47329266888b109c0888445084e047c591444592c23ffc5f14427a4f2080493a427d81ee09f4935435381de0d4c7fa44178bbe485213ec0ef01d209f47fa907d092654fa13ecf4301ea03bc074922f1fea41f4a9f94c5082e109c13e4111822249e21d8d10723090bc6cf891068443169c93a411191920ec408882211fea03c41b9922e822304447fa82218762111493a411188f64934937816b092e11248c283b102de12dc933852304425dbcb458031022243a4adb926b042e100c93182f106625b9225bc47b249a49bc0b583d10072013c25b93ab0f76125c8c295b92a1e43a225bc47b0661125ebbe83b088f70dc41d844498762543c874918524a6441c222c10313390ec62229663076211149c691c108921634464941b24ea3d0c8c281b120fa050c1be43b187622a52224c8c907621032222d1c1077a13dc289852324ce543c222926f07a2013c8e08169249a43a401d926f24f661bc1199554888b144c1d891c1088a506ca409185152a06c4a3f907d00525d6a222c3b10a26103693a805f16450f16a0d99f124e90ef607b80ef01d249ac7fa969f20f90ec6a878d05224e4a221d5c7310586019a110c3db044256dc935406f82be13f4931927b07a600e402583ab245e0f143c38541106a20c442083b10f6617742ef8601087a48541de806e878b012c93d926309fa057c1d5922f0a6a0f4c01c83c5108221942a3986f0c121e24077837b23810f161d5922f07a600e41d887b30bba177c2fa85f7087a4854aaa83bdadde039c83e43ab87a600e407882310f2a1e24aaa883710821e1c2fa83b086a703dc074927524d65b5483e4331a49a0c7e119927a85e3013c02c96f124cd0b56b9c907c84430f441eb9267070e498a10bcf552b710726188984d05d1071e28c86d483871cac9ca412b88420f9c083812b063e56ea0ded7072be613f41d841778fb613ea0a1c99b0d365f0422e842310b902be1fa80ae80cb1c9c26089250e72149a02ec7251f99004602e8011165a1f140324077844235aa032c143165d00460a18b2f0022548c584801108f63a0439281bd163100460a18b0907de19c423d8077002214d42a8806502ee2c6c54b94332b560cc446e8b33042e2afa0bbc3c90d6a52a2032c74f07de19c43278b3b164212dc0e194a90b222d2c1d186b710ee1c94a57889d10a6225c24b401180ee050c02e8b0908f600440e183a300ca2c84393852d2a2e193c1fe8ad10a4e586c0bb83c5119d070e1f786710c9e1114428884f10961e2c452840d0ec61a8c12d8abc80cb0eac5a587250ee1004603b8b0907de19c423d81c3286656ac46e8853088a0e8c0088a9716660cc439294af157d0046327871907f250cc46e88970a9608c41f7867110a611240758445074a013c426806511b21e2c1e48e85002214ec2eb41c380ee070c482890316360d4c96182f0838701dc37e84c1161201741f7864f121a242459181c305e2213496188cf131901de02e8143161211ec5ab80771246249c1f786710c9e071c0e4885110a6213c4258877114a) (ReplayFast.packedGroup 6 0x42d46d3401581fa0dc4125836d0d9e543c00a890f0102007c046857908ca01ba046c0fd04960db400f950f002a0dc4367890f0b5a1164295806f80de13f400f874b1f5e1cdc6ed4085b1be3602040c0fd02ea0db448785ab0b4201f4a87801506e63b1485a900b1a8501f607e8175121e0a34ab880db005600a40a0807d0db20adca1c836680fb0db4cc2406fa4ca06847fe405b9c92068479e4041b17a311200fd005034249b200acfa3034244fa007c015001e0d4c8e0400f802a3d0c00f907d01da039c075926b1fea48bc93c85a324ea0314352800e803f583c00a8ff501e649ac7a1927908ba168c9c88820802b01f402d92790b1a04448a1801f21d2044c0ac8041026604d416180670e96016c03e801506e2506a020c07d24de04448a1801524d60f6c00f90e902b200ec02587bb27560cc408891430096007c874803b02b201f4937801524d60f6c3dd93ab00b6506c1bd84450001005693c80410222450c00f90e90226056400a91c11ffe0144042401580b61634040801524ce0f8c03e926f0222450c00f90e902b2012c08584b307fa01bc27b85370d960f04931837f077202fc73e406f80b61634085807d24de04448a1801f21d2044c0ac804b0182025cc528330802b0204020805b0b1a01f493781112286007c874811302b2012c1e884fd24f2025c046810b00de498c00a80dd07fa11c40f188370586219c03387310a8d037608593910965005603e926f0222450c27e83d1003e43a4089815927f20054304927a811b007c874811122863ffc0288e8281030104088807d24de450c040926709fa10f483e801f21d202344568fff021649e402d858d02260564025809700de498c3d9884310821edc4328133026a0eac2a34097807655543988148811b01f493783d124ce020622a92788083010493c406f87ce0372020c05b0b1a01f49378f4300820f2c1ed83c724d5010602d807d0082499c037926b2836020462a9678810303f403e926f0222450c27e801f21d2056401d804b230a040421e960f1fea0454046808124f6036c01580970f12210410a84170765025e04b8330822b007c874811122860374089815900960674b724101810255c206ec21f017f0cc40bd808e8103099c0889143003e43a40ac803b009649ec1078283245d01be03e926f0222450c2c68f4308ba56bc1e38ff507ce01ba020c05b00fa007c8748111228602fc04080412382506cbdd9185035e3a0a020c05b017e11942c68f4301fa5d844df98712df63fd4ab89185014e01041f183c6808304448a1801f21d2044c0ac804b1e8649ac93a80dd0082191c21486250ba208b4b7240dd8222450c00f90e902b2498c2018216810302fc232858d00fa49bc0889143003e43a4089815909ee5bc493181330f761e9c41d808124d6506cbb098711fea0244ba1408182020f8cbb184b306fe0ff404040bf80fa0454113941a80b701f4937801f0222450c05f805b24f213f493380dd05aa089e00f90e92ec226fc1d84115af76089a06ec0bf00b613dc088927901ba41f48a1801f045206d48c2975d022908a600f80bf24f203745f18221800608069298115aeea387a06ec01f02223ffc7cc820117c5016e05f807d24de04448a1801f21d2044c060805b27fa03741b88ffe81bb007c178960f24f203f470f859d3149016e060807d24de04448a1801f21d2056401d804b0662016a060c07d24de0f7c93d40bfa4ea02fc5418b22817f01f4206409784620dec917407d8222450c00f90e9022601f42c68097238209f405f96f300fa025c00f8f99000649e205fc07d012e470413e858d0222450c00f90e902b200ec0258fff035e0bc48c28211000202fc9f78097238204448a181af230a030493592791ffe0f3c1ea9267022a498a05fc2230452485475e91fa812f088403ed27900fa49ac0889143003e43a408981590076012c180831f012e05f4b3c9a0120fa03b493a9703031e5f6ca708109008a00042bb84d707fa498c1ea8215242a088c14d879502922744bbf8398812f0c7c180807d24d604448a1801f21d2044c0ac803b2382025c7ff97ad28de0bc400084650266499c3dd83af044608a48cf409780fa49ac18f801f012e02fc7cc960f20fa03740c782750b09025e03e926b238203dc04b431f80fa49ac0889143003e43a48c2831f238203dc748431fa30a0c0403e926b003e43a40be831f152a6804883431f8222450c00f90e90226056402581b520fa5b8cab8837306e23fd48838465000249340799267045e670a180c11122860c040be831f18aa46140da8328863f0c7c54a4329b2fa41f218fc301003e43a418f918524a6441c0818542863f0c040be807d24d6076407e831f01ba41f2180c07d24d604448a1801f21d2470407b8e91230a0c0483e8fff01ba0c7e0c783650b090c060889143003e43a48e080f704ce044c0ac804b05e204cc3dd87b7100a1f5c0e98283051a000490a822329da122414f42f1803e0b56b0780be829300ecb7293ab00ce1eecbac40dd8222450c00f90e90226056427b850f0292499c3e383cf075901f603e9a05238101f603e918524ea67c47fa82270222450c00f90e9022605640d78133091a1ed41fe87ab22fe0372113d185003e43a4178925280fb681403e84f70222450c00f90e90226056406081490f821f548e08227335a))))) (q (q (q (ReplayFast.packedGroup 6 0x44417b880706e6044417b819333e2403c8cb819923b9064e4f280a706e6136c02f8be309b604741b9811105ee201c35386a500be0dac18f86e703261054bf28207035615da18fc33704f9029e1b9811105ee0a9c15580a72a1e02ca053c0a705fb0dccbd7836b2511067e33197db13ca047427295b302ca1b9c21a40a786e6044417b80a705ae543c1b9836b1a09065e0938163032e067a053c2fd054e0aacb7180db25a600ac01480a70356028423342fd86e6077402f42f78006027a0c9c80703261b9a178d4f906a10b564ca8259858e2b22101c36d24a507fe276825929c24e4410184991c3e0d540ff425989da08e62d092b4840713b411c829d05aa05f41b9800129c24e44a1f87ed093213cc2198d9f1c3e1c1c1bb820324ba43f412c900c85ab24942b0836122a908e627687030a4a13cc00e87ec83ff063c1254191862e06420f5c32d2161064618c847f0aad052602f85b680ef136c806406583de16ca031c063165a019429840638292018c11c8abe80c72ac403b8b2900c62cac0328b2f03220a5c12186eb0ede07fc0f5423980ca2cbc1b280630899052603b8b2900c62cac3758065165e2ac43398149157d06461a285c882930d9418f8ada80cb01dc5948ab100c62caca208b2d0dd619bc38786510eee52c446e89ad05ed018e03b8b2915620a840328b2f00c6513c0a48adb16524e2c59740658dfa01dc594872305a9018e584867128822cb40c88b23080e15845938adb10562ba40328b1900c617cc17b40658dfa1c9c03284ea8323510459686fd0ca2513c59298ef03222c9c1a2834b0e4a2ba456486ff04725dfa0c8c01d165a1bc433894b10e362b6a0a4cb251562007459686f10cde237446c878b25be2394564833b13060d146b58a110be64cb48e78b2680ef0a8403b981d03222cbc0a48b2b0c5e07920c8c30100ed052603b849505420fc49cb8b2512f20e8c0a483bf164e4e049b99964829301dc286877505421614bfc4077854201dc17e8b2c80ef2ac432d8b0905e22cbc33d807715920d2c96f88c7258650cc58c81912e2e2caa03bc2f11612198c1508077165605240688315268a447459383a7163216049cd407796120bc4597867b156201dc32d87510cc60a841918b1928665c5c46e833b068a2ba43ac835f2fca2afc56d998513822c9c340944f164a656c1f685ef0c8e1b2c21c4323965e0c8c574882b15b50c8e1af8447157e2b6c59388d70bea0bda178cab107122cb40238322854315d41508b2d165e2ac4178832396561bac56d8361063f5f9c574430180424062178c2a1165e1c8c37e804716520b5605a874285432b6c38d82d505422ba4178877711b21e2ca6082f7a89e2c92178c7590cde19f433a867b16522afc5938b090cc664120f5c1eb25c22c9216ac57516590a862ba8b2d15b609d41a28ab084eb0ad438d86c084cb15342d8404186e61ac2018c3fd0e0a01040df8265008206fc13a88c4804f1c0c382875513a600c41f3802684eb0a84b184265afee413c84e41418a4a16da058c24504ea1e4c1324041828202c405c9193008a0102058d1d90e0a64440a080b1031e0d5c70f42a186ae063a0a0c3fd15ce4762018c705028200c42628a6a853b0d7406040e181c21a143624251862a044412889d906f909461338355008e0d9a03ec11106aa06da023c0472bc20d8400e807d1b0a103c17f831514be35f466e89a5188901f61b08111003a01f419d81b7072101f600e807d04a20c046ee425180fa0a842078363053a0c0469a8dd719720ad437898b880fb0b5403e8251056a1aec1b182a105aa0bc432c875f118e324497d832315b5094616a82a10e46103c1b1807d053a0bdc65e86f104a10bde12388833162209437886e91a7d01f61b1801d198a351c0a2801d048e16d403e8205280237fa178cd23195a051412385b500fa39446d542d585420d842078363003a0b545d18bb5056a0bc45e68b7905ee2f1a180c723274215fc2bd856a85ef1bc4c5b42f1803a2fb41b1840f06c20b545d18bb5056a0bc43788be485e31964c58824716f90b561b08111003a0cec0db8a0285430444719429b822628620cec6d110e904461b782a9055606743a54101820204420a1c59b028500262bd80088523257c6cb428da3e63cba107c4ab041d078e19581e281030204577427d93ca256213ac33d064909a626789f08473133c4e1422d800615da114c64309d107063ac81c0844f06bc20542178b4a08e2107c1032229078e19b83328397059c15041c384d241e20cec5650ace023a0a4c2ab05520dbc0ce814922a906761ca874a82930dbc15582a90a2e1d2a09ac6630861045609a875b022a0d2c1a08c32826b30ec68e833d19a904ce5d58b9d068a2d7208ac2f7199d04465698ae3068a2a9a080c101068e6552080cc33069e3472079cb1d232d039ea5e89b0818b1b446a840c18722003a05fcbeb030a360a054ce171aca674a04bc51d16dd02366358343069e3642040c081068e0d0c642408198920d3c6c9407d8e424f4a037c57b0385016e1ad904e805b1af45f64015ac1e464c00a88c4803f117c47484e908a50056125837106da1b3c00a807d01fa05d41b6805b06e6243c1b8957130e20d8c148802d005202a40a0870b003e1684037401f803e01be80481a124e1007e00f85a30b164474a4e81cb1f5e) (ReplayFast.packedGroup 6 0xc42b883fd01b2071c0cc8483255228dccf8818f287e055a0e3c363297204f4c7e8209067607220ccc11b033206120c5c13d0c0617d40e38dfa8013046c0c280310ae201f406c813d003a019c006800931fa03240c583631982305c30182768317195409e81990c06062a0cccc6f12e62fa20c5c4830ce610041ff886a82370614018857100fa195406c813d003a0d8c6bd8c9f0236019c00498fd1ae6360429c86030906158a08dc18500fa036462280b906c6327c01885711af60ff409e94b91afe17d410697e11112212c43f93af30f235a466e868f06b632dc81e8fd880fb036408d838906b61994c28807d1af9046e1c4818b030a036400e811b033234640eacba3058230e20ccc18b003a019c1b194b902360664980833b030a036409e81c91afe327c622820d0bb2071c6c041c9839225cc5c88b7d1dce2f9a0e4cc2718da3b9c60b41998316007408d818501b235f45f2897318d5062e0c283890ae200c20c2c0d9030a062ca2083891ab607240ea8da906760074a25806729720d8c6918dab03325fec65641d5a60233ac19f800e83930d6cc2896350cca357c03e8388830b03640c28d871ab604f400e96350712072403394b9289235fa0e4d635039204f42b9833b06c6327c6c08cdd12de31120c2c18b288207241c4818506b6003c1a18c50830b33a41c4813d030a28346284185986a350c5cf817f830a05fa0e4c389038f029c3bc419f81b2121a0c5d4411b6505fe15991c9048a0cf4c43413da88200745958045003a04f40bf8067059905fe00e813b02a305446c1413d803a6644cc985710a4a512c67e8253006204f40c780bf1ac636ec40481f3025e45ac7f984c2827b00740188c5882770d6c0074139a3ba55d4807401195f20044594412ba03e36ba061c2a10aed01fe8fb92030e6e482203ec343001d01ee29c992a80a7001c02986b080a3201c028405380f604fc1b7807b2a1e0adc17480a705560d7cb3780070e16014c19c94890302052403e82a100fa08b4061407db34e2c8a03dc2b706de0baa029c18b03c1014647e8be28037069c8ee40078e161db41b0805100f6001c24a801a800f0d7ca23805106c201dc2e082b7000e0ce40298373335d014e00791dd232e066c061400780f601441b0870b0eda0adc03e80070626129400d400780f601441b080770e161db400389950c4e67ec8aa86e3033e014a03ed4e1039101ee028836100ee17041af80070b1a127425684a7080a0bcc10b944706e607544c79575043e43bc8a9923d20124aac959815f00fe00e48e3407783ee1612029c2f3271101461b0800700ee0adc19c8053095e1284255966f00a24ecc2c3857700f5014e02882b700ee0ce49d9800700a60c440e48995160e50fc0de849d00f5014e02882b700ee0ce49d9800708fe023c1f1849b00a501de02882b70e160934cd78077031607f436d405180a209241148007066e0c4c277816d02ea0df409d8e5680a30adc19c8759062613bc0ba86e30dce0c4c27781390159006e2bb9154800f0adc00392e707d60adc00382eb02fe0bbc11e808f0216006c23f870b0eb215b435681c700a2030a003c3eb056e1c2c3ac8179025601f426d823f011e11fc085810733ea137c09e86ad038e142cb39824f06720d7c65b900924e247540d38006849f1914127824d09fd08fe15b9615039104ae03b84d080fb585403e4077847e26ba024c049216100fe03b812b007600fc01c8f9d21da295cadd8e66825701dc01d803f00723e748768e8f02561ac203bc039007600fc7ce90ed300e10ac87e403f807201dc01f8ff70552137c3a5831e80ef0c941548077007a00fc16e91fd300e10ac90242dd8e160414bd782e505ba52f4c03800f0672511462342a9807a00fc15482e323fa0b8c19142a985524c8c293837117c6583c85842a9807a00e47e982e3007e3fdc2728b2306e24c8c462407780720ca4170817500ee50fc15442e1865200e417085271f4e2f8c2488fc5035e3edc3718a1a86530b84192cbe32c1e4354293862721610b8601e803f05c247f4191c4e524090b861708039007e3fdc03b83232a2e5474515968b1f5a0b4a191c03900ee0c7e3d88dea85c30b9486a837c859f543c84e42cd831e02fc8cb42a98e961ec43588cd71c0509f620e80c4840f0d7c10a41aba2a2487417a925a800f487491e900924e21e84111908b12fa001a0cccce91a460c0c6d74007a2a2402494591d52546056c003419389c210da0c0c179055213441558a13030206642e2919d004216220c0c4db02f20dcc15484d10b6612a41558a130b8a00842c540a786d6029a09ac75707f5029e09d80a705520dcc1708179059e13441f48639030204d4c03418182760dcc05382e102f20b3c088855f013e49c48ea81a7201104ee05382a902220dcc0c9809f0b6e1a9c25397c50d4a11fc0c0813b0272081c15483730222064c04f80a70b6e11fc35384a72f8a1a940c0813b02720d5413e88c483030dcc1708c7f06ea27940c08123015a0b3209dc2a906e604440c9809f014e16dc23f86a5094e5f14353813b0356081e7c789e50cd506ae15483730222064c04f80a70b6e11fc09d93470d4a129cbe286a706ba1d6433588c483274ad4053c193014e0dcc08882f7034506662a9854f059d064e1b9811105ee5ebc06f80a7814e0dcc26d805f17c6)) (q (ReplayFast.packedGroup 6 0x1b64973890f02ea4e44085848483132ba41228019030e071c57291bd056a32020c3d8cf04060c2c3c69464830b00645748fb1165d01d627b8ae9063e13d408881770e4a12b4257807506fa0cec0c28251157e46f43a688d925b21e2c0c382092f9a080a0c3c8e51a7e53fc635417782221ac20a7c49d1231052e14b8c3880332b6c5748363157e006410c864d09ee052c1888b2a82972ba410c86eb2fce2ac200cc21900320d8c55f4019829e2b6c54a802106562ba40a58189030e24244868b2b0dd60b8400c94ff156100660a28721056a1d4c4128829102612fc3e994f705f2082c1368307003205dc0dd414b952a091c19387d1104a204c0a594f6829f2a54574858d09ee053c0c78b2906560e4c19883010182093c95a892d08ca1fb48a3433186760d042e08ac8849f030449e414f829e2ba42c684f716220cac1c98345049d053e54a80cf087a163413384f7031e160c848814f2ae228e2188c6c306210cae391831e865363a49de88d311c223949c28b432c66554c5824325838e082453782028647011c0e382030e362ba455f825115920b043f54321897a002218fce9b00110c4e1288311aa6e2b22185c7190ef50bbe6358e8500890bb60a299c527690b961a3800e804f089401342e38e16031a170c02100010afebff985882b7056cab8805e84d31b9415f83f3006901be6ec8cc11b9a0c2c6fd403780de00da11cc32d00a64c9a0eec0232569075e128994e816b02d4a88417f893a1ac40ee85b6821308e404381750212075c2b6410989b608e4081810b09be10cc270810905c209a46cf8f6f12ea23cc00789d1155630fc1a3817e85c3158426d872322a906d68cb9157036a424216ec25b012a200a11cc543047267fa0f8d273213901b603682c7061e14f40f840979392025a14ed6710181087610e91828013002414e40d38012034a16dc00933a902a600480a882030024080411580120452099c00902650236004808c812f002404b42cd8012385a04cc00901310b0600483908567002420d429180120a42154c009175d028600480a0854300244af427780122f2a13ac00918490206004808084e7002474e4253801230a2116c0090459093e00489dc849b00249fb42498012248a11fc009191908f60048baa845300245a942238012303210fc0091bd908660048b2c8413002455d420380122b8a0fcc009169107de0048b1483e7002458141e180122d3a0eac009124d07260048d84838f00245ab419f8012325a0ccc0091aad062e0048e04830b00241ae417f8012316a0b0c009183105060048c72818300242bb40bf9f863e940d78fb2810b03c49f9407d801215dc2a6805e80df0024037836106da0dc402b80c0805b00245f6402597a201f41b0812b00fa52e4a2998e70b1a063c8cb8085001200b427b894b128e2ed45be8be7068e25a40128b91097a02fa03ec009025605040c79197005a2ed41a3807c828304ac2718beb02822fba0afc35500a5056ea2395710b6d005600a8930825700242bc80990b1a04ac0ad85a30b4253440af91272a1e387a0afd4d102b65dec02c97db031e454c956908d254a057c076977509ee387c80699110072111c1b990390002087c1118219243d056e0ab94d1001d055e19d8bf722110506004832117d904f67cc8627224904ae004813b025602648a9813d001213dc09d80990256454c8c98119002a42342c691d901d25aa40ad9750827b464c08c84f70b1a168c2d092a5255a0f6c9fe413b801204ac04c8139802a24f2095c00901320b3ca87820280fb00245f68bef176a09d45d14027809605747844009804e002202dd34104e501160318aaa803f007c0fc403188b602aa013c031004e15c40a0403186da5c42013c0270b46085c022807d031e00c42b9909d00b62312018c18f0c7d009e10b802728961c1409e804500fa00c4a208dad1b5233a45e18c5102fe356a013c4a7004e011403e818f23fe203a094d77d2ba20bca021c54d0085049e15b82ec82375d14aba802b29ce1cba013c5250ae216b42d88175004d03661ed951a818708ecb82806113221b9c353842120fd02e638582da8163005c3c4407b82c204a2011c0090185007691f9026801301140119441003a04ac004402380fa04f4022807b0012008c2b480b106060074033800907fa1dd400e88bf0172497c94f900e81632e8c011c07b004602c4004813d2aae236496c807d2f9e3342058c07d008a008c68d83fd00f6007403381c5186602e409c4023808a01ec0048775027a02dc0588cdf060601f444d8023031e45e41b88369024d02c6004887911be1e3c05898db00f902c6022813d001202dc43c88df0f1e036403d8ce11dde14e46ba83fd008a02c206cc009027a01f40e293c9014e2944913996280f70114004801d06b652ac03d80d9025604f400480b703aa01f206cc07b001245a409e407b9af663f41ad94ab00f602c609e80090eea007418d8d5b090615f432780090eea04f400e889731c2180c2fc85e31afe34ecaa083ef0c4101ee1ad94ab001263f400e8775027a35cc18d807b1ab501f609e8009008a3de2004c009165e00240cf8009030a036401180030061008e0c7802280130e2403e818501b2002468c8c3901720d0c09d8cd101622e8a064c483071500260c28031003a15c4064807d001252e40c5811b030a) (q (ReplayFast.packedGroup 6 0x161c228845b03820cdc9d986e71b86191a0e0c37306de221492f80210b1a46dc92e8f35028641e40d8917b0b0e116c0d685110d4e370c9d941ab86de0dcc0d58a95035b44f48db9977035e08448bd41ab86de0dac0078373236e03bc0d681d30fae4f740d5825d23ee1f543d587db00720084a8781c1132a5a1498c9211005e58140e381291645071e759925105a249820e0c1ad06ce41ec400826720f20354bb587e3087a0ff48bd925f02464ecc75998f1073906b61cd950f209906aeb6d80bb22f6024c108907882ff08ec030417d96b643020bbc413089d052e0a5800082b305dc82a4131893a0794a9f916082133e14340828a8207583c10e88b501e72584b0780f2815f00a406d406f8832604a02ed1b723a63adc8ef40338212107c1b9837102fa017400c84ef159201bca1f81d92722538454a80e501fa040ca75835f06da2afc019820703f60a044e881ad1e4100ce55f80190eb21bf4a75803300560af4b0281ed0c8257247fc972304363d340008f211d323f5a037c41f0fd9017620f87ed00ba0dc4af0858480d30db40bf405d883e1fb437e817d03b2040c07e943f0212071c02e80690e4a1a2c0e0846f1f7a0fc4060880e80d305f4a1f81d901fa11ac3f686fd272204241fb838d1de2030202ec06f17a2107c3f681c70dfa53ac1b881090e6205f40ec80fd272250fc0d584d7018201a402e83e480d30ff45e8817d083e076408180fd01ca5384a1f8371039609bc131905d015e01a4117815902265f6c098973d040e0bd490b41ab9db66672037c10900de132c26681fe80df04240be841f287e076407e81030fda071ca7581cf2e66072c4c7873101ca53841b880af2fb6081c037925b045e06ac95190fb252e0f3c683406f86e6071c20f817d03b203f4a708109287e040c0e79733015e5f6c103939109ae030413c83f505260cd41b98759083e05f4ae484c9199201bc6a140af883e203c26b80c107ea02bc0e881d586da0ce20e8c2bd04d1073e20f817d03b2040c0849375206d071e0c781c682b305740ac90dc83970dcc86b8fe103520db491541c7883e05f40ec8103021240da0a0c343028106ee6ad8347055105a60b481cf10b61f6a0bfc361038e0dc40df81bb223a003c150956504a609d438c935f11be1e3c2c9817f0a6a18d20e3c00f00ce03ca0ddc47d06c253849c88e89140a12e4bd181bb03c60ce413e939283770eec2c2903682ff0ce41b98f85212e5594007407d86e22652032c02501a21cc42c68695152a011c05384f500020e848ec80f50322497411781cb02ce55f40e888cf118e1f643ed884d2586206c402830d053e4e145e781bb0d610096016802500ca2f4424e804103de05fa032c02500ca00b45f586eb17be01f40e3989f17dd071e5da86eb06c62df42408a9480fb2fac032802d004a01f41b08bee80fb2f7c375989e804b01941fe8025093a631c10b804100f900960128a9480cb00b45e181c700ca129c0ea849f0b6e12a49cc41d5894e0102032c4a70cc607549d28bd10b161b2c7ba80652536218c343957083ab07542b78e9e83ab129c2c5804100c9071ec1b8bc2837711d424e92f117a106de69c8a9483130cb40074187932a2b2207bc0f7039a1f5c9ee80931d8e061623c976a82ef42242c79086829f08949d440bd849a02dc08a401980322c62054c0a70559026e04d83b480eb3a848ea401995d2061405e834508c605dc0c380a900ea0064a1987a2817b05dc03a8019017902a655880a902ee06140c38ae91a52053c55f418582ee01d400c82cc82ef08645588b29030e2ba438c866f068a208a03ac0a9030e05dc24e8074815300645978189030a02a457481bb068a06dc37585051c0506ee00c82cd03130864054801915d206140c481b7048a0d14a3288c725f64d3457241b7868a519446392c3327a625456f4189830a006457481b704320d143788188836f2ba40c28245015200640db81c703c219bc0dd8b23003206dc0e380a903c262541398ae90ea61adc0c282450cde237444e81d50582630c10141d5b12a236c43088dd112e2134139866f03aa09242e386b50d721cc416183150416140c283879f0dee14d429d8537070a20ec37d839703f2513c0f9963921a217f43ca420b862a0b0cc4a88dd111a09242e386b90e6213dc3cf87d7041614d429d853709fa1bec0fc85e5115667b414c848b17b5082ec4a88df0f1e236c43085930b2225ec245889883774be410141b795d206140548345030e633c2828ade830f0064597418581522c8c00c8209156e23bc4758abd0cde1934c4a8719008a237446d88d90906213444b88130f161d245258a270a0a0f241fc869f05de2ae44d586bb058214d429d853704620c5437d89bd31b230e498182b28153061c054820903761bc455f91bd18d502a60c386b9030a006427b8ae904160cec16d80a902020b0418f811110f20c5400081b70db21c9412d92e70566015c084850121aa0e8c169420b80322ba412380090416062437881c7319e080a123cae1319e2d52105c251237a2afa0c4cb43319e34fa0c3c18500322ba40c48abf0376082c19281870cb60c4c5aa420b957e06ec00c8ae901520d1419141bb830a0064574820918722ae419482510581062600c8189041230e455e871b237a2f5ca924189854e00645748189067602a4160831f036e) (ReplayFast.packedGroup 6 0x5e7a04dc3cb1d524c7425d914908260f348a2409180721e549f7919527ba163421e976b07fa12c203dc373007e0a0c40a805904fe099c0a185d5003601ec89090331f4e44c48a68039012608941da808d0f2a4fbc8ca93dd030902361ee8ed680f70dcc01f8283102a09fc1af82a704ce050c2ea803d00360dac007836f00f60144080407b80b201bc7c381c320d2421c01c8d43022a0894161970109124ea2037c1b302660ed417a80931fb500fe1b981430baa006c1b78105011a00fc133828504f609fc14180bd038601ec03782f50366026cbd7917080df01641b985d52262453411280a71d5203a40e683b50fb60244bb4806f228901ee2ea807b1d521b3448395b5012242c41da407b85ea06cc78883b50122241a01fc08d007a006c0a1836b001e0dbc0bf99eb019a01ec3f081c3007e4fec061403f81d204441b980d305ea06cc90c88990fae1f643db89c7219e06040a4921b0b1e00fc6f5830501b1034e02c83730baa44c411280d300d6060484f97af058e444c85885c281a74534b26865f0b8e1a540e98f910fb2451442291590d520f74342860f267a3d4203dc03d02fe67ac0668059011a0dcc0a185d500360dac007807b20663aa407480c3229a593411a9131044a034c9d48f91058645141cf8ece81a70dcc0358181213e5ebc16388f92c0501ee01e808d0036050c06697af02fe0dcc858811301863cac43480d300f6060485740d39e5621a48c5817f0d2a0dcc06982c3231e29f476783fd02d1044e73784731d81034e795964d10d208d48b88a7d029d03360828ac32d8d02361b981430baa00f41b7912100a202f4cf5808d2f5e459c858811902860dbc1b9806128d65cf205ec36b001e0d7c080408d86e600f400d814306d6003c0bf99eb030243040898a1900c308cc8ef405183be3f3a01ec05106de0dac1b9803d05ce0ba415c964f00c2543c7e7406186d60dbc02882e9056e0404007405182860dcc01e91a106d6003c162801b159100f600d814306d6003c02882c515920dac1b782e9056e0084030836706d60dbc17482b705ce0234028801b0286003c1b98283017a0a8ca8784b5079600f2030c36b06de04fc173403d80b208ac01e8167275a1e540308490817b0a0c00d836b06de0dcc173950f1cad02b615b82e8811b03bc046828333d6176cbe0900e811b0234054c01b152902361b988151e5603a40a1805106d6003c162801b004201fc04680a7af5e42c2046c36f024e2b2203fce6f06ce0a144bf40618fba4f74162825d264a02ea028c08d0036050c1b5800f00420dcc14a8061212a479c02680a9054e0a0c053906300fe0144894816d02e6432c901803b058e3adc90440a980c2479c0a19095011a006c1b5800f00420dcc1b380a701520aac0af80ad20c602f489482f5036608f41a58b8a817b0dcc0af814300360dac007950f01a502b634a804d1dfe084496999eb1336036c8b6843d1fa6480401485cf007244a4acf9337240502a614a89b900a2418c07f821101b645b401485cf029a44a2028c0cd00fe44a4a8793b322da06c4028407f809a059c17a81b3047a350c5d689351ff6196c38780a9275901860468ef91dfa050c0b3801b06d6003c14a8205046e09fc6df802f017a5814108906300fe018415689b91fa604340a6809304be0954900912903663b1c1da867f087e4dea03fc36b04fe36fc05e96050422418c017836f04ae08140468143001e0084088807f19fa0b1c1a590cb0446543c0d9912880ff0a5405681b322524cdc03f40ad8d5e02b4181834b047902b65b999390cfa02b205ec27f006102b6121934e811b0084046831d015a09fc1b340a781d2029ccf59062815b479c0a1909518720bd4894808d063a006c0a1836b001e00841b7950f05ce432c05e830e811b006c0a1836b011a479c61c82f52252059c007950f21960b1c16f882d0f7204da046c36f046e0dac13f89f3040a3bfc0a181670036003c0108373187236fc10d81e7022e432c08f81512c0a0844056808c82a3679c60f411f86de1c940c98870822f0b1c1788c111862044c08b93850e364f9a069c259219502b6a87912903662a52054c60b1f6902360079063058a0d4441687df011a56140ed964f20d1029e8d080ef1fa50236162822b03e901468b6906322b6432a018c02106cd006e046836b06e6006c08f8d05001e014408280a700420dac14a94bd01964b84018835f067202a415b8a20811b0dac1b9801b023e67ac68280a7001e05fc1af83c3012d01461b583730036047ccf58d05014e003c1b7911d2d1642c4069805102fe0d7c04b4051833a0ba2018c2db01020544b11808c8037006c1b5800f06e600c404c81568063006c1b982f3233a0bf200dc36b06e64a34108802106d60dcc0188585001e055ca8784db00a25ea400d900e8063063c1b9836f06d600841088627015a003c88484db023a1d64a87803111fa457c8078beb034e51aa018c22d031a161c2118030815b003c88484db023a063c3ac83352a1e0144056822d09ca139c2c3843b0d7e11b20a1c36b001e0dbc1b991b702860e0c92e819b034e45ec7f7950f2f52136c0d6888502922f8a0a1ca9506de050c7f78373236e67ac83c81b122f60dbc1b981ad0286449c7f7414386de3cd41b991b7004206ac2c68a95035a497c464888524ba050c83c81b122f6)))) (q (q (ReplayFast.packedGroup 6 0x2ca2013c0251bb200f4015858d004e16146a1833b028a17048ab402783160d84013403d8b1a1bf40128dd91a862334463881325864bec3e788791c0e1d5c391873506c20d8c6c0801319824e7c15a94f72692000498185830f060bb41028f052aee37ea012c02506c254240c5403b86c200966c0803b004a062a01dc02b118e4bec5948d810316350ca8f8be880631364063402b83162394aa98df3289e36b2013cd81004b0d1c594402183165454594401b80260df200bc4ef06cd004e0548013007a00841b5836f002e131c015907b2a1e265498c4017807a004c1b5836f004e0dcc1b5800f0286006c009801700420dbc012950f06ce0b54860402586d6003c0a18017004a04bc163801b00420dac1b7818706cd00960098031004a543c87c40318286004c01e81df044a543c8674025804a06c4074814302ce0dcc1b5801b0026016401d801706de00fc8579101024600c44ca93b3271a3acc27b90f107a201340e993ef0a921f6c02596f50606033c4c0404d8106022c19b824121fa215437389b880971f6440d97b5220500fea87801280773b8c0d889e51d81005e0128059007a004c0ef801b02860dac007836f06e6543c01385bf002e3b8c7888e8f1ece03a4112804a804f05cc99b80553235005e01e823b06de0dac009950f15ee171c133802503be050c1b980272182433c87c81b1044a42bc880938d0a4613dc87883d12206177c39b801711221842013c3730026543c0a185bf06d600941428027007a0dbc133805903be006c01d803f23a6486c0d88225231e4abc9c6852309ee4a5495883d3016100fe00782c70076543c2df80591d6e00fc02582252445012e163806d1eb500fe01d805c804f03a4076881512fe4742012c03d002608ec0a1836b001e00841b7837320aa39bc013835f2a1e2bdc81182c7007e4224012881500fe3caa01fc707018d009e0a1803d00260dcc82a8e6f06d6003c010836f004e543c1b39023132a0b1c98c8025005e4cdc8444027902a030c79540258076016475b9092802700f411d8013004e3aa402880250286009c0259131044a01341b99121007e3e9c07780391d52004c2ea803d003640cc47e90b100b61e549f793dd0b1a5dac1fe806b21be01848ac869507d60f8c8a78f510e6e184a035c06b146a451426b915280c3043486f84b30d4e1a9422880ab0dce0cdccba405b802600841b38373004a42c40138013007a0cdc030805b011a394a02dcea904760434156805b22b21a9420983d9228901868a783df22b1016e47e8ea904760ab4046914d08c21b9a012c0271d52004c01e823b004a40cc028c0ff055a036c070802b051100961b98027224200fc7d380ef0286175400d81cd0fae4f740259131044a013401c98dd0796004c0498ec72ed610f41fe8477229a043415784b302220092025c0130fc200f2013c013007a1f840a18027044a08cc9114027804e00fc1b981430baa00f41b5836f00b650a49968de100a20bd47ed804b035e41dc1089170809703bc01c8f0f1e16012c01e823b00360dac007836f06e62264c6e87d50fae0f2c3d593dd00c241a404989992e725dac05d84570cfe0fbc12a86290f221d9a030c13f1475014601e805b28520b0c013803f06e6050c2ea801b0612205c40d87c10fb2089c0288899266a20541088fb680a30dcc0a185d5007a016ca1482c30612207cb63802b06de0dac6f080270096004c01f823b003606cc03082ad01b606040288815092242243538039028e394a030c37301ca03fc086808f2751016e013804b002600fc1b981430baa00f411d801b06d6003c010829500c226e445082ad14760394086806f0536016c0d984911ca605f401c807b03a6023e165815880f717543ec8dfd1dad016e44c87d91036016c184406f8096175417a87e11fb6486483b9069007203dc7e4922280c3009c0258013007e0dcc0a185d5007a08ec00d836b001e0aac32f805105ea1f847ed803901de018444c98dd0fae0f2c3db808f138e433c0bc921b07be488a030cf1101c241da028c0270096004c01f83730286175400d836b001e0a6c028881500c20c2440d87d9039a06cc248817d00720604b80908907be3b5a030c02700260dac0078021052a016e61c834b047a067c0cc81b32a6a090c02d4051855600f40a1836b001e0844028830905864c64b02811480a3205c3e082271d820382013c013007e0dcc0a185d5007a08ec1b78ee300a2009c07f82ad00c201bc32f80e080df03fc1b99429265a5b1c16191a70056076c7c08308804f0dcc01e8143004e08943f091a6804f0dcc7e28039102a009c025801b02860dac007829b2182477c1b991d11f8a205401c814306de0f7499f946b09b64762013c04b007a08ec00d814306d6003c1b78373021a0ab48ef8233053643040c091d328d60f7c99f4013807e0dcc0a185d5007a006c1b5800f06de099c15282a706be0a1413d827f0506205403d809100de3b7477080511f8a469c82a8d43022a30e401c8225058609541848027102e20643d5801327ba0354bb583a51cb101be40a85d500de3e1c0e19069007204540998225058623f418493a9004e205c2c687e500264c7410983a92109024640a80590baa44848198fa71d5244c401c8093044a0ed447e8091013616342cf81d3229e1f643ed89a72dda45248a28177070e) (q (ReplayFast.packedGroup 6 0x74a75851e8047007c004802b003a085c48f802c803f0074011802f0b5e583c63f8019056e007c319996e80570d7c015402f80461c2c01680c7123d008e0168a39003a0b8c02f401d803a00bc020950f01bd007600e802f00460104a8792b500322c8c004870b01821304278841d100d008e00e80090e1600bc7ba80c6803b0104017950f003a054c0aa808300524c4c22181dc803b0d7c01e835500824ad401180e9007a4ad40118f75005e00c406080412a1e00b400e960f204d0076260954124fa01741b4911d003a383ca12403d86c20d7c01e8041005e00b40159155032e008a01ec47d0082004c1af9605005e3dd4a87805728fe665409284e3007a247439c82e306f25774a2780c0807b0ce431d86332c0a63047a29919007a540ca5e88b52059015e00d8041805e543ca708373272205bc5028a770082015c1b6960503f6053409283710672026c0348fcb1591015e1aa807c808300bc004837106da015a017c089005e00240488041287e3a2409f817b05d64e4c062841d01810106020808906e63322020c041011102461b68088805f00b451c802f00261304016836d2c0a036c0788e8933fe03cc096809101823e4a048c16519920242079c4db1f2503c6017836d0026562c19c80f102ea50fc664809a81e3130494181e281b70db41af80fd065e67fc06d80f32fd900be016802f01e20b5c0818023123d03c60178013005a0dc407881b481e70dc427780130da24e4c062802301820a7420e8069007503c6b07832f112900be1aa836b06be0db41b4802e811328e4016402f805a28e4000925f02aa00ac0a9802f0052058c0448083042a07ec989942703d22b2455f82c904da418a028c0130dc5011e02386c300a103be99199110dc503a607780e301d103be01680e90a4e23f2076c28d0a4e0272074d1dd01be53448ae407b801e00b40ab92892c1e23f4001807b0539001e196800681cf004c55f80e700020a5c55640e78026039c56482b706aa001c06a809b06e20ce41758aad001e0004313825b201d039e55f80e9162d039614880e515922afc07380cf01d307dcbee8aac81cf41d4163902081cb09dc9d380e181c20d341a4816081c330441a7823e812f583c079928880ff1094060406d801a00b436986dd1ce6013c2a8852f08ca230a032c7650dfa05c2027c5870256162a021c321003100de63d8000805b013c072875706c2010c0168217152a025c007836d031e0bcc462878312fd00b602780e500862a5401b802d0ab60db41b089c9001d010e032804f00860392032c065009f0394027805186c20022027c0e1009e01445df835501c200b4007896b1529014618e80e1009e2eb40168a95068e2dc4122957d118e4bec2048892809f039c02794b9152a011c1b0800d012e003a027c0e7008e2fac5f380e7174601fc1b1944317a200b43758be30026000438a804f16fa0d84c768bb50026014415a870100da00f2027c6770b761bac3a7865929e20fbca5488cf119a227429e853f109a214c4408a2325e6596c9a880f1009e09acc90407f9746039c1b08be3005a1d3c0748bd106c603b403f865929e20fbc91888cf17662f8453d8b7a80ff2f441b1805101da004c077807f1b4103be02880130a7203bc5e488bb178e012c01e40ef80a2004c03f40ed808e0d840168bbb1bb6300c5c2891311124b6413098e881d3039c0238beb17ce039c0098ba300a22f8c07485f5007a012c5f240e98026016c5e18715005a1bac00980010cb2514425188cf119a234429e85390a7e2234440878f128625143fd992101ea03e42ca40e781ce0d84016864d06c62ed45be8a9506b22e8a073c02d0bd212f436180e597de0386070802d176a2e8c1af8b7d270a23643c58b652afa2a52070c02d036e2e8a03dc6ad0b090196032802c80ab004c02a807a80d31a54034402182620082032c06500410376084802081b308e401040d783ae008206ac15f0041034e0c88020804b00940104007800e0082068c1350041014e0298020819b0bdc010407780ee0082008c6950021011e02380208083010401040c384e2008205ec0d1004102ee1f080208143028401040b189aa0082057c0d7004102ae4008020813f027c01040a993ee0082053d1610041026e7c28020812747bc0104091841e0082047c0e70041023634a97a28117624c0104081b35e008203fd477004101eec7b802080df1214010406d932e0082035d8e700410186bdf802080bb4264010405ba032008202cc62f00410156342802080a31a0c010404d8cc60082025c65f004100fe24e8020807b1aac010403b8d620082015c15302aa020c05740278b460372012c355000d002e0ae800a8043062ca85803b004a380c0c58e07063600841af987f198100965f48027004a0202013c0251b0200f4703818b25ba350c015818a804b009417f802728aa37a2012cd43007a381c0128dd9028a1c8401f8dfb2702236c40982fb041a559a01fc0271bd21584012818b0e4a00fc1db992d063211a42ad831709f100fe3928d43007a381c01280271bd237640a287211b9a544c46d881305f20ac46cd8cfa807b009c6f48561004a37646a1844b2c8e0bfc6e6803d1b020d94660815b09b900f60138de908960bfc0128dd91a860514390818b056a0be440892d90057547c5944027831600f40138cfb2a02) (ReplayFast.packedGroup 6 0x161a004c005001200c46824015800a409a007c00100260202003c001013e0072002c005000e026400e4007800a00742698001000e033400a8587000a0004007960f0141005600080590e46136c37e88710c820b64090400f805a543c8588007a72200140ba81bd000201ba002c005000e43540008029000e001400e812b2aea01542c54007805a543c00a4005918a0db48854001800a003c00180250002001cc2c97af0035001e0128627005e0014003800102920094b3f800f000604748928355032a004c087402f800a0004012800f00060474095938d005a50c4892802f276207aa017d38d005a06544a44001804a00b4000818e804b0014007813b0059006e002800f0006001c85a400f8036003c016802b003a4dd4bed811d006a029400088fc8037543c007c02b000a00c4016801d06be04a419688fd016603ec9444007800a00b400385a3000200aa003c02d000a085c00382f3007200ba003c0050b3e00ac00e821702ae0622002c00506da003c0038361003605040e4401b800e0d844dd400d818207c2003c007000a00b4000801b001a00aa00dc02d000a0004015802d000a00040c78007001e00949c8801b011a03240dd401b805a0014000818f0036013c0168005000200241b882eb05720aec0b286df05ce0d9c003800f004a53840df869305b6046c522866f2b02199c23a80368037003c002837321aa243c0858032800b001c01f804100ce0034385801b005a07140218ee3002e063c11682b70b0a013c1fe84f7000a130435f843d20c2139403d4043800e01040068361031e005a01bc39f0869006e003802506c20104006801b05fe0d7c6f5803f002608b401b944f11da379a020c01f005a0074196800f00a2520404b88fc807f00fc892803f005a010c003800d21fe616447e811d33c900fe021802d000e583c01f800d0b2e23f201fc13d0085001e003836d008200fc021c02f005900fe003836d000e0104021950f008e0074269803f00121cf405c403f800e0104021950f003a0d541af804509b60074269802d121600fc8584047803a1d5c0364045808e1612021c041003a00b48e190272c1e42c4464804308560192021c0cb0dfa020c42c4041a9a2001a01fc46501c5001e020801b008200fc18a85272646001a020c3710aaa00b40008371031e007488e8584807f00b401f800106e22754004403f80860d84020833500265dfc3ac85590b0a00fc0d1807f1e91010e004818f016a010201fc0091e5e583c01f4041803a43cc45a92470b0900fe01680ed224e0272018c00100590096015800d043e0b946bd40179a0a543c003400b80220a440708277082206e2003c011009200b2000c01306be0dc41b68031000e02b400080172efa59e4bba99110ffe424492f900f22ae01c4880920701d6002a00bc0310039001e1af8031007e0074b3c801106da0dc40098361001e00940038017040203942d480a6800f004c00380ee804b0dc40098001006200fc012841f21de0a3a01fc03f02ea43540188013003a5384bed80ef287e07f495a80c10cce01ca01fc35f06e20d8400b8031003a5384bed81fa80630094018836d06e2004c01f804109de02b4583804329c242d411697db289e07f2021c0032169010600899110442019a01fc01100620094009803f00ce001e003803a807f004c2d1803a8063004401f812b2ae600c201fc01106da00941b8801300ce0adc27781d521aa05d4a1f809b001e00ce38981a119ad00c604c8138804b0dc43a585510065006600896e328de0a3402d80c08023086400880310eea00942c281dc8023009400c994f006219f40128019007e0d5456486f306761dd4008832d21d600743bb858b11b201543c589ed0ebd00fe0088025006200b400c835f157e43ac33e877b11b6204c01f80bb01aa006c56482ff01a62ac42948ddb2a9a2b8201fc031004a0064008877521d60d7c55f8013005a06fc020801d030659e40dc80e7007e029a020c01100621dd4012801300ee00ea01ec0130075009656d8031005a004443c88dd007a2ba40208ac901ae0d7c0128abf00c6111c0218ab9168e030c9f58b12808727b48548030808300c443c88d90f164b7c558403d80620c7405b8043165500c60088b2f00522c8c2a2804315d20064a218363005a2afc5848b2b15b6289437597e700890046008801906be2afc0098001052e2ac2008c01100860d7c00880430a8a004c0088219007a2b243798abf0062086201ec7590e4e0adc36a401180220d843e6821880232ba40088287165d0046a218063002100e62d18003057e5eec001950f0b4625240164031915e052a00fc18f003d00be16780148057063c00e402986c200b40358757031e002400c801d0e16000c3c087350271008e00a802c803b007c00e950f06e60dc41b694cf00525d1444a401d803e0db4007802d036a007c1b8925f003e0dcc000801d02d6007c4c79197045e008c01c80950342096c16e808504ce0f6c1e8957129064a9a011d60f201d007600f801d083e4aba00fcf75003a0bcc016801f00ea00b400f803105ad007e00f950f0111007e011801f003a085c1324023803e00742a6851e803f583c00e802d003e008c01580bf005e087408180131b4a096c10481ef123d00be016801d0a3e0da42d981ef071e409c564820306061584114402b8046))) (q (ReplayFast.packedGroup 3 0x31e4009835f2fee008406e800a800f00140008007005602ac01c803a800f001c002800101b205e417980390291001e00380050002004c37180d5051a034c82f4007800a00ac01c800100790016004836d000a409c003801d0002016400680cb011e02f4057400d8002021c041810700dd001e003836d0011001e00680070292003c2d988c90045003e00080cd0039003600a800523d900260028017116a007400780092a1a0004009837105d61b7c006801b0076168c01394e10152012c522400d8002004c007800500520034058824a802f007400780092a1a000400b95752e8a013405180d1003700041b380610116) (q (ReplayFast.packedGroup 2 0x1c0008005065a014c19a89e5005a000c028801301de0d7ca4080790013000478b88a301c2069457f90530126033c13b400780020014196805300060844077835f0031000e0038005042e0004a688003042200ea001c0070006007c00080530742001409489e5005a017c26d82170306228c78b81a9034a) (ReplayFast.packedGroup 1 0x44001800506c20002002c0310007063c0024001800200141968053005a000c003806700a2004c077835f31825204a448008800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37072 : (runProg 6 (evenMask 217) (s37072,get4 s37072 0) p37072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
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
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z6869,(R u1 Z4 1)⟩,⟨(R Z915 u86 86),Z4406,(R (R Z7556 u64 64) u128 128),(R Z915 u86 86)⟩,⟨Z1931,(R Z5047 u79 79),Z1931,Z1931⟩,⟨Z2675,(R (R Z5831 u45 45) u109 109),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z167 68),Z3778,(R Z7013 u47 47),(R u68 Z167 68)⟩,⟨Z1161,Z4722,Z7803,Z1161⟩,⟨Z2040,(R Z5184 u86 86),Z2040,Z2040⟩,⟨(R u117 Z2833 117),Z6142,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4008 u78 78),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1396,(R Z4846 u78 78),Z1396,Z1396⟩,⟨(R Z2210 u47 47),(R (R Z5396 u45 45) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),Z6418,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z595,Z4189,(R Z7358 u46 46),Z595⟩,⟨(R u1 Z1663 1),(R Z4931 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u109 109),(R (R Z5562 u45 45) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u95 Z3256 95),Z6725,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,(R Z6898 u47 47),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z4529,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1963,(R Z5076 u86 86),Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z5860,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3809,Z7053,(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),(R (R Z4749 u78 78) u79 79),(R (R Z7836 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨Z2066,Z5228,Z2066,Z2066⟩,⟨(R Z2881 u64 64),(R Z6222 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4040 u78 78),(R (R Z7201 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1470 u31 31),(R Z4875 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2232,(R Z5443 u91 91),Z2232,Z2232⟩,⟨(R u57 Z3015 57),(R (R Z6490 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z660,Z4248,(R (R Z7410 u64 64) u128 128),Z660⟩,⟨Z1761,(R (R Z4955 u79 79) u91 91),Z1761,Z1761⟩,⟨Z2487,(R (R Z5672 u45 45) u109 109),Z2487,Z2487⟩,⟨Z3372,Z6754,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R (R Z6931 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1018 u116 116),(R (R Z4634 u45 45) u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z1018 u116 116)⟩,⟨Z1984,(R Z5104 u86 86),Z1984,Z1984⟩,⟨(R u117 Z2749 117),Z6002,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z254,Z3861,(R (R Z7081 u64 64) u128 128),Z254⟩,⟨(R Z1282 u91 91),(R Z4778 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5288 u45 45) u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4068 u79 79),(R Z7254 u47 47),(R Z487 u78 78)⟩,⟨Z1507,(R Z4891 u78 78),Z1507,Z1507⟩,⟨(R Z2263 u42 42),(R (R (R Z5483 u45 45) u91 91) u109 109),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3094,(R (R Z6566 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z759,Z4310,(R (R Z7452 u64 64) u128 128),Z759⟩,⟨Z1813,(R Z4991 u79 79),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5699,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,(R Z6789 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3719,Z6953,(R u4 Z149 4)⟩,⟨Z1098,Z4680,(R (R (R Z7732 u64 64) u116 116) u128 128),Z1098⟩,⟨Z2014,(R Z5146 u86 86),Z2014,Z2014⟩,⟨(R u117 Z2781 117),Z6077,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3886,Z7131,(R Z332 u79 79)⟩,⟨Z1326,(R (R Z4810 u78 78) u91 91),Z1326,Z1326⟩,⟨(R u106 Z2178 106),Z5336,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2942 121),(R (R Z6347 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4126 u86 86),Z7301,(R u4 Z557 4)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R Z4909 u79 79) u86 86),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u106 Z2280 106),Z5528,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6678 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4354 u91 91),Z7491,(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5024 u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z5802,Z2634,Z2634⟩,⟨Z3495,(R Z6826 u47 47),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R (R Z6878 u46 46) u47 47),(R u1 Z9 1)⟩,⟨Z924,Z4478,(R (R (R Z7566 u64 64) u116 116) u128 128),Z924⟩,⟨(R Z1946 u46 46),(R Z5052 u79 79),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2681,(R (R Z5835 u45 45) u109 109),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z171 68),Z3786,(R (R Z7030 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u95 Z1166 95),(R (R Z4735 u78 78) u79 79),(R Z7810 u116 116),(R u95 Z1166 95)⟩,⟨Z2047,(R (R Z5200 u45 45) u109 109),Z2047,Z2047⟩,⟨(R u117 Z2843 117),(R Z6158 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4017 u45 45) u78 78) u109 109),Z7177,(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z4851 u45 45) u78 78) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2216,Z5405,Z2216,Z2216⟩,⟨(R u121 Z2981 121),(R Z6442 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z613,Z4198,(R Z7384 u46 46),Z613⟩,⟨(R u65 Z1694 65),(R Z4936 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u79 79),Z5568,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3323,Z6732,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z6906,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4590 u45 45) u109 109),(R (R Z7642 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1967,(R Z5081 u86 86),Z1967,Z1967⟩,⟨(R u53 Z2736 53),Z5868,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3828,(R Z7064 u46 46),(R u65 Z214 65)⟩,⟨(R u96 Z1226 96),(R (R Z4754 u78 78) u86 86),(R (R (R Z7842 u64 64) u116 116) u128 128),(R u96 Z1226 96)⟩,⟨Z2071,Z5233,Z2071,Z2071⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z6232 u64 64) u128 128),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4044 u78 78),(R (R Z7214 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u95 Z1474 95),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2236,(R Z5450 u91 91),Z2236,Z2236⟩,⟨(R u121 Z3036 121),Z6494,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,Z4265,Z7428,Z669⟩,⟨Z1773,(R (R Z4963 u79 79) u91 91),Z1773,Z1773⟩,⟨Z2495,(R (R Z5681 u45 45) u109 109),Z2495,Z2495⟩,⟨Z3378,Z6764,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,Z6935,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4641 u45 45) u109 109),Z7690,(R u117 Z1064 117)⟩,⟨(R Z2001 u47 47),(R Z5111 u86 86),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2753,(R Z6016 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3874,(R Z7093 u116 116),(R (R Z279 u78 78) u86 86)⟩,⟨Z1302,(R (R (R Z4791 u45 45) u78 78) u109 109),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5297,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6306,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z515,(R (R (R Z4090 u45 45) u79 79) u109 109),(R (R Z7277 u64 64) u128 128),Z515⟩,⟨Z1517,(R Z4896 u78 78),Z1517,Z1517⟩,⟨Z2267,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2267,Z2267⟩,⟨(R Z3102 u116 116),(R (R Z6626 u64 64) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z767,(R Z4322 u91 91),(R (R Z7473 u64 64) u128 128),Z767⟩,⟨Z1817,(R Z4997 u79 79),Z1817,Z1817⟩,⟨Z2576,Z5707,Z2576,Z2576⟩,⟨Z3428,Z6795,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R (R Z6970 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1130,Z4686,(R Z7756 u47 47),Z1130⟩,⟨Z2024,(R (R (R Z5165 u45 45) u86 86) u109 109),Z2024,Z2024⟩,⟨(R u117 Z2787 117),(R Z6092 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3976 u78 78) u79 79),(R (R Z7136 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1336,(R (R (R Z4818 u45 45) u78 78) u109 109),Z1336,Z1336⟩,⟨(R u106 Z2182 106),(R (R Z5355 u45 45) u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z564 4),(R Z4134 u86 86),Z7310,(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4916 u79 79) u86 86),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2285,(R (R Z5534 u45 45) u109 109),Z2285,Z2285⟩,⟨Z3204,(R (R Z6690 u46 46) u47 47),Z3204,Z3204⟩⟩,⟨⟨Z859,(R Z4362 u91 91),Z7501,Z859⟩,⟨(R u68 Z1859 68),(R (R (R Z5032 u45 45) u79 79) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,(R (R Z5819 u45 45) u109 109),Z2659,Z2659⟩,⟨Z3503,Z6831,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R (R (R Z6883 u64 64) u116 116) u128 128),(R u1 Z14 1)⟩,⟨Z940,Z4490,(R (R Z7587 u64 64) u128 128),Z940⟩,⟨(R Z1950 u46 46),(R Z5057 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2690,Z5839,Z2690,Z2690⟩⟩,⟨⟨Z175,Z3793,(R (R (R Z7035 u47 47) u64 64) u128 128),Z175⟩,⟨(R u95 Z1175 95),(R (R Z4740 u78 78) u79 79),(R (R (R Z7817 u64 64) u116 116) u128 128),(R u95 Z1175 95)⟩,⟨Z2056,(R (R (R Z5214 u45 45) u91 91) u109 109),Z2056,Z2056⟩,⟨(R u117 Z2847 117),Z6170,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R Z4025 u78 78),(R Z7186 u116 116),Z387⟩,⟨(R u96 Z1431 96),(R Z4855 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2221,Z5413,Z2221,Z2221⟩,⟨(R u57 Z3001 57),(R (R Z6448 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4218,(R (R Z7392 u46 46) u47 47),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1712,(R (R (R Z4944 u45 45) u79 79) u109 109),Z1712,Z1712⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5575,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3339,Z6738,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z6914 u47 47),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4608,Z7661,(R u4 Z989 4)⟩,⟨Z1971,(R Z5087 u86 86),Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z5954,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3837,Z7068,Z228⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R (R (R Z7848 u64 64) u116 116) u128 128),(R u57 Z1239 57)⟩,⟨Z2077,Z5253,Z2077,Z2077⟩,⟨(R (R Z2910 u116 116) u128 128),Z6254,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z461,(R Z4054 u79 79),(R (R Z7226 u64 64) u128 128),Z461⟩,⟨Z1481,(R Z4883 u78 78),Z1481,Z1481⟩,⟨Z2240,(R Z5458 u91 91),Z2240,Z2240⟩,⟨Z3052,(R Z6526 u116 116),Z3052,Z3052⟩⟩,⟨⟨Z707,(R (R Z4282 u45 45) u109 109),Z7434,Z707⟩,⟨Z1789,(R Z4968 u79 79),Z1789,Z1789⟩,⟨(R Z2503 u128 128),(R (R Z5685 u45 45) u109 109),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3386,(R Z6775 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R Z6942 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z4646 u45 45) u109 109),(R (R Z7717 u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z2005,(R (R (R Z5130 u45 45) u86 86) u109 109),Z2005,Z2005⟩,⟨(R u53 Z2757 53),Z6030,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z302,Z3878,Z7107,Z302⟩,⟨Z1311,(R Z4798 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2167 106),(R (R (R Z5319 u45 45) u91 91) u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2934 121),Z6326,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4104 u79 79),(R (R Z7287 u46 46) u47 47),(R Z543 u91 91)⟩,⟨(R Z1521 u32 32),(R Z4900 u78 78),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u106 Z2271 106),(R Z5500 u91 91),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6646 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4334 u91 91),(R (R Z7478 u64 64) u128 128),(R Z783 u32 32)⟩,⟨(R u4 Z1827 4),(R (R (R Z5004 u45 45) u79 79) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2605,(R (R Z5730 u45 45) u109 109),Z2605,Z2605⟩,⟨Z3462,(R Z6803 u47 47),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3756,(R (R Z6981 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1151 u31 31),Z4696,(R (R Z7763 u46 46) u47 47),(R Z1151 u31 31)⟩,⟨Z2028,(R (R (R Z5169 u45 45) u86 86) u109 109),Z2028,Z2028⟩,⟨(R u53 Z2809 53),Z6102,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3980 u78 78) u86 86),(R (R Z7157 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1340,(R Z4823 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2186 106),(R (R Z5382 u45 45) u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),Z6382,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4159 u45 45) u86 86) u109 109),(R (R Z7331 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4920 u79 79) u86 86),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u106 Z2386 106),Z5540,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3208 u128 128),(R (R Z6702 u47 47) u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z877,Z4378,(R (R Z7511 u64 64) u128 128),Z877⟩,⟨(R u117 Z1900 117),(R Z5037 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,(R (R Z5823 u45 45) u109 109),Z2665,Z2665⟩,⟨Z3531,(R Z6844 u46 46),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,Z6887,(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z4506,(R (R Z7622 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1957,(R Z5071 u86 86),Z1957,Z1957⟩,⟨(R u53 Z2722 53),Z5854,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3801,Z7040,(R u1 Z182 1)⟩,⟨Z1198,(R (R Z4745 u78 78) u79 79),(R (R (R Z7829 u46 46) u64 64) u128 128),Z1198⟩,⟨Z2061,Z5223,Z2061,Z2061⟩,⟨Z2871,Z6190,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u78 78),Z7196,(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2225,(R (R (R Z5423 u45 45) u91 91) u109 109),Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z6474,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,Z4234,(R (R (R Z7397 u64 64) u116 116) u128 128),Z654⟩,⟨(R Z1738 u42 42),(R Z4950 u79 79),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2481,Z5657,Z2481,Z2481⟩,⟨Z3353,(R Z6745 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,Z6922,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4626 u45 45) u109 109),(R (R Z7677 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1975,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z5970,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,Z3854,Z7076,Z248⟩,⟨(R u121 Z1270 121),(R (R Z4765 u78 78) u86 86),(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),(R u121 Z1270 121)⟩,⟨Z2081,(R (R Z5277 u45 45) u109 109),Z2081,Z2081⟩,⟨(R u57 Z2917 57),(R Z6278 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z469,(R (R Z4064 u79 79) u91 91),Z7243,Z469⟩,⟨Z1498,(R Z4887 u78 78),Z1498,Z1498⟩,⟨Z2248,(R Z5476 u91 91),Z2248,Z2248⟩,⟨(R Z3073 u64 64),Z6546,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4298,Z7447,(R (R Z729 u31 31) u47 47)⟩,⟨Z1799,(R Z4975 u79 79),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5694,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z6779,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3691,Z6948,(R u4 Z145 4)⟩,⟨Z1088,Z4670,(R (R Z7726 u64 64) u128 128),Z1088⟩,⟨Z2010,(R Z5135 u86 86),Z2010,Z2010⟩,⟨(R u53 Z2761 53),Z6040,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z323,Z3882,(R (R Z7117 u64 64) u128 128),Z323⟩,⟨Z1317,(R (R Z4804 u78 78) u91 91),Z1317,Z1317⟩,⟨(R u106 Z2174 106),Z5328,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2938 121),(R Z6340 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4114 u79 79),(R (R (R Z7292 u64 64) u116 116) u128 128),(R u4 Z548 4)⟩,⟨Z1533,(R (R Z4904 u79 79) u86 86),Z1533,Z1533⟩,⟨Z2275,Z5521,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6662 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4346 u91 91),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1834 4),(R Z5009 u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2610 u116 116),(R (R Z5792 u45 45) u109 109),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3471,(R Z6816 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R (R Z6991 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1156,Z4704,(R (R (R Z7767 u47 47) u64 64) u128 128),Z1156⟩,⟨Z2032,(R Z5176 u86 86),Z2032,Z2032⟩,⟨(R u53 Z2819 53),Z6118,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3988 u78 78),(R (R Z7166 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R Z1364 u31 31),(R (R (R Z4841 u45 45) u78 78) u109 109),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2191,(R (R Z5392 u45 45) u109 109),Z2191,Z2191⟩,⟨(R u121 Z2973 121),(R (R Z6397 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4174 u86 86),(R Z7350 u47 47),(R u68 Z587 68)⟩,⟨(R u96 Z1646 96),(R Z4925 u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2432,Z5557,Z2432,Z2432⟩,⟨(R (R Z3233 u31 31) u64 64),Z6716,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z899,Z4393,(R Z7528 u47 47),Z899⟩,⟨(R u117 Z1913 117),(R Z5042 u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,(R (R Z5827 u45 45) u109 109),Z2671,Z2671⟩,⟨Z3539,Z6863,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R (R Z6873 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z916 u86 86),Z4410,(R (R Z7560 u64 64) u128 128),(R Z916 u86 86)⟩,⟨Z1937,(R Z5048 u79 79),Z1937,Z1937⟩,⟨Z2677,(R (R Z5832 u45 45) u109 109),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z168 68),Z3780,(R (R Z7015 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u95 Z1163 95),Z4730,(R Z7805 u47 47),(R u95 Z1163 95)⟩,⟨Z2044,(R Z5186 u86 86),Z2044,Z2044⟩,⟨(R u117 Z2834 117),Z6146,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4013 u78 78),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u68 Z371 68)⟩,⟨Z1398,(R Z4847 u78 78),Z1398,Z1398⟩,⟨(R Z2212 u47 47),Z5401,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6422,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z599,Z4190,(R Z7359 u47 47),Z599⟩,⟨(R u1 Z1668 1),(R Z4933 u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5563 u45 45) u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R u95 Z3257 95),(R Z6727 u46 46),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R (R Z6900 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z4530,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u4 Z976 4)⟩,⟨Z1964,(R Z5077 u86 86),Z1964,Z1964⟩,⟨(R u53 Z2729 53),Z5861,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3823,Z7056,(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R (R Z4750 u78 78) u79 79),(R (R Z7837 u46 46) u47 47),(R u96 Z1213 96)⟩,⟨Z2067,Z5229,Z2067,Z2067⟩,⟨(R Z2883 u64 64),(R Z6226 u116 116),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4041 u78 78),Z7202,(R u65 Z424 65)⟩,⟨(R Z1471 u31 31),(R (R (R Z4876 u45 45) u78 78) u109 109),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2233,(R (R (R Z5446 u45 45) u91 91) u109 109),Z2233,Z2233⟩,⟨(R u121 Z3026 121),(R (R Z6491 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z663,Z4250,Z7418,Z663⟩,⟨Z1765,(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),Z1765,Z1765⟩,⟨Z2489,Z5674,Z2489,Z2489⟩,⟨Z3373,(R Z6760 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,Z6932,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4635 u45 45) u109 109),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u53 Z1027 53)⟩,⟨Z1990,(R Z5106 u86 86),Z1990,Z1990⟩,⟨(R u117 Z2750 117),Z6006,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z258,Z3866,Z7082,Z258⟩,⟨Z1288,(R (R Z4784 u78 78) u91 91),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5289 u45 45) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z6294,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,(R Z4085 u79 79),(R (R Z7256 u64 64) u128 128),Z493⟩,⟨Z1508,(R Z4893 u78 78),Z1508,Z1508⟩,⟨(R Z2264 u42 42),(R (R (R Z5484 u45 45) u91 91) u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z6568 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨Z760,(R Z4314 u91 91),Z7462,Z760⟩,⟨Z1814,(R (R (R Z4994 u45 45) u79 79) u109 109),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5701,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R Z6790 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3721,(R (R Z6958 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1100,Z4681,(R (R Z7747 u64 64) u128 128),Z1100⟩,⟨Z2018,(R Z5147 u86 86),Z2018,Z2018⟩,⟨(R u117 Z2782 117),Z6078,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3914 u91 91),Z7132,(R Z333 u79 79)⟩,⟨Z1328,(R (R Z4811 u78 78) u91 91),Z1328,Z1328⟩,⟨(R u106 Z2179 106),Z5337,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2943 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4129 u86 86) u91 91),(R Z7303 u46 46),(R u4 Z560 4)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R Z4910 u79 79) u86 86),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u106 Z2281 106),Z5529,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6682 u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4356 u91 91),Z7494,(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R (R (R Z5029 u45 45) u79 79) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,Z5809,Z2635,Z2635⟩,⟨Z3496,(R Z6827 u116 116),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R (R Z6879 u46 46) u116 116),(R u1 Z11 1)⟩,⟨Z928,(R (R Z4482 u45 45) u109 109),(R Z7576 u116 116),Z928⟩,⟨Z1947,(R Z5053 u79 79),Z1947,Z1947⟩,⟨Z2683,(R (R Z5836 u45 45) u109 109),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z172 68),Z3787,(R (R Z7031 u46 46) u47 47),(R u68 Z172 68)⟩,⟨(R u95 Z1169 95),(R (R (R Z4736 u78 78) u79 79) u91 91),(R (R Z7812 u46 46) u47 47),(R u95 Z1169 95)⟩,⟨Z2050,Z5205,Z2050,Z2050⟩,⟨(R u117 Z2844 117),(R Z6162 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4018 u45 45) u78 78) u109 109),Z7182,(R u68 Z378 68)⟩,⟨Z1418,(R Z4852 u78 78),Z1418,Z1418⟩,⟨Z2217,Z5408,Z2217,Z2217⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6445 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4200,(R (R Z7387 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z4937 u79 79) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2453 u79 79) u109 109),Z5570,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3331,Z6733,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z6907,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4593,(R Z7649 u47 47),(R u4 Z984 4)⟩,⟨Z1968,(R Z5084 u86 86),Z1968,Z1968⟩,⟨(R u117 Z2737 117),Z5869,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3829,(R Z7065 u47 47),(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),(R (R Z4756 u78 78) u86 86),(R (R Z7843 u46 46) u47 47),(R u96 Z1228 96)⟩,⟨Z2072,Z5247,Z2072,Z2072⟩,⟨(R (R Z2907 u116 116) u128 128),Z6234,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4046 u78 78),Z7217,(R u65 Z431 65)⟩,⟨(R u95 Z1475 95),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2237,(R Z5451 u91 91),Z2237,Z2237⟩,⟨(R u121 Z3037 121),Z6506,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4266,Z7429,(R Z676 u46 46)⟩,⟨Z1782,(R (R Z4964 u79 79) u91 91),Z1782,Z1782⟩,⟨Z2498,(R (R Z5682 u45 45) u109 109),Z2498,Z2498⟩,⟨Z3382,Z6767,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3672,Z6936,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4642 u45 45) u109 109),(R Z7693 u46 46),(R u117 Z1065 117)⟩,⟨(R Z2002 u47 47),(R Z5112 u86 86),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2754 53),(R Z6018 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3875,(R (R Z7094 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1305,(R Z4792 u78 78),Z1305,Z1305⟩,⟨(R u106 Z2163 106),Z5303,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2931 121),Z6310,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z517,(R (R (R Z4091 u45 45) u79 79) u109 109),(R Z7280 u47 47),Z517⟩,⟨Z1518,(R Z4897 u78 78),Z1518,Z1518⟩,⟨(R Z2268 u42 42),(R Z5490 u91 91),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3103 u116 116) u128 128),Z6630,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z771,(R Z4324 u91 91),Z7474,Z771⟩,⟨Z1818,(R Z4998 u79 79),Z1818,Z1818⟩,⟨Z2581,Z5723,Z2581,Z2581⟩,⟨Z3430,Z6796,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3729,Z6976,(R u4 Z156 4)⟩,⟨Z1132,Z4690,(R (R Z7758 u64 64) u128 128),Z1132⟩,⟨Z2025,(R (R (R Z5166 u45 45) u86 86) u109 109),Z2025,Z2025⟩,⟨Z2806,(R Z6094 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3977 u78 78) u86 86),(R Z7149 u47 47),(R u4 Z340 4)⟩,⟨Z1337,(R Z4819 u78 78),Z1337,Z1337⟩,⟨(R u106 Z2183 106),Z5357,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2947 57),Z6362,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4142 u86 86),(R Z7316 u46 46),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4917 u79 79) u86 86),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2287,Z5535,Z2287,Z2287⟩,⟨(R Z3205 u128 128),(R (R Z6694 u46 46) u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z864,(R Z4364 u91 91),Z7502,Z864⟩,⟨(R u68 Z1862 68),(R (R (R Z5033 u45 45) u79 79) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2660 u116 116),(R (R Z5820 u45 45) u109 109),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3527,Z6833,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z6884,(R u1 Z15 1)⟩,⟨Z942,Z4494,Z7589,Z942⟩,⟨Z1951,(R (R Z5058 u86 86) u91 91),Z1951,Z1951⟩,⟨Z2691,Z5843,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z176 1),Z3795,(R (R (R Z7036 u64 64) u116 116) u128 128),(R u1 Z176 1)⟩,⟨Z1178,(R (R Z4742 u78 78) u79 79),(R (R Z7822 u64 64) u128 128),Z1178⟩,⟨Z2058,(R Z5215 u91 91),Z2058,Z2058⟩,⟨(R u117 Z2848 117),Z6172,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4026 u78 78),(R (R Z7187 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1432 96),(R Z4856 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2222,Z5416,Z2222,Z2222⟩,⟨(R u57 Z3002 57),Z6469,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4222 u45 45) u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1734 u42 42),(R Z4947 u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5582,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3341,Z6740,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R (R Z6916 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4612,(R (R Z7666 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1972,(R (R Z5088 u86 86) u91 91),Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z5958,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,Z3841,Z7069,Z237⟩,⟨(R u57 Z1242 57),(R (R Z4761 u78 78) u86 86),(R (R (R Z7849 u46 46) u47 47) u116 116),(R u57 Z1242 57)⟩,⟨Z2078,Z5254,Z2078,Z2078⟩,⟨(R (R Z2911 u116 116) u128 128),Z6266,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4056 u79 79),(R Z7235 u47 47),(R Z462 u42 42)⟩,⟨(R u95 Z1484 95),(R Z4884 u78 78),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2241,(R Z5462 u91 91),Z2241,Z2241⟩,⟨Z3066,(R (R Z6530 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z710,Z4290,Z7439,Z710⟩,⟨Z1790,(R Z4970 u79 79),Z1790,Z1790⟩,⟨(R Z2504 u128 128),(R (R Z5686 u45 45) u109 109),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3390,(R Z6776 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R Z6943 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R (R Z4647 u45 45) u109 109),(R Z7719 u46 46),Z1082⟩,⟨Z2007,(R Z5132 u86 86),Z2007,Z2007⟩,⟨(R u53 Z2758 53),Z6034,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z303,Z3879,Z7108,Z303⟩,⟨Z1312,(R (R Z4799 u78 78) u91 91),Z1312,Z1312⟩,⟨(R u106 Z2169 106),(R Z5320 u91 91),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2935 121),Z6330,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4105 u79 79),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1522 u32 32),(R Z4901 u78 78),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u106 Z2272 106),(R Z5504 u91 91),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6650 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4337 u45 45) u91 91) u109 109),(R (R Z7482 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u4 Z1828 4),(R Z5005 u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2607 u116 116),(R (R Z5731 u45 45) u109 109),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3465,(R (R Z6805 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,Z6982,(R u68 Z160 68)⟩,⟨(R Z1153 u31 31),Z4697,(R (R Z7764 u46 46) u116 116),(R Z1153 u31 31)⟩,⟨Z2029,(R (R (R Z5170 u45 45) u86 86) u109 109),Z2029,Z2029⟩,⟨(R u53 Z2810 53),Z6106,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3982 u78 78),(R Z7159 u46 46),(R u4 Z347 4)⟩,⟨Z1343,(R Z4824 u78 78),Z1343,Z1343⟩,⟨(R u106 Z2187 106),Z5388,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2953 57),(R Z6386 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4166 u86 86),(R Z7340 u47 47),(R u68 Z581 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4921 u79 79),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2388,(R (R Z5551 u45 45) u109 109),Z2388,Z2388⟩,⟨Z3209,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z882,(R (R Z4389 u45 45) u109 109),Z7512,Z882⟩,⟨(R u117 Z1903 117),(R Z5038 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,(R (R Z5824 u45 45) u109 109),Z2667,Z2667⟩,⟨Z3534,(R Z6845 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,Z6888,(R u65 Z20 65)⟩,⟨(R Z968 u91 91),Z4510,(R (R Z7626 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1959,(R Z5072 u86 86),Z1959,Z1959⟩,⟨(R u53 Z2724 53),Z5855,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3803,Z7042,(R u1 Z186 1)⟩,⟨(R Z1203 u32 32),(R (R Z4746 u78 78) u79 79),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z1203 u32 32)⟩,⟨Z2062,Z5224,Z2062,Z2062⟩,⟨Z2875,Z6210,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z415 65),(R Z4034 u78 78),Z7197,(R u65 Z415 65)⟩,⟨(R Z1444 u91 91),(R Z4869 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2226,(R Z5424 u91 91),Z2226,Z2226⟩,⟨(R u57 Z3012 57),(R Z6478 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z655,Z4238,Z7398,Z655⟩,⟨(R u106 Z1743 106),(R Z4951 u79 79),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2482,Z5659,Z2482,Z2482⟩,⟨Z3355,(R Z6746 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,Z6926,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4628 u45 45) u109 109),(R (R Z7681 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1976,(R (R Z5100 u86 86) u91 91),Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z5974,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,Z3858,Z7077,Z249⟩,⟨(R u121 Z1271 121),(R (R Z4766 u78 78) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,(R (R Z5285 u45 45) u109 109),Z2082,Z2082⟩,⟨(R u57 Z2918 57),(R Z6284 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4065 u79 79),(R Z7245 u47 47),(R u106 Z470 106)⟩,⟨Z1500,(R Z4888 u78 78),Z1500,Z1500⟩,⟨Z2249,(R Z5478 u91 91),Z2249,Z2249⟩,⟨(R Z3074 u64 64),(R Z6554 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z4302,Z7448,(R (R Z730 u31 31) u47 47)⟩,⟨Z1802,(R Z4976 u79 79),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5695,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z6781,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3692,Z6949,(R u4 Z146 4)⟩,⟨Z1090,Z4674,(R (R Z7727 u46 46) u47 47),Z1090⟩,⟨Z2011,(R Z5136 u86 86),Z2011,Z2011⟩,⟨(R u53 Z2762 53),Z6042,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3883,Z7118,(R Z328 u79 79)⟩,⟨Z1320,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z1320,Z1320⟩,⟨(R u106 Z2175 106),Z5329,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2939 121),(R Z6342 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4116 u79 79),Z7295,(R u4 Z551 4)⟩,⟨(R u96 Z1539 96),(R (R Z4905 u79 79) u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2276,(R (R Z5524 u45 45) u109 109),Z2276,Z2276⟩,⟨Z3158,(R Z6666 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z811,(R Z4348 u91 91),(R (R Z7486 u47 47) u116 116),Z811⟩,⟨(R u4 Z1836 4),(R Z5010 u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,(R (R Z5793 u45 45) u109 109),Z2611,Z2611⟩,⟨Z3472,(R (R Z6817 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R Z6998 u47 47),(R u68 Z164 68)⟩,⟨(R u95 Z1157 95),Z4706,(R (R (R Z7768 u64 64) u116 116) u128 128),(R u95 Z1157 95)⟩,⟨Z2033,(R Z5177 u86 86),Z2033,Z2033⟩,⟨(R u53 Z2820 53),Z6122,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3992 u78 78) u91 91),(R (R Z7167 u46 46) u47 47),(R u68 Z361 68)⟩,⟨(R Z1366 u31 31),(R Z4842 u78 78),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2197,(R (R Z5393 u45 45) u109 109),Z2197,Z2197⟩,⟨(R u121 Z2974 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4178 u86 86),(R (R Z7352 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),(R Z4928 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2433,(R (R Z5559 u45 45) u109 109),Z2433,Z2433⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6717,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z911 u86 86),Z4394,(R (R Z7530 u64 64) u128 128),(R Z911 u86 86)⟩,⟨(R Z1919 u109 109),(R Z5043 u79 79),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2672,(R (R Z5828 u45 45) u109 109),Z2672,Z2672⟩,⟨Z3540,Z6864,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R Z6874 u46 46),(R u1 Z7 1)⟩,⟨Z917,Z4414,(R (R (R Z7563 u46 46) u64 64) u128 128),Z917⟩,⟨Z1943,(R Z5049 u79 79),Z1943,Z1943⟩,⟨Z2678,(R (R Z5833 u45 45) u109 109),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z169 68),Z3783,(R (R Z7021 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u95 Z1164 95),(R (R (R Z4733 u78 78) u79 79) u86 86),(R Z7806 u116 116),(R u95 Z1164 95)⟩,⟨Z2045,(R Z5188 u86 86),Z2045,Z2045⟩,⟨(R u117 Z2835 117),Z6150,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4015 u78 78),Z7173,(R u68 Z372 68)⟩,⟨Z1403,(R Z4848 u78 78),Z1403,Z1403⟩,⟨(R Z2214 u47 47),Z5403,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2979 121),Z6425,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z602,(R Z4193 u91 91),(R (R Z7361 u64 64) u128 128),Z602⟩,⟨(R u1 Z1672 1),(R Z4934 u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z5564 u45 45) u109 109),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3258 u128 128),(R Z6728 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z6903,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z4546,Z7633,(R u4 Z978 4)⟩,⟨Z1965,(R Z5079 u86 86),Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z5864,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3826,Z7058,(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R (R Z4752 u78 78) u86 86),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u96 Z1216 96)⟩,⟨Z2068,Z5231,Z2068,Z2068⟩,⟨Z2895,(R (R Z6229 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),(R Z4042 u78 78),Z7204,(R u65 Z427 65)⟩,⟨Z1472,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1472,Z1472⟩,⟨Z2234,(R Z5448 u91 91),Z2234,Z2234⟩,⟨(R u121 Z3027 121),(R (R Z6492 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z664,(R Z4254 u91 91),(R Z7421 u116 116),Z664⟩,⟨Z1770,(R (R Z4960 u79 79) u91 91),Z1770,Z1770⟩,⟨Z2491,Z5676,Z2491,Z2491⟩,⟨Z3375,(R Z6761 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,Z6933,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4637 u45 45) u109 109),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),(R (R (R Z5107 u45 45) u86 86) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2751 117),Z6010,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3868,Z7083,(R (R Z275 u78 78) u86 86)⟩,⟨Z1299,(R Z4785 u78 78),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5290 u45 45) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),Z6298,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z512,(R Z4087 u79 79),(R (R Z7271 u64 64) u128 128),Z512⟩,⟨Z1509,(R Z4894 u78 78),Z1509,Z1509⟩,⟨(R Z2265 u42 42),(R (R (R Z5485 u45 45) u91 91) u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R (R Z3100 u116 116) u128 128),Z6602,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z762,(R Z4316 u91 91),Z7463,Z762⟩,⟨Z1815,(R Z4995 u79 79),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5704,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,(R (R Z6792 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3725,Z6964,(R u4 Z151 4)⟩,⟨Z1101,Z4682,(R Z7750 u46 46),Z1101⟩,⟨Z2021,(R (R (R Z5157 u45 45) u86 86) u109 109),Z2021,Z2021⟩,⟨(R u117 Z2784 117),Z6082,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,(R Z3915 u91 91),(R Z7133 u46 46),Z334⟩,⟨Z1331,(R (R Z4812 u78 78) u91 91),Z1331,Z1331⟩,⟨(R u106 Z2180 106),Z5338,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),Z6350,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4130 u86 86) u91 91),(R Z7304 u47 47),(R u4 Z561 4)⟩,⟨(R u95 Z1594 95),(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u106 Z2282 106),Z5530,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3183 u46 46),(R (R Z6686 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4358 u91 91),Z7495,(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R (R (R Z5030 u45 45) u79 79) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z5816,Z2639,Z2639⟩,⟨Z3498,(R (R Z6828 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z935,(R (R Z4483 u45 45) u109 109),(R (R Z7577 u64 64) u128 128),Z935⟩,⟨(R Z1948 u46 46),(R Z5054 u79 79),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2684,(R (R Z5837 u45 45) u109 109),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u95 Z1172 95),(R (R Z4737 u78 78) u79 79),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u95 Z1172 95)⟩,⟨Z2052,Z5206,Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4019 u45 45) u78 78) u109 109),(R Z7184 u46 46),(R u68 Z379 68)⟩,⟨(R Z1419 u32 32),(R Z4853 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2219,Z5409,Z2219,Z2219⟩,⟨Z2999,(R (R Z6446 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4206,(R Z7389 u47 47),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R Z4938 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z5573,Z2454,Z2454⟩,⟨Z3335,Z6734,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,Z6911,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4600,(R Z7650 u116 116),(R u4 Z986 4)⟩,⟨Z1969,(R Z5085 u86 86),Z1969,Z1969⟩,⟨(R u117 Z2738 117),Z5871,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,(R Z7066 u116 116),(R u65 Z219 65)⟩,⟨(R Z1231 u86 86),(R (R Z4757 u78 78) u86 86),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z1231 u86 86)⟩,⟨Z2073,(R (R Z5250 u45 45) u109 109),Z2073,Z2073⟩,⟨(R Z2908 u116 116),Z6236,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z436,(R (R Z4050 u79 79) u86 86),Z7220,Z436⟩,⟨(R u95 Z1476 95),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2238,(R Z5452 u91 91),Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z6510,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4270,(R Z7431 u47 47),(R Z677 u46 46)⟩,⟨Z1787,(R (R Z4965 u79 79) u91 91),Z1787,Z1787⟩,⟨(R Z2501 u128 128),(R (R Z5683 u45 45) u109 109),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3384,Z6769,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z6940,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4643 u45 45) u109 109),(R (R Z7696 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R Z2003 u47 47),(R Z5113 u86 86),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2755 53),(R Z6022 u116 116),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z281,Z3876,Z7096,Z281⟩,⟨Z1308,(R Z4793 u78 78),Z1308,Z1308⟩,⟨(R u106 Z2164 106),Z5312,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),Z6318,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4092 u45 45) u79 79) u109 109),(R (R Z7282 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1519,(R Z4898 u78 78),Z1519,Z1519⟩,⟨(R u106 Z2269 106),(R Z5492 u91 91),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3104 u116 116) u128 128),Z6634,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4326 u91 91),(R Z7475 u46 46),(R Z779 u32 32)⟩,⟨(R u4 Z1822 4),(R Z5000 u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,(R (R Z5728 u45 45) u109 109),Z2582,Z2582⟩,⟨Z3456,Z6800,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3730,Z6977,(R u4 Z157 4)⟩,⟨Z1135,Z4692,(R Z7759 u46 46),Z1135⟩,⟨Z2026,(R (R (R Z5167 u45 45) u86 86) u109 109),Z2026,Z2026⟩,⟨(R u53 Z2807 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3978 u78 78) u86 86),(R (R Z7151 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1338,(R Z4820 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2184 106),(R (R Z5365 u45 45) u109 109),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2948 57),Z6370,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4157 u45 45) u86 86) u109 109),(R (R Z7319 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4918 u79 79) u86 86),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2293,Z5538,Z2293,Z2293⟩,⟨(R Z3206 u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z869,(R Z4366 u91 91),Z7506,Z869⟩,⟨Z1871,(R (R (R Z5034 u45 45) u79 79) u109 109),Z1871,Z1871⟩,⟨(R Z2661 u116 116),(R (R Z5821 u45 45) u109 109),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3528,(R Z6835 u46 46),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,Z6885,(R u1 Z16 1)⟩,⟨(R Z964 u91 91),Z4498,(R (R Z7596 u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1952,(R Z5061 u86 86),Z1952,Z1952⟩,⟨Z2692,Z5848,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z180 1),Z3797,Z7037,(R u1 Z180 1)⟩,⟨Z1182,(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),(R (R Z7826 u64 64) u128 128),Z1182⟩,⟨Z2059,(R Z5216 u91 91),Z2059,Z2059⟩,⟨Z2859,Z6174,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),(R Z4027 u78 78),Z7190,(R u1 Z392 1)⟩,⟨(R u96 Z1433 96),(R Z4857 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2223,Z5417,Z2223,Z2223⟩,⟨(R u57 Z3003 57),Z6470,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4226,(R (R Z7395 u47 47) u116 116),(R (R Z651 u79 79) u109 109)⟩,⟨Z1735,(R Z4948 u79 79),Z1735,Z1735⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5584,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3351,Z6742,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6920,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z4622 u45 45) u109 109),(R (R Z7672 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1973,(R (R Z5090 u86 86) u91 91),Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z5962,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z242,Z3843,Z7071,Z242⟩,⟨(R u57 Z1248 57),(R (R Z4763 u78 78) u86 86),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u57 Z1248 57)⟩,⟨Z2079,Z5255,Z2079,Z2079⟩,⟨(R u57 Z2914 57),Z6270,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4061 u79 79) u91 91),(R (R Z7237 u64 64) u128 128),(R Z464 u42 42)⟩,⟨(R u95 Z1485 95),(R Z4885 u78 78),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2242,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2242,Z2242⟩,⟨Z3068,(R (R Z6532 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z716,Z4291,(R Z7441 u47 47),Z716⟩,⟨Z1796,(R (R (R Z4971 u45 45) u79 79) u109 109),Z1796,Z1796⟩,⟨(R Z2505 u128 128),Z5689,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3412,(R Z6777 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3686,(R (R Z6945 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,Z4649,(R Z7720 u47 47),Z1084⟩,⟨Z2008,(R Z5133 u86 86),Z2008,Z2008⟩,⟨(R u53 Z2759 53),Z6036,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z304,Z3880,Z7112,Z304⟩,⟨Z1313,(R (R Z4801 u78 78) u91 91),Z1313,Z1313⟩,⟨(R u106 Z2171 106),(R Z5325 u91 91),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2936 121),(R Z6334 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4106 u79 79),(R (R Z7290 u47 47) u116 116),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1527 96),(R Z4902 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2273,(R Z5506 u91 91),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6654,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4338 u45 45) u91 91) u109 109),(R (R Z7483 u46 46) u47 47),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),(R Z5007 u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2608 u116 116),Z5750,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3469,Z6808,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,(R Z6989 u47 47),(R u68 Z161 68)⟩,⟨(R Z1154 u31 31),Z4699,(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z1154 u31 31)⟩,⟨Z2030,(R (R (R Z5171 u45 45) u86 86) u109 109),Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6110,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3984 u78 78),(R Z7160 u47 47),(R u4 Z351 4)⟩,⟨Z1349,(R Z4825 u78 78),Z1349,Z1349⟩,⟨(R u106 Z2188 106),(R (R Z5390 u45 45) u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2955 57),(R Z6390 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4170 u86 86),(R (R Z7342 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),(R (R Z4922 u79 79) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u106 Z2391 106),Z5555,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z885,(R (R Z4390 u45 45) u109 109),Z7514,Z885⟩,⟨(R u117 Z1907 117),(R Z5040 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2668,(R (R Z5825 u45 45) u109 109),Z2668,Z2668⟩,⟨Z3536,(R (R Z6847 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z6891,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R (R Z4521 u45 45) u109 109),(R (R Z7627 u46 46) u47 47),(R Z969 u91 91)⟩,⟨Z1961,(R (R Z5073 u86 86) u91 91),Z1961,Z1961⟩,⟨(R u53 Z2725 53),Z5856,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3805,(R Z7050 u47 47),(R u65 Z202 65)⟩,⟨(R Z1206 u32 32),(R (R Z4747 u78 78) u79 79),(R (R (R Z7832 u64 64) u116 116) u128 128),(R Z1206 u32 32)⟩,⟨Z2064,Z5226,Z2064,Z2064⟩,⟨Z2878,Z6214,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4038 u78 78),(R Z7198 u46 46),(R u65 Z418 65)⟩,⟨Z1447,(R Z4871 u78 78),Z1447,Z1447⟩,⟨Z2228,(R Z5429 u91 91),Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R Z6486 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,Z4242,Z7400,Z657⟩,⟨(R u106 Z1749 106),(R (R Z4952 u79 79) u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2484,Z5660,Z2484,Z2484⟩,⟨Z3357,(R (R Z6747 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,(R Z6928 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4629 u45 45) u109 109),(R (R Z7682 u46 46) u47 47),(R u68 Z1010 68)⟩,⟨Z1977,(R (R Z5101 u86 86) u91 91),Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z5986,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z250,Z3859,(R Z7078 u46 46),Z250⟩,⟨(R u121 Z1279 121),(R (R Z4767 u78 78) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R (R Z5286 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R Z6286 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4066 u79 79),(R (R Z7247 u64 64) u128 128),(R u106 Z476 106)⟩,⟨Z1505,(R Z4889 u78 78),Z1505,Z1505⟩,⟨Z2259,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2259,Z2259⟩,⟨(R Z3075 u64 64),(R Z6556 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),Z4303,(R Z7449 u46 46),(R (R Z731 u31 31) u47 47)⟩,⟨Z1805,(R Z4977 u79 79),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5697,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,Z6783,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3696,Z6951,(R u4 Z147 4)⟩,⟨Z1093,Z4676,(R (R (R Z7729 u46 46) u64 64) u128 128),Z1093⟩,⟨Z2012,(R Z5137 u86 86),Z2012,Z2012⟩,⟨(R u53 Z2763 53),Z6044,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3884,(R Z7125 u47 47),(R Z329 u79 79)⟩,⟨Z1322,(R (R Z4806 u78 78) u91 91),Z1322,Z1322⟩,⟨(R u106 Z2176 106),(R (R Z5332 u45 45) u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2940 121),(R (R Z6345 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4118 u79 79),Z7296,(R u4 Z554 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R (R Z4906 u79 79) u86 86) u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2278,Z5525,Z2278,Z2278⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6670 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4350 u91 91),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5011 u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,(R (R Z5794 u45 45) u109 109),Z2613,Z2613⟩,⟨Z3489,Z6818,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R (R Z7000 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1158,Z4714,(R Z7800 u47 47),Z1158⟩,⟨Z2038,(R Z5179 u86 86),Z2038,Z2038⟩,⟨(R u53 Z2821 53),Z6126,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3994 u78 78),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1367 u31 31),(R Z4843 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2198,(R (R Z5394 u45 45) u109 109),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6399 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4182 u86 86),Z7356,(R u68 Z590 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z4929 u45 45) u79 79) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2435,(R (R Z5560 u45 45) u109 109),Z2435,Z2435⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z6718,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4398,(R (R Z7545 u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z1924,(R Z5044 u79 79),Z1924,Z1924⟩,⟨Z2673,(R (R Z5829 u45 45) u109 109),Z2673,Z2673⟩,⟨Z3542,(R Z6865 u46 46),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R (R Z6877 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z922,Z4418,(R (R (R Z7565 u47 47) u64 64) u128 128),Z922⟩,⟨(R Z1945 u46 46),(R Z5050 u79 79),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2679,(R (R Z5834 u45 45) u109 109),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z170 68),Z3784,(R (R Z7026 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1165,(R (R Z4734 u78 78) u79 79),(R (R Z7807 u64 64) u128 128),Z1165⟩,⟨Z2046,(R Z5192 u86 86),Z2046,Z2046⟩,⟨(R u117 Z2836 117),(R Z6154 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4016 u78 78),Z7176,(R u68 Z373 68)⟩,⟨Z1404,(R Z4850 u78 78),Z1404,Z1404⟩,⟨(R Z2215 u47 47),Z5404,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6426,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z611,(R Z4194 u91 91),(R (R Z7376 u64 64) u128 128),Z611⟩,⟨(R u65 Z1689 65),(R Z4935 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z5565 u45 45) u109 109),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3317,(R (R Z6730 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z6905,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R (R Z4589 u45 45) u109 109),Z7635,(R u4 Z980 4)⟩,⟨Z1966,(R (R (R Z5080 u45 45) u86 86) u109 109),Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z5866,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3827,Z7062,(R u65 Z213 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u96 Z1217 96)⟩,⟨Z2070,Z5232,Z2070,Z2070⟩,⟨Z2901,(R (R Z6230 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),(R Z4043 u78 78),Z7205,(R u65 Z428 65)⟩,⟨(R Z1473 u31 31),(R (R (R Z4878 u45 45) u78 78) u109 109),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2235,(R Z5449 u91 91),Z2235,Z2235⟩,⟨(R u121 Z3028 121),Z6493,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z666,Z4258,(R (R Z7422 u64 64) u128 128),Z666⟩,⟨Z1771,(R (R Z4961 u79 79) u91 91),Z1771,Z1771⟩,⟨Z2493,(R (R Z5680 u45 45) u109 109),Z2493,Z2493⟩,⟨Z3376,(R (R Z6763 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,Z6934,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4638 u45 45) u109 109),Z7689,(R u53 Z1038 53)⟩,⟨Z2000,(R Z5108 u86 86),Z2000,Z2000⟩,⟨(R u117 Z2752 117),(R Z6014 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3873,Z7085,(R Z277 u86 86)⟩,⟨Z1300,(R Z4787 u78 78),Z1300,Z1300⟩,⟨(R u121 Z2123 121),(R (R Z5291 u45 45) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6302,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z514,(R (R (R Z4089 u45 45) u79 79) u109 109),(R Z7275 u47 47),Z514⟩,⟨Z1510,(R Z4895 u78 78),Z1510,Z1510⟩,⟨(R Z2266 u42 42),(R (R (R Z5486 u45 45) u91 91) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3101 u128 128),(R Z6614 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z765,(R Z4321 u91 91),(R (R Z7467 u64 64) u128 128),Z765⟩,⟨Z1816,(R Z4996 u79 79),Z1816,Z1816⟩,⟨Z2560,Z5705,Z2560,Z2560⟩,⟨Z3427,Z6793,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,Z6965,(R u4 Z152 4)⟩,⟨Z1129,Z4683,(R (R Z7753 u64 64) u128 128),Z1129⟩,⟨Z2023,(R Z5163 u86 86),Z2023,Z2023⟩,⟨(R u117 Z2785 117),(R Z6086 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3963,(R Z7134 u47 47),(R u4 Z335 4)⟩,⟨Z1335,(R Z4815 u78 78),Z1335,Z1335⟩,⟨(R u106 Z2181 106),Z5339,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),Z6354,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4132 u86 86) u91 91),(R (R Z7306 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R (R Z4914 u79 79) u86 86),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨(R u106 Z2284 106),Z5531,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3203,(R (R Z6688 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z851 65),(R Z4360 u91 91),(R (R Z7500 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R (R (R Z5031 u45 45) u79 79) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,(R (R Z5817 u45 45) u109 109),Z2658,Z2658⟩,⟨Z3501,Z6829,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R (R (R Z6882 u47 47) u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z938,Z4489,Z7578,Z938⟩,⟨(R Z1949 u46 46),(R Z5055 u79 79),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2689,Z5838,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z174 68),Z3792,(R (R Z7034 u47 47) u116 116),(R u68 Z174 68)⟩,⟨(R u95 Z1173 95),(R (R Z4739 u78 78) u79 79),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u95 Z1173 95)⟩,⟨Z2055,(R Z5210 u91 91),Z2055,Z2055⟩,⟨(R u117 Z2846 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z384,(R Z4023 u78 78),(R Z7185 u47 47),Z384⟩,⟨(R Z1420 u32 32),(R Z4854 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2220,Z5412,Z2220,Z2220⟩,⟨(R u57 Z3000 57),(R (R Z6447 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4210,(R (R Z7391 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1706,(R Z4941 u79 79),Z1706,Z1706⟩,⟨Z2472,Z5574,Z2472,Z2472⟩,⟨Z3337,Z6736,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R Z6913 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4604,(R (R Z7651 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1970,(R Z5086 u86 86),Z1970,Z1970⟩,⟨(R u117 Z2739 117),Z5872,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z225,Z3833,(R (R Z7067 u64 64) u128 128),Z225⟩,⟨Z1235,(R (R Z4759 u78 78) u86 86),(R (R (R Z7847 u47 47) u64 64) u128 128),Z1235⟩,⟨Z2076,Z5252,Z2076,Z2076⟩,⟨(R Z2909 u128 128),Z6250,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z440,(R (R Z4052 u79 79) u86 86),(R Z7225 u116 116),Z440⟩,⟨Z1479,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1479,Z1479⟩,⟨Z2239,(R (R (R Z5456 u45 45) u91 91) u109 109),Z2239,Z2239⟩,⟨(R Z3050 u91 91),Z6514,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z706,(R (R Z4281 u45 45) u109 109),(R (R Z7433 u64 64) u128 128),Z706⟩,⟨Z1788,(R Z4967 u79 79),Z1788,Z1788⟩,⟨Z2502,(R (R Z5684 u45 45) u109 109),Z2502,Z2502⟩,⟨Z3385,Z6773,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3680,Z6941,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4645 u45 45) u109 109),(R Z7715 u47 47),(R u117 Z1069 117)⟩,⟨Z2004,(R Z5114 u86 86),Z2004,Z2004⟩,⟨(R u53 Z2756 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z301,Z3877,(R (R Z7106 u64 64) u128 128),Z301⟩,⟨Z1310,(R Z4795 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2166 106),(R Z5313 u91 91),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2933 121),Z6322,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4100 u79 79),(R (R Z7286 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1520,(R Z4899 u78 78),Z1520,Z1520⟩,⟨(R u106 Z2270 106),(R Z5496 u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6642 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z780,(R Z4328 u91 91),(R Z7476 u47 47),Z780⟩,⟨(R u4 Z1825 4),(R Z5001 u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,(R (R Z5729 u45 45) u109 109),Z2585,Z2585⟩,⟨Z3460,(R Z6802 u46 46),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3732,(R Z6979 u47 47),(R u4 Z158 4)⟩,⟨Z1141,Z4694,(R (R Z7762 u64 64) u128 128),Z1141⟩,⟨Z2027,(R (R (R Z5168 u45 45) u86 86) u109 109),Z2027,Z2027⟩,⟨(R u53 Z2808 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3979 u78 78) u86 86),(R Z7155 u47 47),(R u4 Z345 4)⟩,⟨Z1339,(R Z4822 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2185 106),Z5371,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2950 57),Z6374,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z7330 u116 116),(R u68 Z577 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z4919 u79 79) u86 86),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u106 Z2385 106),Z5539,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3207 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z875,Z4374,(R Z7510 u116 116),Z875⟩,⟨(R u53 Z1874 53),(R (R (R Z5035 u45 45) u79 79) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2662 u116 116),(R (R Z5822 u45 45) u109 109),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3530,(R (R Z6838 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,Z6886,(R u1 Z17 1)⟩,⟨Z966,Z4502,(R Z7615 u47 47),Z966⟩,⟨Z1954,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1954,Z1954⟩,⟨(R u53 Z2721 53),Z5849,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3799,Z7038,(R u1 Z181 1)⟩,⟨Z1186,(R (R Z4744 u78 78) u79 79),(R (R Z7827 u46 46) u47 47),Z1186⟩,⟨Z2060,(R Z5220 u91 91),Z2060,Z2060⟩,⟨Z2865,Z6176,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z395 1),(R Z4028 u78 78),Z7191,(R u1 Z395 1)⟩,⟨(R u96 Z1438 96),(R Z4858 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2224,(R Z5419 u91 91),Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z6471,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,Z4230,(R (R (R Z7396 u47 47) u64 64) u128 128),Z653⟩,⟨(R Z1736 u42 42),(R Z4949 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5586,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3352,(R Z6744 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6921,Z35⟩,⟨(R u68 Z1002 68),(R (R Z4625 u45 45) u109 109),(R Z7674 u46 46),(R u68 Z1002 68)⟩,⟨Z1974,(R (R Z5091 u86 86) u91 91),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z5966,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z243,Z3847,Z7072,Z243⟩,⟨(R u121 Z1268 121),(R (R Z4764 u78 78) u86 86),(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),(R u121 Z1268 121)⟩,⟨Z2080,Z5257,Z2080,Z2080⟩,⟨(R u57 Z2916 57),Z6274,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4062 u79 79) u91 91),Z7238,(R Z466 u42 42)⟩,⟨(R u95 Z1487 95),(R Z4886 u78 78),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2247,(R Z5475 u91 91),Z2247,Z2247⟩,⟨Z3072,Z6542,Z3072,Z3072⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z4294,(R (R Z7443 u64 64) u128 128),(R (R Z728 u31 31) u47 47)⟩,⟨Z1797,(R Z4973 u79 79),Z1797,Z1797⟩,⟨(R Z2506 u128 128),Z5693,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3413,(R (R Z6778 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3689,Z6946,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4657,(R (R Z7722 u64 64) u128 128),Z1087⟩,⟨Z2009,(R Z5134 u86 86),Z2009,Z2009⟩,⟨(R u53 Z2760 53),Z6038,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z317,Z3881,(R Z7115 u47 47),Z317⟩,⟨Z1315,(R (R Z4802 u78 78) u91 91),Z1315,Z1315⟩,⟨(R u106 Z2173 106),(R Z5326 u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2937 121),(R Z6338 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R Z4112 u79 79),(R (R (R Z7291 u47 47) u64 64) u128 128),Z546⟩,⟨(R u96 Z1530 96),(R Z4903 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2274,(R Z5508 u91 91),Z2274,Z2274⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6658 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4344 u91 91),(R (R Z7484 u46 46) u116 116),(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),(R Z5008 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2609 u116 116),(R (R Z5790 u45 45) u109 109),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3470,Z6812,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,(R Z6990 u116 116),(R u68 Z162 68)⟩,⟨(R Z1155 u31 31),Z4702,(R (R Z7766 u47 47) u116 116),(R Z1155 u31 31)⟩,⟨Z2031,(R Z5174 u86 86),Z2031,Z2031⟩,⟨(R u53 Z2818 53),Z6114,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3986 u78 78),(R (R Z7162 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1363 u31 31),(R Z4838 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2189,(R (R Z5391 u45 45) u109 109),Z2189,Z2189⟩,⟨(R Z2972 u42 42),(R Z6394 u116 116),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4172 u86 86),(R Z7349 u46 46),(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),(R Z4923 u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5556,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z6710 u64 64) u116 116) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z887,(R (R Z4392 u45 45) u109 109),(R (R Z7521 u64 64) u128 128),Z887⟩,⟨(R u117 Z1909 117),(R Z5041 u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,(R (R Z5826 u45 45) u109 109),Z2670,Z2670⟩,⟨Z3538,(R (R Z6862 u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,Z6895,(R u65 Z22 65)⟩,⟨Z970,(R (R Z4522 u45 45) u109 109),(R (R (R Z7629 u46 46) u64 64) u128 128),Z970⟩,⟨Z1962,(R Z5074 u86 86),Z1962,Z1962⟩,⟨(R u53 Z2726 53),Z5858,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3806,(R (R Z7052 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R (R Z4748 u78 78) u79 79),(R Z7835 u116 116),(R Z1207 u32 32)⟩,⟨Z2065,(R (R Z5227 u45 45) u109 109),Z2065,Z2065⟩,⟨(R Z2880 u64 64),(R Z6218 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4039 u78 78),(R Z7199 u47 47),(R u65 Z421 65)⟩,⟨(R Z1469 u31 31),(R Z4873 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2230,(R Z5430 u91 91),Z2230,Z2230⟩,⟨(R u57 Z3014 57),(R (R Z6489 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z658,Z4246,Z7401,Z658⟩,⟨(R u106 Z1755 106),(R (R Z4954 u79 79) u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2485,Z5662,Z2485,Z2485⟩,⟨Z3359,Z6749,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,(R Z6930 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4633 u45 45) u109 109),(R (R Z7683 u46 46) u116 116),(R u68 Z1013 68)⟩,⟨Z1981,(R Z5103 u86 86),Z1981,Z1981⟩,⟨(R u117 Z2748 117),Z5990,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,Z3860,(R Z7079 u47 47),Z251⟩,⟨(R u121 Z1280 121),(R (R (R Z4776 u45 45) u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),(R (R Z5287 u45 45) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4067 u79 79),(R Z7253 u46 46),(R u106 Z482 106)⟩,⟨Z1506,(R Z4890 u78 78),Z1506,Z1506⟩,⟨Z2261,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2261,Z2261⟩,⟨Z3088,(R Z6562 u116 116),Z3088,Z3088⟩⟩,⟨⟨Z758,Z4306,(R Z7450 u47 47),Z758⟩,⟨Z1808,(R Z4978 u79 79),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5698,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,Z6787,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3718,Z6952,(R u4 Z148 4)⟩,⟨Z1096,Z4678,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1096⟩,⟨Z2013,(R (R (R Z5140 u45 45) u86 86) u109 109),Z2013,Z2013⟩,⟨(R u117 Z2780 117),Z6054,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z330,Z3885,(R (R Z7127 u64 64) u128 128),Z330⟩,⟨Z1325,(R (R Z4809 u78 78) u91 91),Z1325,Z1325⟩,⟨(R u106 Z2177 106),Z5333,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2941 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4122 u86 86),Z7297,(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R Z4907 u79 79) u86 86),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u106 Z2279 106),Z5526,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3180 u64 64),(R Z6674 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4352 u91 91),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R (R (R Z5021 u45 45) u79 79) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,(R (R Z5795 u45 45) u109 109),Z2623,Z2623⟩,⟨Z3491,Z6823,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,Z7010,(R u68 Z166 68)⟩,⟨(R u95 Z1160 95),Z4718,(R (R Z7802 u64 64) u128 128),(R u95 Z1160 95)⟩,⟨Z2039,(R Z5183 u86 86),Z2039,Z2039⟩,⟨(R u53 Z2822 53),Z6130,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4002 u78 78),(R (R Z7170 u47 47) u116 116),(R u68 Z366 68)⟩,⟨Z1394,(R Z4845 u78 78),Z1394,Z1394⟩,⟨Z2204,(R (R Z5395 u45 45) u109 109),Z2204,Z2204⟩,⟨(R u121 Z2976 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4186 u86 86),Z7357,(R u68 Z592 68)⟩,⟨Z1659,(R Z4930 u79 79),Z1659,Z1659⟩,⟨Z2444,(R (R Z5561 u45 45) u109 109),Z2444,Z2444⟩,⟨(R (R Z3237 u31 31) u47 47),Z6719,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z914,Z4402,(R Z7554 u47 47),Z914⟩,⟨Z1925,(R Z5046 u79 79),Z1925,Z1925⟩,⟨Z2674,(R (R Z5830 u45 45) u109 109),Z2674,Z2674⟩,⟨Z3543,(R (R Z6868 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37072 ok37072)
