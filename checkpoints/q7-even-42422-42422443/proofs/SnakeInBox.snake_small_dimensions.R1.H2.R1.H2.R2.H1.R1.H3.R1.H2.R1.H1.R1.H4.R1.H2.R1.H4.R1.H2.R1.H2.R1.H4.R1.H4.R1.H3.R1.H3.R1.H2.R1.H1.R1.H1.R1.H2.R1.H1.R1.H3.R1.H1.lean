import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36038 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473717) (lf 8191102048734865047574) (lf 90119)) (node (lf 8486322024707362447494) (lf 16912449541) (lf 1153040265150922822) (lf 8486322024707362447494)) (node (lf 56630687948871) (lf 9298140897932261146678) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129196200) (lf 140754334498910) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7379454317793767374980) (lf 3277151) (lf 7969849208440028119066) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 125351842578439) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510206993) (lf 15033303136) (lf 6510206993) (lf 6510206993)) (node (lf 958515) (lf 828740400520003598) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 139647037456389) (lf 140748226527264) (lf 14161240211)) (node (lf 134702591025317) (lf 1008926169741606942) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610245001371) (lf 138546787516502) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303956299961) (lf 1044913185855340558) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 17044242358287) (lf 98965107114036) (lf 972874282710007856) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 1008901980485697582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 1022407286104293408) (lf 843875) (lf 843875)) (node (lf 141304291852512) (lf 1044931877552914452) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 1204363) (lf 3506491) (lf 828744800982728726) (lf 1204363)) (node (lf 15637749927) (lf 1135019265209892940) (lf 15637749927) (lf 15637749927)) (node (lf 729161) (lf 918836583800078394) (lf 729161) (lf 729161)) (node (lf 1941731) (lf 1044912086343385100) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 3228009) (lf 8560027928508030550048) (lf 1155085)) (node (lf 8781442908838841073806) (lf 1144052852877934716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 138555109113976) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 8191029986742780477454) (lf 2056403) (lf 2056403))) (node (node (lf 100065759912070) (lf 138547391594526) (lf 882795693092667428) (lf 100065759912070)) (node (lf 93696104730988573316399126) (lf 783720898934194220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034719) (lf 1135033558256975974) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445854497302006923448) (lf 999877188910809102) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10625756950164884619280) (lf 100064484524086) (lf 8560172056890246201400) (lf 10625756950164884619280)) (node (lf 68723570810925) (lf 837768491972378676) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 1022418281489170468) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 1044939574134423572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3375437) (lf 1153025968278323222) (lf 188423)) (node (lf 12550791339) (lf 138547525812302) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 125358016593996) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 7969741114352389636108) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370651179753903570950) (lf 3359091) (lf 1153018272367902752) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 102259816349726) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 9150621000632472748108) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 7305631307199385174030) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 94565516541959) (lf 140748628918310) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 139649520484396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364353055) (lf 124805307432980) (lf 69825364353055) (lf 69825364353055)) (node (lf 114852565098911132447113276) (lf 720660604922314772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894341157) (lf 13690830855) (lf 140750642249788) (lf 55528894341157)) (node (lf 105015911309487) (lf 8486421107193269551156) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 999895880944042032) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211543) (lf 140753058463764) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3211609) (lf 6789122479731647971354) (lf 598057)) (node (lf 95119232770189) (lf 139647037456470) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 15033172054) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211023) (lf 8191237151226128269324) (lf 7584211023) (lf 7584211023))) (node (node (lf 270353) (lf 3416479) (lf 855771896305139744) (lf 270353)) (node (lf 12550824099) (lf 1008918473160097822) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 1026943867054456910) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 7231916388498450808846) (lf 7986798647) (lf 7986798647))) (node (node (lf 10738679948) (lf 837768495663366196) (lf 828759094633889840) (lf 10738679948)) (node (lf 101717107974313) (lf 7527091332868290822190) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321753) (lf 82470016352278) (lf 6510321753) (lf 6510321753)) (node (lf 141304358756543) (lf 90166127788052) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412526040113757855876) (lf 15033491552) (lf 8191327250706466537534) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 12214452278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 124807857881148) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211559) (lf 7231844335302459260950) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3473719) (lf 792716001816215574) (lf 286731)) (node (lf 3288670247) (lf 17046683653) (lf 1153049061244076102) (lf 3288670247)) (node (lf 1035937878814244998) (lf 1144014369366868022) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007725) (lf 6493893502061884063756) (lf 1007725) (lf 1007725))) (node (node (lf 2885787659) (lf 3375461) (lf 1153030366593335322) (lf 2885787659)) (node (lf 105015240155307) (lf 1144039658604183652) (lf 105015240155307) (lf 105015240155307)) (node (lf 7583932433) (lf 126459138850916) (lf 7583932433) (lf 7583932433)) (node (lf 811091) (lf 999877188910219278) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 1089566) (lf 6789194542823244169252) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 1026943867054456862) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020317460381850) (lf 9298167939321234718810) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956283577) (lf 855762000700489742) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 52228882915343) (lf 1135006071204577332) (lf 999895880608481328) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 1135002771931119662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 828750299010629664) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 882806686598234132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3309887) (lf 855766396733718550) (lf 1597587)) (node (lf 12416589993) (lf 119855693643854) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1026922976333381690) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 7010438364923710062604) (lf 1958115) (lf 1958115))) (node (node (lf 9887797121270329483268) (lf 3359083) (lf 7231871362397781671968) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1008900880973791262) (lf 1450033) (lf 1450033)) (node (lf 134154915823812) (lf 1026932871938031692) (lf 134154915823812) (lf 134154915823812)) (node (lf 1728691) (lf 6789095451536813932558) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 810742499852582956) (lf 140748494962724) (lf 2214797335)) (node (lf 105015777091751) (lf 7527091331768779194412) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 1022405085738827788) (lf 69825498701903) (lf 69825498701903)) (node (lf 1007707) (lf 1153049057485979662) (lf 1007707) (lf 1007707))) (node (node (lf 123156108083344) (lf 12483338298) (lf 8191327247407931654200) (lf 123156108083344)) (node (lf 1564735) (lf 12080300084) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 124805576359972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 140750642249748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3490127) (lf 8191246163922941165590) (lf 1237127)) (node (lf 6862972516324592599178) (lf 123154228576342) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996941) (lf 138552156323916) (lf 5167996941) (lf 5167996941)) (node (lf 8389500973) (lf 7969786150348663422988) (lf 8389500973) (lf 8389500973))) (node (node (lf 79174434898054) (lf 3506547) (lf 7305739403486046912544) (lf 79174434898054)) (node (lf 1466419) (lf 639006) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 9298276018015710412876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007269) (lf 1153009475066789902) (lf 2007269) (lf 2007269))) (node (node (lf 50029859659795) (lf 11677319173) (lf 1153025969352065062) (lf 50029859659795)) (node (lf 9076653869361651826838) (lf 94563771990060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034212570) (lf 124806918242324) (lf 15034212570) (lf 15034212570)) (node (lf 139105000128748) (lf 747685501624123412) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88255274414894044227608580) (lf 1105998) (lf 118753430536252) (lf 88255274414894044227608580)) (node (lf 105015844192430) (lf 98961818501172) (lf 105015844192430) (lf 105015844192430)) (node (lf 8781695141208057757862) (lf 140749300523056) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162395) (lf 7305604289999667413014) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3342681) (lf 720660608948895770) (lf 1384583)) (node (lf 130303739076749) (lf 1026940570868416602) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214671) (lf 16643981398) (lf 5302214671) (lf 5302214671)) (node (lf 7449927727) (lf 1153030365653811212) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 3539325) (lf 7305793446681575456800) (lf 11879456911)) (node (lf 33538930286643) (lf 123151745400862) (lf 33538930286643) (lf 33538930286643)) (node (lf 136904298930329) (lf 1135032458745249870) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130743) (lf 8191147080333092323342) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261708) (lf 918833288956182580) (lf 855780690384879664) (lf 1261708)) (node (lf 136901614280873) (lf 11677646894) (lf 136901614280873) (lf 136901614280873)) (node (lf 12986944728738600517664) (lf 999881587292880918) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445881521099734106302) (lf 855775192826560532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811084653856798556166) (lf 15301927012) (lf 140750239793214) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 125356540198966) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751456828358694338600) (lf 127550328954940) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375405) (lf 8191075027137100775446) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 792716003963699222) (lf 1138821)) (node (lf 3825541157) (lf 112159246368844) (lf 1153043564893814872) (lf 3825541157)) (node (lf 1646665) (lf 119859250413626) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 1152999579327774732) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3539301) (lf 1153043560733065242) (lf 10403029131)) (node (lf 105015240155279) (lf 126452897808486) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716463577138528272) (lf 139653278580836) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2023669) (lf 5903633721598635327502) (lf 2023669) (lf 2023669))) (node (node (lf 30238650327059) (lf 9060401182) (lf 1153018272636338212) (lf 30238650327059)) (node (lf 34638441930791) (lf 1035953265466703902) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725718605901) (lf 1144034160576168026) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185305) (lf 1153029266276384782) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 52231030431767) (lf 100064484245558) (lf 1153049059767681072) (lf 52231030431767)) (node (lf 1126004372998078634) (lf 8486511175887282241582) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731139018789) (lf 1022421579755667488) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 104457765879828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3227973) (lf 999881586957058070) (lf 172037)) (node (lf 3154485291) (lf 125353251864654) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 981886980865081402) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1153003977374351372) (lf 1859755) (lf 1859755))) (node (node (lf 112711552835723) (lf 3506539) (lf 6789194540624220913696) (lf 112711552835723)) (node (lf 62125695672361) (lf 95665028186142) (lf 62125695672361) (lf 62125695672361)) (node (lf 16376283332) (lf 1135019264605601868) (lf 16376283332) (lf 16376283332)) (node (lf 8121131109) (lf 8191048001141289992206) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 11543830572) (lf 7969786164642314584102) (lf 3825410069)) (node (lf 135802102669479) (lf 11543429164) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 720654012348891150) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056411) (lf 828744798566531092) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 102263507501114) (lf 1044936275599786040) (lf 11476967587)) (node (lf 34638576082975) (lf 126455917625396) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892455) (lf 91266109374502) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 140750776483860) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335879) (lf 3260753) (lf 8560262110191096102934) (lf 335879)) (node (lf 26941055082509) (lf 126452897726550) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241755205) (lf 15033172046) (lf 6241755205) (lf 6241755205)) (node (lf 15906676909) (lf 7010591487311040937996) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 3408249) (lf 8560118000500578123808) (lf 1140973581)) (node (lf 3959873587) (lf 15301640222) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 7516897358) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523817079) (lf 7010510423617259749390) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404369013426299748362) (lf 95666571952174) (lf 8560262118987189125158) (lf 10404369013426299748362)) (node (lf 66524279136297) (lf 1035922479140945964) (lf 66524279136297) (lf 66524279136297)) (node (lf 17047478490) (lf 15234465812) (lf 17047478490) (lf 17047478490)) (node (lf 14093884496544902398014) (lf 882793492458504212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413531813) (lf 1106006) (lf 122052099670076) (lf 99517413531813)) (node (lf 139650796011694) (lf 1008905279020646452) (lf 139650796011694) (lf 139650796011694)) (node (lf 62129454243941) (lf 855785090914435128) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 8559982887014198624278) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3473755) (lf 792718200839471130) (lf 1384581)) (node (lf 1062946280693907596) (lf 1135026961791287386) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232104501263) (lf 125358956118106) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718439) (lf 1044912086343974924) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 3441023) (lf 8560181050895361425440) (lf 1204243)) (node (lf 33538930286629) (lf 136347495546910) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232909905947) (lf 139646433361998) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144050661371723958) (lf 7010591488410552565774) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 34636831121435) (lf 981883683739484212) (lf 8191210149419573297200) (lf 34636831121435)) (node (lf 1116994424628740248) (lf 126455514972206) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 141302345441441) (lf 1022405086678351898) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304359002361) (lf 828759092217905172) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 127005875314855) (lf 917509) (lf 1153030369411907652) (lf 127005875314855)) (node (lf 13758963909) (lf 138550679928886) (lf 13758963909) (lf 13758963909)) (node (lf 128108608659625) (lf 1022435875957178438) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359023) (lf 6789140491931134230550) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 7010591492808599076886) (lf 1138823)) (node (lf 7046897705) (lf 1026932874152804428) (lf 140753058463836) (lf 7046897705)) (node (lf 7047028807) (lf 12483166266) (lf 7047028807) (lf 7047028807)) (node (lf 1007659) (lf 792710503452540940) (lf 1007659) (lf 1007659))) (node (node (lf 11476787339) (lf 3457383) (lf 6789140497428692369440) (lf 11476787339)) (node (lf 105015105872015) (lf 139646433361927) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151171) (lf 139653412798566) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 675618013457858574) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 126452897726494) (lf 1044925280483246116) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855654) (lf 1117019159478976542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 1135030259722092640) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360920) (lf 8560181040999756775438) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1297054836638023696) (lf 981884783251111990) (lf 7969849224932702535736) (lf 1297054836638023696)) (node (lf 9224227823600260169882) (lf 1135002771931398190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 1022439171941974048) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 127550328635412) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3162439) (lf 7969849206241004863510) (lf 1351813)) (node (lf 11611234467) (lf 8926396494) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 13690847308) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 7231862344203410636812) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 7969786161343779700768) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 98963563118622) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 9298167931624653324364) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 6493974567954688507918) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 94566926172204) (lf 7010591501604692099110) (lf 5973155865)) (node (lf 100617327796375) (lf 126455380754476) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 140752723230734) (lf 69825364451359) (lf 69825364451359)) (node (lf 14020088513050675347548) (lf 82469546278932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013887651) (lf 102263641997370) (lf 1153049060304551992) (lf 12013887651)) (node (lf 69823216672815) (lf 139650057355316) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563297027211302) (lf 1022418282294476848) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 127550328897556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335889) (lf 3424599) (lf 140747555438614) (lf 335889)) (node (lf 90673421184014633310388236) (lf 136348502523990) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939107644646129676) (lf 16643981390) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 1044912086343712780) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2214731789) (lf 3187075) (lf 999887084515196960) (lf 2214731789)) (node (lf 12148170899) (lf 16912449566) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495359512) (lf 1026940568519524430) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 1153012773601722382) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 1026916381612605486) (lf 1153043561538371622) (lf 14698111115)) (node (lf 11511025036863824265240) (lf 1035922479812231212) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690051105) (lf 17181728788) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358953183) (lf 140748226035732) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 6641602578041397330052) (lf 14630838362) (lf 140752387293244) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 9298167918430513791028) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 1044959920468590648) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 6493974572352735019030) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646737) (lf 3195229) (lf 828747000005984282) (lf 1646737)) (node (lf 34637904994347) (lf 123154228707424) (lf 34637904994347) (lf 34637904994347)) (node (lf 7583948877) (lf 138553095848026) (lf 7583948877) (lf 7583948877)) (node (lf 13577312605488510992432) (lf 1153049057351761932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 98965106622469) (lf 8560262115688654241824) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 123151745466398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608357357895706) (lf 1135026961187029078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164312) (lf 8560117990604973473806) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52229017165847) (lf 1008905281637974068) (lf 1153029268558086192) (lf 52229017165847)) (node (lf 1531963) (lf 139649654702126) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 124804905009178) (lf 140752589668512) (lf 140752589668512)) (node (lf 1157564759124410592) (lf 891809487940616212) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 127005875364007) (lf 16643981317) (lf 1153043563551637572) (lf 127005875364007)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 999917871176597592) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244337) (lf 7010510428015306260502) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 8560036930209727168534) (lf 155655)) (node (lf 8486322024707295297670) (lf 16912523388) (lf 999907975236386886) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 8412724203990356328502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020815994978472) (lf 140753059471464) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1138699) (lf 3318163) (lf 8191210137324945391642) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 125353386180708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583948817) (lf 136354475212896) (lf 7583948817) (lf 7583948817)) (node (lf 974947) (lf 78069352267790) (lf 974947) (lf 974947))) (node (node (lf 945853788618670227) (lf 95666571690014) (lf 8560289137286418513952) (lf 945853788618670227)) (node (lf 101167217918116) (lf 119854284357662) (lf 101167217918116) (lf 101167217918116)) (node (lf 1126021967331868874) (lf 139646433362006) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905775456473) (lf 140747018305550) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696870935) (lf 1116991672560844852) (lf 8191327243009885143088) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 1026916379263615022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811075) (lf 1022408385615937568) (lf 811075) (lf 811075)) (node (lf 141304157634784) (lf 140749299908628) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1335435) (lf 3522875) (lf 8191183113528157863958) (lf 1335435)) (node (lf 11879653541) (lf 1144026464598868044) (lf 11879653541) (lf 11879653541)) (node (lf 860233) (lf 8265060181606887161914) (lf 860233) (lf 860233)) (node (lf 2056429) (lf 140746883760140) (lf 2056429) (lf 2056429))) (node (node (lf 9887652990688889487364) (lf 3260777) (lf 1153011675298037792) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 11543085086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 139654620758136) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 8559964868217642598414) (lf 2056371) (lf 2056371))) (node (node (lf 100065692762246) (lf 138547525812254) (lf 1153029267752779812) (lf 100065692762246)) (node (lf 105015777091763) (lf 98967589650476) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690001999) (lf 16845135932) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445854496202495295672) (lf 140747018567694) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1297089471455625232) (lf 1135007170581987382) (lf 7969885253729721565240) (lf 1297089471455625232)) (node (lf 1423171021246464044) (lf 837768494254080052) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 128108474179749) (lf 90166597746724) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 140750239547412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3457357) (lf 8191237156723686408214) (lf 319495)) (node (lf 11745452171) (lf 139646903238734) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 126457528238156) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 8560036924712169029644) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 828750296393383968) (lf 81605370723237347941498886)) (node (lf 97318457409680) (lf 1008908577555300382) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 9298194953222417596492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 720654011879129102) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563942553) (lf 94567060602924) (lf 7305766428382346068006) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 8043699245025388494892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664121374) (lf 124805575901204) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153060609606975724) (lf 1044919782924828692) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88253503491431971867082756) (lf 13691314252) (lf 972886377069330492) (lf 88253503491431971867082756)) (node (lf 140200551866551) (lf 9150503893848021368884) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805189808295) (lf 1044959919931719728) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227927) (lf 5903651740395191353366) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 7010483408616565243930) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1008926172224684122) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131049612) (lf 15301640278) (lf 129756131049612) (lf 129756131049612)) (node (lf 7584210991) (lf 1153029266142167052) (lf 7584210991) (lf 7584210991))) (node (node (lf 401425) (lf 3441021) (lf 8191210140623480274976) (lf 401425)) (node (lf 12550824083) (lf 1135019264605519902) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 123152819290190) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 7305703364793423233038) (lf 7986667575) (lf 7986667575))) (node (node (lf 10738679948) (lf 12080021509) (lf 8191183127821809025072) (lf 10738679948)) (node (lf 101717107974297) (lf 102266258800686) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555800609) (lf 124804636573718) (lf 53332555800609) (lf 53332555800609)) (node (lf 140204310257855) (lf 1044925280483049492) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1368103) (lf 15301640197) (lf 8560262132181328658494) (lf 1368103)) (node (lf 1613893) (lf 12214517814) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 118753900298300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 7305631311597431685142) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 7010555464011580047382) (lf 548875)) (node (lf 3825541159) (lf 17046741118) (lf 999917870841036888) (lf 3825541159)) (node (lf 1035937878814244998) (lf 112162668904506) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893003) (lf 6789041407241773760524) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 3391845) (lf 8191327230915257237530) (lf 5033271307)) (node (lf 105015240155303) (lf 1144039658738401380) (lf 105015240155303) (lf 105015240155303)) (node (lf 7584096329) (lf 15301738596) (lf 7584096329) (lf 7584096329)) (node (lf 811059) (lf 1044913185855012878) (lf 811059) (lf 811059))) (node (node (lf 1243022085866012676) (lf 1105950) (lf 792723698397610020) (lf 1243022085866012676)) (node (lf 134152566751396) (lf 1035951066443415582) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956382669815962) (lf 9371954915616207143002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 8191210130727875624974) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52231030431771) (lf 12214902838) (lf 1044931877553274928) (lf 52231030431771)) (node (lf 105015911276715) (lf 95665028513838) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859779) (lf 1022418281220735008) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 101161244229652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3350935) (lf 882787994900594710) (lf 1597603)) (node (lf 15637815465) (lf 119855827861582) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 102262098214970) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 7969669056758351577100) (lf 1958091) (lf 1958091))) (node (node (lf 9731940491) (lf 3391851) (lf 7305658338692754096160) (lf 9731940491)) (node (lf 62125695688749) (lf 94565516541982) (lf 62125695688749) (lf 62125695688749)) (node (lf 14497235140) (lf 112157702864972) (lf 14497235140) (lf 14497235140)) (node (lf 9224480056518695862450) (lf 7010456380421731205134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410071) (lf 11543085061) (lf 1153043561404153892) (lf 3825410071)) (node (lf 105015777091735) (lf 102266124582956) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332689936415) (lf 76972458213388) (lf 53332689936415) (lf 53332689936415)) (node (lf 1007675) (lf 720658405899026452) (lf 1007675) (lf 1007675))) (node (node (lf 1335331) (lf 12482723847) (lf 8560262128882793775160) (lf 1335331)) (node (lf 34638576148527) (lf 119858847760436) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162383) (lf 108857825738772) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3178833) (lf 8560181045397803286550) (lf 1368199)) (node (lf 1417261) (lf 123154362794070) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 139651667968076) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 792710506405560332) (lf 7315497005) (lf 7315497005))) (node (node (lf 95667176464518) (lf 3539315) (lf 7969822190140798730272) (lf 95667176464518)) (node (lf 3691421747) (lf 704542) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 119852807929934) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 6493992582353198022670) (lf 16443547829) (lf 16443547829))) (node (node (lf 50029859659787) (lf 11678031918) (lf 8191246172719034187814) (lf 50029859659787)) (node (lf 9076653868811560468630) (lf 981879282807193644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139653010940122) (lf 6644269076) (lf 139653010940122) (lf 139653010940122)) (node (lf 2089087) (lf 792721498568917012) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499043) (lf 704517) (lf 999917870841004092) (lf 99517413499043)) (node (lf 1144019321196298414) (lf 981883680853704756) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9076843046387410583718) (lf 140754334122032) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490079) (lf 7969687076654419230742) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646727) (lf 3359067) (lf 8191075029336124031002) (lf 1646727)) (node (lf 792728653582860428) (lf 119855693824090) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 16912449622) (lf 6375989319) (lf 6375989319)) (node (lf 8523735119) (lf 8560262104693537964044) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 3359103) (lf 8560172043696106668064) (lf 10805715085)) (node (lf 31339638579237) (lf 125351037091870) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117015867454455960) (lf 126451354222670) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783975) (lf 8560081961807954444302) (lf 17114783975) (lf 17114783975))) (node (node (lf 1310860) (lf 918833289090400308) (lf 999895880608219184) (lf 1310860)) (node (lf 136901614280857) (lf 119858445107246) (lf 136901614280857) (lf 136901614280857)) (node (lf 141302345490649) (lf 1022439171270885398) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099733975230) (lf 882796790993436692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120682653817520134) (lf 15435874309) (lf 1153043563148984382) (lf 88859811120682653817520134)) (node (lf 13758931139) (lf 126456051843126) (lf 13758931139) (lf 13758931139)) (node (lf 108807751488355205487591464) (lf 17180680252) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440941) (lf 8560009908611962896406) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 8191147084731138834454) (lf 1204357)) (node (lf 7046766629) (lf 112159112216652) (lf 1153049062452035672) (lf 7046766629)) (node (lf 4899528773) (lf 123157785346106) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 675616911396077580) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3359079) (lf 1153049058291286042) (lf 11476770955)) (node (lf 131404458762415) (lf 1135033558995271782) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473472743178256) (lf 15435956326) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 2056437) (lf 6124994650483552600078) (lf 2056437) (lf 2056437))) (node (node (lf 47830836371475) (lf 119855827861534) (lf 828752495416639524) (lf 47830836371475)) (node (lf 34638441930775) (lf 125351842578462) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725987057741) (lf 9372081016405773746266) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956185273) (lf 7969885230639977381902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52231030431759) (lf 100064618463286) (lf 1044936275599523896) (lf 52231030431759)) (node (lf 1126004372998078618) (lf 1008901981559586862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076773038304280644) (lf 1022425977802244128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 107756703416340) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3260741) (lf 1044917583901851670) (lf 303109)) (node (lf 3959791659) (lf 125353386082382) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1026922977138868282) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 6493974566855176880140) (lf 2056395) (lf 2056395))) (node (node (lf 11611021453) (lf 3539307) (lf 792721499374354464) (lf 11611021453)) (node (lf 62125695672337) (lf 12080021534) (lf 62125695672337) (lf 62125695672337)) (node (lf 16376332484) (lf 981896876469731404) (lf 16376332484) (lf 16376332484)) (node (lf 8121131061) (lf 1153006176531857422) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 918828890909671468) (lf 8191147093527231856678) (lf 5972893717)) (node (lf 135802102669463) (lf 119858310889516) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909938719) (lf 1022405085873045518) (lf 52232909938719) (lf 52232909938719)) (node (lf 2056379) (lf 82467398795284) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 102263641718842) (lf 140749837140024) (lf 12013838499)) (node (lf 69823216705583) (lf 12080513076) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 124805710577702) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 118753430536212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598023) (lf 3293521) (lf 1153040261929697302) (lf 598023)) (node (lf 33538393350157) (lf 8926396502) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167947789) (lf 15301640270) (lf 5167947789) (lf 5167947789)) (node (lf 16980484301) (lf 8191183108030599725068) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731791) (lf 3424633) (lf 1153022670414479392) (lf 2214731791)) (node (lf 12282405043) (lf 15435874334) (lf 12282405043) (lf 12282405043)) (node (lf 12691900407449987498056) (lf 138546787303502) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147495) (lf 7305658328797149446158) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 95666572017710) (lf 1153040263003439142) (lf 12550627475)) (node (lf 66524279136281) (lf 1135001672419491884) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 122052435230740) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 891800691847462932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692598437) (lf 14630469637) (lf 127550328897596) (lf 125905692598437)) (node (lf 1597507) (lf 98963563397172) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1022425979412856888) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 1153006177068728342) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646725) (lf 3490139) (lf 792718202986954778) (lf 1646725)) (node (lf 1062944631225090188) (lf 1135026961925505114) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 126458467762266) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 140746884349964) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3473791) (lf 1153030366995988512) (lf 1543675923)) (node (lf 33538930286613) (lf 138546787237918) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 1135043453861691470) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 7305739393590442262542) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 981883683873701940) (lf 1153025970023153712) (lf 52229017165851)) (node (lf 9150418326558640242840) (lf 11677859886) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 140752589668568) (lf 1022407285701640218) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304359002337) (lf 96761050169364) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 100617059360931) (lf 1089648) (lf 8560262135479863541828) (lf 100617059360931)) (node (lf 15369576645) (lf 139650191573046) (lf 15369576645) (lf 15369576645)) (node (lf 136904835915945) (lf 124807858061382) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 738672806287671318) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7231952421693516349462) (lf 1204359)) (node (lf 11342766245) (lf 112159112429644) (lf 1153049062854688862) (lf 11342766245)) (node (lf 598085) (lf 136351925076026) (lf 598085) (lf 598085)) (node (lf 614443) (lf 891789696731086860) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3506535) (lf 738678303845810208) (lf 13624270987)) (node (lf 131403384938639) (lf 139647037456496) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794259) (lf 16643981424) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 7010438366023221690382) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 7516438535) (lf 140748494700580) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 138546787516446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690034775) (lf 1035953266137808996) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445854497302812360888) (lf 1153030365788028942) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756950164884619280) (lf 1008906381015384118) (lf 855785090444673080) (lf 10625756950164884619280)) (node (lf 33539064504365) (lf 100067638165556) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1044959918857977888) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293449) (lf 17180360724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3211591) (lf 855766398747000854) (lf 1613957)) (node (lf 12550774955) (lf 9060614222) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 13690912844) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 738667310877016076) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3441009) (lf 792721501521838112) (lf 1171471)) (node (lf 97318524526761) (lf 12214255646) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 8486529206778466173004) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980582645) (lf 6789122473134578204686) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780631) (lf 981879285692973100) (lf 8560118003799113007142) (lf 10805780631)) (node (lf 105015642742935) (lf 11543642156) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 140754333843470) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347516) (lf 999881586956746772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8338730055520019054755) (lf 1135009369739460666) (lf 104459779162172) (lf 8338730055520019054755)) (node (lf 69823216672799) (lf 918833285265195060) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777063) (lf 96763667513392) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 17180622868) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598033) (lf 3473751) (lf 8560289131788860375062) (lf 598033)) (node (lf 90673421238057828838834188) (lf 138547391594582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 16912449614) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 140746884087820) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3219847) (lf 1044923081459990560) (lf 3288473613)) (node (lf 12550856883) (lf 17046683678) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987383320) (lf 119854284357710) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800663) (lf 6789194530728616263694) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 1035923580867362862) (lf 1153049059096592422) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 98967723868206) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338137) (lf 1022405086409916438) (lf 6510338137) (lf 6510338137)) (node (lf 141304358953151) (lf 792723697592205332) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8412490009117514285188) (lf 15033171973) (lf 140753058463804) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 1144013269855240244) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 104460248924220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 6789122477532624715798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384601) (lf 3244381) (lf 8191183115727181119514) (lf 1384601)) (node (lf 34637904994343) (lf 1135030260460388448) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231057) (lf 139652607492186) (lf 5302231057) (lf 5302231057)) (node (lf 974965) (lf 675618010907705358) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 100064618266629) (lf 1153040262600785952) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 7516897310) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584816600607743361050) (lf 1144034160575987798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164280) (lf 1153022669206519822) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636831121423) (lf 1026919680013271092) (lf 891809489417191472) (lf 34636831121423)) (node (lf 34638710399003) (lf 918829986730311726) (lf 34638710399003) (lf 34638710399003)) (node (lf 1153045214564909216) (lf 1022425977399590938) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304291885304) (lf 972874282441244692) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6715398561535624495238) (lf 16644087928) (lf 1153049061109858372) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 9298077847537477845046) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425576) (lf 127558583386204) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260721) (lf 7305658333195195957270) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 1153012774138593302) (lf 548871)) (node (lf 1384489) (lf 16912449543) (lf 8560289158177139441734) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9298167919530025418806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 639588114242846732) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3408225) (lf 1153025968546758682) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 1117018059967332359) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583932489) (lf 138553498501216) (lf 7583932489) (lf 7583932489)) (node (lf 974931) (lf 855761998686879758) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 100064618266654) (lf 1153043561135718432) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 1135026961187029022) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967331868826) (lf 1144052852273938518) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905775456441) (lf 7231979438893234110478) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 52228882915351) (lf 1116991671687872519) (lf 8560262124484747264048) (lf 52228882915351)) (node (lf 94905178124558541550600218) (lf 1035923578652573742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811043) (lf 792721501991600160) (lf 811043) (lf 811043)) (node (lf 3162371) (lf 101159096746004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3195197) (lf 8560117995003019984918) (lf 1597579)) (node (lf 12416524453) (lf 8926183502) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 981886979388588090) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 6493929530858903093260) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 6494001599448057430048) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 94563234840606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 139654889193596) (lf 14564352197) (lf 14564352197)) (node (lf 1859795) (lf 1153003977508569102) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 139646903238686) (lf 1153030367264423972) (lf 1253401)) (node (lf 101717107957927) (lf 810742496161595436) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 1022399588180606988) (lf 69825498701911) (lf 69825498701911)) (node (lf 1024123) (lf 8560289127390813863950) (lf 1024123) (lf 1024123))) (node (node (lf 15100813465) (lf 1135007170716205110) (lf 8191246182614638837816) (lf 15100813465)) (node (lf 1423205656064114740) (lf 112162266251316) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 130307497435301) (lf 124805576097828) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 107758314094612) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3408207) (lf 1153029266813255702) (lf 581639)) (node (lf 12550758563) (lf 139647037456462) (lf 12550758563) (lf 12550758563)) (node (lf 981896882577490058) (lf 13691125836) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 6789194529629104635916) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590043142) (lf 3424627) (lf 7010591498306157215776) (lf 81605370723245044590043142)) (node (lf 97318457376912) (lf 102262098051102) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151126) (lf 1135019264605814860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072821) (lf 8191075022739054264334) (lf 2072821) (lf 2072821))) (node (node (lf 14564139161) (lf 1116987274514333740) (lf 8191210143922015158310) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 124805710135316) (lf 140202833862875) (lf 140202833862875)) (node (lf 140754468946164) (lf 140747823333396) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 88255274378863047984037892) (lf 638981) (lf 999907975236206652) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 9298077846437966217268) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 140749300326448) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277079) (lf 6789095455934860443670) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187975) (lf 3277145) (lf 7305631313796454940698) (lf 1187975)) (node (lf 130304007577765) (lf 1008926172358901850) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 15435874390) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 7969885229540465754124) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 3473789) (lf 8560145022098342395936) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 5772001310) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711884953) (lf 1144037459110920270) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 7969786151448175050766) (lf 17114800375) (lf 17114800375))) (node (node (lf 1310874) (lf 12080685108) (lf 8560118009296671146032) (lf 1310874)) (node (lf 136901614297269) (lf 112161863598126) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321697) (lf 1022425977131155478) (lf 6510321697) (lf 6510321697)) (node (lf 140203773386943) (lf 792724797103849492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 56628540203047) (lf 15301910628) (lf 1153040264614051902) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 119858981978166) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 6644531260) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 7969714098252183502870) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 7231916392896497319958) (lf 286739)) (node (lf 7046766631) (lf 17046757502) (lf 1044953867785830488) (lf 7046766631)) (node (lf 126457260597382) (lf 12482887738) (lf 126457260597382) (lf 126457260597382)) (node (lf 892971) (lf 7305550241306580729868) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3424613) (lf 999883785980575770) (lf 1812062219)) (node (lf 97318524477583) (lf 126452763590758) (lf 97318524477583) (lf 97318524477583)) (node (lf 7584096273) (lf 136354743648356) (lf 7584096273) (lf 7584096273)) (node (lf 679987) (lf 140747017977870) (lf 679987) (lf 679987))) (node (node (lf 1243022086067363844) (lf 112159246352414) (lf 7010555471708161441828) (lf 1243022086067363844)) (node (lf 134152768102564) (lf 1135030259721961502) (lf 134152768102564) (lf 134152768102564)) (node (lf 53332555817037) (lf 9298185953719744233562) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238713) (lf 8560145012202737745934) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 34636696838159) (lf 12214919222) (lf 140749300269104) (lf 34636696838159)) (node (lf 105015911276699) (lf 981880383795314734) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 87967574491168) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 1044936275599491092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 891795194289553430) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 123154228576334) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 1135009369000886330) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 8191029985643268849676) (lf 1958059) (lf 1958059))) (node (node (lf 11610988683) (lf 3441003) (lf 8560036935707285307424) (lf 11610988683)) (node (lf 62125695688745) (lf 11677319198) (lf 62125695688745) (lf 62125695688745)) (node (lf 16376332498) (lf 1117004865827618892) (lf 16376332498) (lf 16376332498)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 11543814188) (lf 1153049058962374692) (lf 5972893719)) (node (lf 135802505339063) (lf 112161729380396) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701855) (lf 124804099375118) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072827) (lf 738672804676943892) (lf 2072827) (lf 2072827))) (node (node (lf 2617548835) (lf 12483354682) (lf 1153040264211398712) (lf 2617548835)) (node (lf 34638576148511) (lf 123157382692916) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003056068993060733092) (lf 140754334023716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 999907975236206612) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3211601) (lf 1153030366324899862) (lf 1630343)) (node (lf 26941055131685) (lf 125353251864662) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 704590) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 8560081960708442816524) (lf 16980484325) (lf 16980484325))) (node (node (lf 95667109314694) (lf 3252619) (lf 828750298540867616) (lf 95667109314694)) (node (lf 3959857203) (lf 14630469662) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 123151745466446) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007221) (lf 8560027918612425900046) (lf 2007221) (lf 2007221))) (node (node (lf 50031738740763) (lf 11677319175) (lf 8560181054193896308774) (lf 50031738740763)) (node (lf 1515577) (lf 1008900880974069804) (lf 1515577) (lf 1515577)) (node (lf 139653010940122) (lf 15234203668) (lf 139653010940122) (lf 139653010940122)) (node (lf 14093884496544902529118) (lf 828750296124751892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692565667) (lf 1089622) (lf 1044953867785797692) (lf 125905692565667)) (node (lf 139650796044470) (lf 1135006070466002996) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870067985174806694) (lf 101161714024504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 693636812161368086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3391835) (lf 1153009475872096282) (lf 1187973)) (node (lf 1062946280693907620) (lf 119855828041818) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302181903) (lf 17046683734) (lf 5302181903) (lf 5302181903)) (node (lf 8523735087) (lf 1153040261258608652) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 3383707) (lf 7969885240535582031904) (lf 11879456909)) (node (lf 33538661834789) (lf 126450682937374) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 1135033558256894030) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 1153018271159943182) (lf 17114783927) (lf 17114783927))) (node (node (lf 18144022454295) (lf 98965106835508) (lf 1044931877553012784) (lf 18144022454295)) (node (lf 833265998702641304) (lf 123156980039726) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025179297) (lf 1130525562327777302) (lf 123710025179297) (lf 123710025179297)) (node (lf 9445881521099197104318) (lf 1044926379994693652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120685952419553286) (lf 15436128358) (lf 1153049060707205182) (lf 88859811120685952419553286)) (node (lf 125907840311491) (lf 12214730806) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 17181925436) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457325) (lf 1153009475603660822) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 1153018271696814102) (lf 1335429)) (node (lf 3825606697) (lf 981896877879017548) (lf 1044957166320730204) (lf 3825606697)) (node (lf 598087) (lf 125356808634426) (lf 598087) (lf 598087)) (node (lf 811083) (lf 720652908340871180) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3408231) (lf 6125057710773940551712) (lf 13624254603)) (node (lf 105015105904807) (lf 138547391594608) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 6493929531958414721038) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 123154362794014) (lf 7010591500505180471332) (lf 47832447049751)) (node (lf 31339772698647) (lf 1117018059967332382) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567305453124927564) (lf 8486529217773582450784) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 141303956054201) (lf 891790797719519246) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86441664369572614550798358) (lf 100064484311094) (lf 140749836877880) (lf 86441664369572614550798358)) (node (lf 1126004372998013082) (lf 9298167915131978907694) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076773038304280612) (lf 1022435873407041568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 6174507028) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3293509) (lf 140747555176470) (lf 565253)) (node (lf 3959808043) (lf 126452763508814) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 1135009369001164858) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 6789122472035066576908) (lf 1663147) (lf 1663147))) (node (node (lf 13758505101) (lf 3285391) (lf 7231916398394055458848) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 98961281417246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 9298140910026889052236) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 6051252710184853962766) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 918828887084204039) (lf 8560081975002093977638) (lf 3825475609)) (node (lf 105015642841255) (lf 123156845821996) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451407) (lf 78071969841166) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072701) (lf 855766396733407252) (lf 2072701) (lf 2072701))) (node (node (lf 11476983971) (lf 102263507566650) (lf 8560289150480558047288) (lf 11476983971)) (node (lf 69823216705567) (lf 136351522422836) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798918) (lf 1044959919260631078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 999917870841004052) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204805) (lf 3342673) (lf 999881586957320214) (lf 204805)) (node (lf 33538124849165) (lf 9060614230) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241755149) (lf 15435874382) (lf 6241755149) (lf 6241755149)) (node (lf 16980484269) (lf 8560117989505461846028) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 3449251) (lf 891800691847692320) (lf 3288473615)) (node (lf 12550840499) (lf 917534) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 139646433149006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147479) (lf 8191102044336818536462) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 981880385338818606) (lf 1044926379995136038) (lf 14698111123)) (node (lf 66524279119913) (lf 94565516886060) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690051161) (lf 127558583386132) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457101795695841518534718) (lf 999887084514967572) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229469349) (lf 14630821978) (lf 17180622908) (lf 125906229469349)) (node (lf 4765294659) (lf 8265123228703135580212) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 124806918537272) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326241) (lf 6051252714582900473878) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1253521) (lf 3539291) (lf 1153018271965249562) (lf 1253521)) (node (lf 1062946280693858444) (lf 1026943869269082208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302231113) (lf 14630649946) (lf 5302231113) (lf 5302231113)) (node (lf 17114718383) (lf 8560289126291302236172) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 3506559) (lf 972865486616985632) (lf 1812111379)) (node (lf 31339638464533) (lf 139646433083422) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961290) (lf 1008926169741606998) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528305946681) (lf 828740402936217614) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18144022421519) (lf 1008905281503756340) (lf 882802290162434096) (lf 18144022421519)) (node (lf 1116994424628641944) (lf 136351119769646) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709958062240) (lf 1022413882771505178) (lf 123709958062240) (lf 123709958062240)) (node (lf 141304358969569) (lf 855780690384781332) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 127005338427555) (lf 917511) (lf 999906875724759108) (lf 127005338427555)) (node (lf 15369609413) (lf 918834384776822838) (lf 15369609413) (lf 15369609413)) (node (lf 136904835899593) (lf 1022439174492110918) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522863) (lf 8191093041535610290198) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 7305739397988488773654) (lf 1335431)) (node (lf 11879653543) (lf 112157702848519) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 138550948364346) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 972854491231715340) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3539303) (lf 7231862355198526914592) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1135043454599921784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 16912449648) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 7305586271203111387150) (lf 2023635) (lf 2023635))) (node (node (lf 819738705199775878) (lf 9060614174) (lf 8560145024297365651492) (lf 819738705199775878)) (node (lf 93696104703966975552176150) (lf 139646433361950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332690034767) (lf 9150621013826612281444) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445854497302812229816) (lf 8191327224318187470862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1297089471455674392) (lf 1008906381149601846) (lf 8560145035292481929272) (lf 1297089471455674392)) (node (lf 68723570860085) (lf 8486322028001467220020) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 140752723378208) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326217) (lf 891817184522125332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8191210135125922136086) (lf 1105927)) (node (lf 11611234443) (lf 136348368306254) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 119860458373196) (lf 14698520779) (lf 14698520779)) (node (lf 8389533805) (lf 1153011673955860492) (lf 8389533805) (lf 8389533805))) (node (node (lf 43433863667727) (lf 3457393) (lf 8191147090228696973344) (lf 43433863667727)) (node (lf 797232803100295312) (lf 918834384642424862) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 9150611993433217990732) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 720654009731645454) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393367) (lf 1026915281966759980) (lf 1153022670817132582) (lf 12416393367)) (node (lf 135802505322647) (lf 136350985551916) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641437727) (lf 124804636262420) (lf 52232641437727) (lf 52232641437727)) (node (lf 14020088513050675216444) (lf 1044917583901540372) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 13690830853) (lf 999903577189630012) (lf 1351717)) (node (lf 69823216607263) (lf 8043699249423435006004) (lf 69823216607263) (lf 69823216607263)) (node (lf 135805324288167) (lf 1022425978875985968) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326229) (lf 1044957166320730132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335897) (lf 3490135) (lf 1153043560464629782) (lf 335897)) (node (lf 97318390292645) (lf 138547525812310) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 17046683726) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 7969849200743446724620) (lf 7584211047) (lf 7584211047))) (node (node (lf 139277) (lf 3375485) (lf 140748226265120) (lf 139277)) (node (lf 12282388643) (lf 112155421147166) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 1135026961187029070) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 792711603769704462) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 95666572230702) (lf 828759092486406192) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 810743595673223214) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690018337) (lf 1022407285433204758) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358887647) (lf 828752495148040212) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526037914533249156) (lf 15033475168) (lf 8191246185913173721150) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 102266795671606) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 107758783856700) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 720658407778156566) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3277149) (lf 8560117997202043240474) (lf 1646745)) (node (lf 26941189316623) (lf 1144037459715145824) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583948873) (lf 125359358771296) (lf 7583948873) (lf 7583948873)) (node (lf 958563) (lf 720654007852498958) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 1105925) (lf 999887084515459104) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 138546787303454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825607806998102042) (lf 123152819290198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 855761998687207438) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 52229017165839) (lf 1026919677798285319) (lf 8191246178216592326704) (lf 52229017165839)) (node (lf 33539064487979) (lf 8265060175009817395246) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589619360) (lf 124804905271322) (lf 140752589619360) (lf 140752589619360)) (node (lf 1157564759124410592) (lf 96763197653012) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8486285992611741450374) (lf 16643981319) (lf 8191327255104513048646) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 100061330128950) (lf 56630151028807) (lf 56630151028807)) (node (lf 1049465172316979368) (lf 17181728860) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309873) (lf 7969741119849947774998) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 6789194535126662774806) (lf 155659)) (node (lf 2751782949) (lf 16912539772) (lf 1153043563685855302) (lf 2751782949)) (node (lf 109964519030918) (lf 9371981917422762115126) (lf 109964519030918) (lf 109964519030918)) (node (lf 893027) (lf 5534662810227242549260) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3514795) (lf 8191246166121964421146) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 1135032459349426276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7584096333) (lf 139653010145376) (lf 7584096333) (lf 7584096333)) (node (lf 974899) (lf 972855590743343118) (lf 974899) (lf 974899))) (node (node (lf 1243006692703223812) (lf 245765) (lf 1153049058693939232) (lf 1243006692703223812)) (node (lf 134152768102578) (lf 1144034160575987742) (lf 134152768102578) (lf 134152768102578)) (node (lf 1126021967331803290) (lf 1008926170815397978) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905775325369) (lf 7305766415188206534670) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636696870927) (lf 1135006071070359604) (lf 1153040263674527792) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 95665028448302) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 1022413883174158368) (lf 1876195) (lf 1876195)) (node (lf 3195139) (lf 855785088431357972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3309885) (lf 1153022669743390742) (lf 1335443)) (node (lf 15637749925) (lf 9060401230) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1008908577555464250) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 6789077436038792790028) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 6789149504627947126816) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 94563771711518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 981896874993238092) (lf 16443449541) (lf 16443449541)) (node (lf 1859763) (lf 5903651735997144842254) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 139647037456414) (lf 1153040262869221412) (lf 1677910037)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690001951) (lf 1022401787203895308) (lf 53332690001951) (lf 53332690001951)) (node (lf 1040507) (lf 1153043559927758862) (lf 1040507) (lf 1040507))) (node (node (lf 15100813457) (lf 12482723845) (lf 8560181064089500958776) (lf 15100813457)) (node (lf 1423205656064065580) (lf 12080234548) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9003074085041039229124) (lf 1022425978070679588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293453) (lf 1044942872669356052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3457359) (lf 7969885235038023893014) (lf 1171591)) (node (lf 12550758539) (lf 119855693643862) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7231916387398939181068) (lf 8389501005) (lf 8389501005))) (node (node (lf 783705509597364358) (lf 3473779) (lf 7231952427191074488352) (lf 783705509597364358)) (node (lf 97318323159184) (lf 13690830878) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215052822) (lf 1144026463994773580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549813) (lf 8560009904213916385294) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 8560145025396877279270) (lf 1269787)) (node (lf 9076626847213796245654) (lf 9298077842039919706156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139653010940122) (lf 124806381305876) (lf 139653010940122) (lf 139653010940122)) (node (lf 140754468946156) (lf 738678302235164692) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 88255274414891845003001860) (lf 1089614) (lf 140750776483900) (lf 88255274414891845003001860)) (node (lf 140200551833775) (lf 9371864822732938641460) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266394278) (lf 140752723509296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293463) (lf 7010456384819777716246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253511) (lf 3293529) (lf 7969714100451206758426) (lf 1253511)) (node (lf 130304007577741) (lf 1026940570734198874) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131000460) (lf 917590) (lf 129756131000460) (lf 129756131000460)) (node (lf 7449927759) (lf 8191246158425383026700) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 3506557) (lf 1153025968949411872) (lf 10805715087)) (node (lf 1482805) (lf 119852807864350) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 125351842578510) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 792711605917188110) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738679948) (lf 12080701492) (lf 1153022671488221232) (lf 10738679948)) (node (lf 136901614297257) (lf 11677581358) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288929) (lf 124804636835862) (lf 6510288929) (lf 6510288929)) (node (lf 9445881521099734106334) (lf 91263491948564) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88858040197222780681601030) (lf 15301640199) (lf 999903577189875774) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 123157516910646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 15234465852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 720658409925640214) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 7969786155846221561878) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 112159112151116) (lf 140751984623704) (lf 3288670245)) (node (lf 126457193447558) (lf 12482953274) (lf 126457193447558) (lf 126457193447558)) (node (lf 909411) (lf 7969633027961332547596) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3457381) (lf 140747823874074) (lf 9597722763)) (node (lf 131403519221927) (lf 126451354222599) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644405983100600336) (lf 138553766936676) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 111830139851395718072385586) (lf 5682272792713718054926) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 9060335646) (lf 8560081973902582349860) (lf 1237015)) (node (lf 1499191) (lf 1144037459110920222) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1035947768579670106) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641107641) (lf 1153025967741452302) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52228882882575) (lf 918834388467810358) (lf 1153043562209460272) (lf 52228882882575)) (node (lf 105015911211163) (lf 8412724199592309817390) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 124805307662368) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 140749836845076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3195205) (lf 972859988790181910) (lf 106501)) (node (lf 1400875) (lf 123154362794062) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 102262098280506) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 8559964867118130970636) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 3457387) (lf 1153012774809681952) (lf 13758472331)) (node (lf 62125695688721) (lf 918829986595848222) (lf 62125695688721) (lf 62125695688721)) (node (lf 134154915823812) (lf 1135019264605536332) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389599349) (lf 693632414114856974) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797333) (lf 11543085063) (lf 6789194543922755797030) (lf 2214797333)) (node (lf 101717107859607) (lf 11543363628) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 1022399588314824718) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089211) (lf 792716001010696212) (lf 2089211) (lf 2089211))) (node (node (lf 11208532131) (lf 918836587491065914) (lf 999900278654992440) (lf 11208532131)) (node (lf 69823216705591) (lf 125356405981236) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 1044943972181000212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204807) (lf 3244369) (lf 8191327228716233981974) (lf 204807)) (node (lf 33538393350181) (lf 126452763508822) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688525) (lf 14630469710) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 1153018271025725452) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 3375481) (lf 8191183119025716002848) (lf 1187857)) (node (lf 3557187619) (lf 15033171998) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 126450683002958) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 1153011674090078222) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033136959498) (lf 11678048302) (lf 1153030367398641702) (lf 10404368998033136959498)) (node (lf 66524279136309) (lf 1026915279751987244) (lf 66524279136309) (lf 66524279136309)) (node (lf 17047486687) (lf 124807857881108) (lf 17047486687) (lf 17047486687)) (node (lf 14093884496544902529086) (lf 87964957016084) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436579) (lf 704519) (lf 140751984590908) (lf 125906229436579)) (node (lf 139650796044462) (lf 1144013269854961716) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 124806918275128) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 8191048005539336503318) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3440987) (lf 6789194537325686030362) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1117012563281772634) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989263) (lf 123159932829786) (lf 6375989263) (lf 6375989263)) (node (lf 7449731119) (lf 999876089399181324) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 3408255) (lf 8191246169420499304480) (lf 11879587985)) (node (lf 29140480991253) (lf 7516831774) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 138546787516494) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781943) (lf 828740400788733966) (lf 16577781943) (lf 16577781943))) (node (node (lf 18144022454287) (lf 98964972683316) (lf 140749300006960) (lf 18144022454287)) (node (lf 1116994424628740264) (lf 125356003328046) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 141302345490593) (lf 1044959918186889238) (lf 141302345490593) (lf 141302345490593)) (node (lf 9408965512754617893054) (lf 140748628738068) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100616656707747) (lf 15436144742) (lf 8560181070686570725444) (lf 100616656707747)) (node (lf 15369543875) (lf 136351656640566) (lf 15369543875) (lf 15369543875)) (node (lf 128108608659657) (lf 140754334236734) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522861) (lf 6493992586751244533782) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 828744798835245078) (lf 1597573)) (node (lf 7046832169) (lf 1008918475643289676) (lf 140752387293276) (lf 7046832169)) (node (lf 5973286983) (lf 126456320278586) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 747674506507747340) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3424615) (lf 6493992592248802672672) (lf 10403045515)) (node (lf 96218744414351) (lf 138547525812336) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 138553901154406) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 6789077437138304417806) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 125353386082334) (lf 8560118002699601379364) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 126451354222622) (lf 34638307581975) (lf 34638307581975)) (node (lf 1567320846489067596) (lf 1026943867859796064) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 136904835801273) (lf 8191246159524894654478) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 100064618528822) (lf 7305766438277950718008) (lf 1318945)) (node (lf 1126002723126591642) (lf 1035923579323858990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598382910851810972958756) (lf 124805307924512) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227913) (lf 122052099407892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3342661) (lf 7305766419586253045782) (lf 1155205)) (node (lf 11745468587) (lf 126452897726542) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 1144016568390123578) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 6493992581253686394892) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758734477) (lf 3375473) (lf 7305703374689027883040) (lf 13758734477)) (node (lf 91882494582086001678942224) (lf 1008905279020367902) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587159) (lf 1008918474234003532) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566517) (lf 6125039686479826386958) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 94567060324396) (lf 1153018272770555942) (lf 5972959257)) (node (lf 105015642841239) (lf 125355869110316) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909873183) (lf 124804099964942) (lf 52232909873183) (lf 52232909873183)) (node (lf 68727329235005) (lf 882787994900283412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013854883) (lf 1008908580038639674) (lf 1153043562746331192) (lf 12013854883)) (node (lf 34638307647519) (lf 138550545711156) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563847118798886) (lf 140754334040102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 1044953867785797652) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204817) (lf 3408215) (lf 1044917583902113814) (lf 204817)) (node (lf 90673421238059478307651620) (lf 136348368306262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458639373) (lf 917582) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 1153022669072302092) (lf 15906480301) (lf 15906480301))) (node (node (lf 139279) (lf 3473785) (lf 87967104729120) (lf 139279)) (node (lf 12148170915) (lf 16643981342) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987498008) (lf 1008926169741606990) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147447) (lf 8560036925811680657422) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1008901983103090734) (lf 140748629180454) (lf 12550627467)) (node (lf 66524279119897) (lf 1026915280557473836) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510338141) (lf 138004279394324) (lf 6510338141) (lf 6510338141)) (node (lf 141304358953199) (lf 1044923081459761172) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229502117) (lf 14630469639) (lf 1044957166320730172) (lf 125906229502117)) (node (lf 13356277955) (lf 8486511179185817124916) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 999900278990553144) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 6125039690877872898070) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384593) (lf 3178845) (lf 7010591495007622332442) (lf 1384593)) (node (lf 1433647) (lf 1035951068658057312) (lf 1433647) (lf 1433647)) (node (lf 6510207053) (lf 136354072559706) (lf 6510207053) (lf 6510207053)) (node (lf 7584161841) (lf 1153043559793541132) (lf 7584161841) (lf 7584161841))) (node (node (lf 1812127763) (lf 3539327) (lf 8191327234213792120864) (lf 1812127763)) (node (lf 33538661720085) (lf 119852807929886) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 119854284357718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 8191183109130111352846) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636831121431) (lf 1008905279020367879) (lf 8560172052492199690288) (lf 34636831121431)) (node (lf 1116994424494424216) (lf 138550143057966) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1153045214564909216) (lf 84669039607834) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304224751841) (lf 882802288551657492) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 127005875298467) (lf 1106032) (lf 140750642446404) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 1044959921408114758) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211569) (lf 8560027923010472411158) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 7969822184643240591382) (lf 1597575)) (node (lf 12416524455) (lf 1117004866700378188) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 139650460008506) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 999876089398591500) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3211625) (lf 7305649331493499338784) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 1144050653854679160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 17046683760) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 675618015605342222) (lf 2023603) (lf 2023603))) (node (node (lf 83573018345606) (lf 136348502523934) (lf 1153025969217847332) (lf 83573018345606)) (node (lf 93696104730989123407757334) (lf 95669054717996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 69825498701915) (lf 1144039658134306916) (lf 69825498701915) (lf 69825498701915)) (node (lf 9187586568371679461560) (lf 1153040261392826382) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297089471455674384) (lf 1026920779524898870) (lf 1153025970560024632) (lf 1297089471455674384)) (node (lf 68723570860077) (lf 102266661453876) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644037) (lf 1022408385884373028) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178765) (lf 999903577189629972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3342663) (lf 8560145016600784257046) (lf 122887)) (node (lf 11745452195) (lf 136348502523982) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 6494001588452941152268) (lf 7584194637) (lf 7584194637))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 8560081971703559094304) (lf 81604190059559036492267526)) (node (lf 97318457409704) (lf 12482723870) (lf 97318457409704) (lf 97318457409704)) (node (lf 47834326425623) (lf 9298185946023162839116) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 7010483402019495477262) (lf 2040053) (lf 2040053))) (node (node (lf 14563877015) (lf 94566926385196) (lf 1044926379994873894) (lf 14563877015)) (node (lf 135801968320663) (lf 138550008840236) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418591) (lf 124804904730644) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020088513050138345532) (lf 140747554865172) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 55528894308389) (lf 13691297868) (lf 140750239547452) (lf 55528894308389)) (node (lf 11732412989545260630046) (lf 8265060178308352278580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608413863) (lf 124806381666352) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162391) (lf 140752387293204) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3178841) (lf 1153049058022850582) (lf 598041)) (node (lf 97318390292621) (lf 139646903238742) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131049668) (lf 14630469718) (lf 129756131049668) (lf 129756131049668)) (node (lf 8523751535) (lf 1153025967607234572) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 3391869) (lf 7969849211738563002400) (lf 3288604689)) (node (lf 12282388627) (lf 981896874993221662) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1144034160575987790) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 7010555459613533536270) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797005) (lf 1116988374160179246) (lf 7010591507102250238000) (lf 10805797005)) (node (lf 11511308765289616048152) (lf 100067235512366) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338081) (lf 1022413882503069718) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887615) (lf 882795691481792532) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113556504708) (lf 15033171975) (lf 1153030369009254462) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 112162400469046) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 108858295500860) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 7010483406417541988374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646761) (lf 3342685) (lf 140747823611930) (lf 1646761)) (node (lf 34637904994319) (lf 125353251962980) (lf 34637904994319) (lf 34637904994319)) (node (lf 7584096335) (lf 126458870415456) (lf 7584096335) (lf 7584096335)) (node (lf 958547) (lf 792711602964168718) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 9060614149) (lf 1044923081460252704) (lf 12013756563)) (node (lf 101716973740197) (lf 139646433148958) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066907) (lf 1144037459110920278) (lf 122610245066907) (lf 122610245066907)) (node (lf 141303956299993) (lf 999877188910546958) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 52231030448159) (lf 98964972896308) (lf 1153030368069730352) (lf 52231030448159)) (node (lf 32439015923739) (lf 95663283617838) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491)) (node (lf 141304291885280) (lf 999895880608120852) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8486322021408760414342) (lf 16644104312) (lf 8560262136579375169606) (lf 8486322021408760414342)) (node (lf 56630687883331) (lf 9150566945342316298294) (lf 56630687883331) (lf 56630687883331)) (node (lf 9150634525732254580904) (lf 140752387334238) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424565) (lf 747680007689912342) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p36038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dfe398872f19964df667d852319bd332e292852919954dee643937998de4dde2988c60a52704fc08e47a1a5261e829bac8d5100d4dce35c937191aa2316462868ea6df2334431536d8f9a1eae46c87aaa57b226440f44c38dbe130c95e85b4a6d721349b4c8db0f414d9e0a1936581de0202494c39f073a24a2534ca6914ce02029b1c7d90f294d8640d88048f331e6408388b50f714a7e031929f10c91a4e350869309592a2e5458796a6bf108409b856709b6124c9aec863151723344274a8995122a2c040535b828a02029acc233073e0e12913c72d244d4d5e1c2882309f94d561ef840689670d2c1a180f9027a047a255c4ab0d2e12ca9a9c3df07ae12a29a8c2e305c210ea977c72f0cea4bba411c823105a21d29a7c72f0dd619c43b453338dc64cca958c72d25614d3607781a8a6334c643b4485991aa21629a5c49b0a0521264438848a69347e42c8912aa68f197c29886db25cd4d164168822a687202444cc8bf11314ad639583af256923ae39582d1075a0e023a7c8eb10321c9c3a7868707014d0692788dca67f19e4154829ea67b125c28d84f4a6771cac0a6852109f14afe2c092bea6731b64332874ca66f03a406453358c5e1a942845333822a0c82998c4010b694cbe1f5802ca65b08a41bb532b885e0202994c43d0936142296ec73324460e5c91282e105c64b723e4c8d90f914c9e3e99325a53e018a911c7330c6a09141239222a6471f44408c8cd10214c861138600902b220c40a531f892e131298ec733078a1db298dc65f10d54c6634f8390a62f197c3a648af915e187298ac11520b9237e39988df0a094c4e399815b0a0e141431a88df8d520e623c5c78b11bd4b3639484370c8e4b323c8c79111ba1cea988c2410c6d4c3e3998241078a19d43b7869f07314b5e1fa845e90d71ca497d886b25ad4c3634c86a909594c2e3998241078a19d41c8869f0edd4c1632b9304a613132c256530784764c1605b827090d721ac3a687910cf6237439c530391da21aa96bc72909f213dc30892d68ea71c9c3a953018d8a1d1297fc66b0ea54bf636e8750a5f71c9447588ef0f221e2c46e886d09f213dc305867f0e714be607c8122a5ef1b1425642c3893a127c01642bf858601dc15f52f5822a0edc0f28ff8a5e71c9c39c87f525e31c9c36c86650e9d16e62c085b8a5df0f143b452ed878e1da2975c221043616a2974c5890b1a07f2973c8ab0e9922a63c888a90c3921ce30e88dd11da22a23c6c78d10e54b962708080a5c7191c28892458a6a1c9c970873911ba1e4443588eb24894b8629a84390cd61c9c33d867f0e9a493427a52df91c221b296ec443088200b221dc43f087600b296dc74d249b493443652d9912e23c296bc6850e994b562c5858d00594b4e36d853b0e99210e45f88428e8f194c3a352d191be238445c52c1a45222da3f8c641258219e43f888ed116d4b3e32b927aa59b23bc3c5886d11d61e4446e85110e7219fc27a52cb8cbe4b26393874ea58f161c361864d0b514b160db82db04054b0e2c3865124f51fd695488ea8f1f1e3c3fa489791aa225a960c23105560a0a1b8c3710c394afe20085b8a57b226445f885aa57709cc95cc0ed05894ade05b8272a56b0b441c052b3846a0b441c4474d8e4e1d32958c6c50e854abe43588ed10814ab60a28376a55721ac954c8ed11b91fce45f87f2a54f0334065802100ea047a952c1fb0ce607fa951c04b03f619cc92e52a186ba018c409929f916a1e6294ec2df0d5603f41a2529b87ae10222ddc04b0b760a3c0fe430d8072086c0d781dc86070c0c34c830ca533012c10e828b03f54a5e196870106e94a563da929391b61f3a948c2d5072148863779220a1db108420a90eca51f4a3c8588219217d4a3e10a821721a14a362df842b24d54a2e2c485c10c6d4a260d781daa50f1b34183527d809a49f2942d27b0c6e1cc40ae52838846106c8755281882a106c874527f882a364a93ec3dd080d0a5614a838f036a092290fd21f081a109c22f527b8e6608ec31b50958412083c84a52798412085c856526b809649aa93bc2170426425a93ac04b043e0202939c3c90cea0f32938c21506b149be2808636a4db08dc32b843d0c6d49ae0ff802b081549a6026842b0101499e33b9106a4cb3d643b08f54a4c7162439786eb0d5549861ba836d0d820c2a3ecc8db0fb1497610d925ca4bf05040d4525d809606bc0ff525b81d603bc722483991b220e292cc72524ae13e41c1886b0d021e4446e8740a4af1c9440c88210f221e3446e887309ee13e433f860b0e81495639386dd07761d52929c6070c1a1a3c1c09251918a235440e524f91da2062926c78b11dd48de2bf86b90c8a48da925c2d50615169e2c385a6a4931f0c46687aea48f1cc421e8508a48b1c9c33584390e9a1a1427a5243829a0e22920c58707ea16ba91fc6b70c920e8439d523d8e4e1d443a9867b0c0a1cea91dc8ef1037238440d5239859a0e0291bc1c10b3148d62178600a4671c9c435886d0f221e2c46e88ef0e7218143a6523184760e52917c7ab11b2212a916c2db07a122ae30e88ef06e32384455436f86e201ec1b7522b8e5205341c2522991da23aa913c6c50e91489628486a9072d488e28484a1094600b2910c5890ce607e42e6521f87ba103a90ec6ed0edd17ee03a807b058d17e62fc807f0bf5) (ReplayFast.packedGroup 6 0xeac95948ad8e4e4bf2451c15f1e9d0e1639583848b2715fc2c945b58b0216d20e2c0330389071e01981c6838700cc0e143e5806a0f921f3c03507cd029e01780a6814700bc05140a5805e0292054c02f0151046e020811a8233010408c41178082045a084c031021102fe01f80be818700fc06140c1807e0302062c03f018907a602181e883d7010c0f541e78086079a086c03102190fa601a83e8839300cc0e441ed808607b2085c0310215041e0188106880b01142024403808a100a3a8c7270ea116de2c085b69117238444548a191da22b2449c8ed1125003e45a800e906722d441947db916a1f6a3d2c8b50f49221e45a88a28ff722d43fd47b1916a1ec2428c8b510a120f645a883c90632334450482d919a20c23f1c8cd0fc51f0e46687c28f6f23343db480b905a202a401c82d10051fbe41687ee90bb221c42e47cb910e1f2a457c8bf115d229e45f88bc911b235446947ff91aa1ffa43fc8d5111920ae415887e906f20ac41b48a59056229a434c82b10d121564158854907f20ac41f488391062292414c8831051209e44188268ffb220c3fe47e591061f923eec8830fb91e1e46d878690f3236c43c482f91b620ba412c8db10491e1646c87848fbf23643ef468f91961a3a459c8c90d1d22c6463868e915b2304347461d916618723cec8b10c391e6e456861c80c71e7403147958f36018a3c9c79500c51e263c98062801f1e2400747878f0e003aa02c1bd0b31500e29c83b5029a0e0c3468727070a186c34386130eaa21b647788e110da13f297fc72725fd0e06395838087131cac1c443838e560e0a1c3c72b070d1ce639287388e831c943a0473f8e4a1cfa3aac7270ea913e639484f889fb1ca427e44f58e5213d227bc72909ed13ee39484fa8b2b15fc2ca45978afe165a2ccc57f0b314fce02693f2a7e3011c9f853e78b164f9a949c04925254cde0239336a60f195c9835355809a4d52918c73324614c7633a931ca58b012c96245bb843a16ea951c21b25454a9602592a4a6031cb498052eb8b0e4baa94dc04d25354be602492f88e8f1cb43a352d38cd64b4a948c73325214a2610d9288852b027414a528d84424a320fdc04b03f507f602581fc83ff012c0ff42038096080a207c04d081d10260268408880f0134203440d809a10323b5c72f0ed51da639787688edb1cbc3b647678e5e1d9a3b7c72f0edd4876397921c8403012c10041db8072076a283c7310a0d1416398850487331ccc1cc450b8e62142a281c7310a0514263988508a6971cc49a547458e5a1d120ddc58d03750f862c583e0819b011c06645cd8b12173208fc049023d048e02481228243012409040cb808e032a063c047018d032602380c8817300dc05c411d809204722d4c5870b5116b62c385ac8b9716242e545c98b1217222e3c5890b8d17162c485c483b300e40ec41e1807207820eec03903b9077e01c81de87ef00ec1fb43918e660e421c9c73307250e563998394872f1ccc1cb523f8e4a48fa2d5c5870b5516be2c385ae8e931cb43a447438e5a1d0a9f6c72527d94ca63989328a7b700e49ed53358e624cd2974c04b25d138f6129824f1c791e163c2800ea8032b5408a8c66a7ff031c04c93fd813618da082c063020a1ed43ca53fb8cee456a9fccc9d16ee0aac59f440b8816162c1ef86aaa7ef05ac0b2809101714fd633285b6a7e70f7420453f181360322669c24107820a8a57eccd30a76150457e4cd395e614fc66953ef8c8a070412b53ed8e521c9c68953eb8d7e139438e53e99e1e09f48a453a38476057c13847238d7e4e8a390c7210d221c8a9f3c429085a0f829c7c4e7271d4f9609f813d0e394f8e38c871b028a0db29f0c6bf09361aaa9efcc97080231aa9eece7d08da3d4a9edc069003a07729ecce8508da3e729ebce8908da3eb29eac04900960d2a9e9c6bf09c61c623c8c7250f214f462c086690dc207942db474f8e4a1d3a9e7c13125414f3601d93c4a7971ad4321873b8e4a1cea403c6e3022a2354403831aa7931b94977480190021fb645f87eca78f446c7cd82f523294f1626f84aaa78701bc036856d03514f061a68302a77f00e4360924aa273079489c473d8e4a1cf291cc23524714aa62a089c68e9f1cec954874e908f22fc42353bd8a621d3240cc03702d51e463c88818a77718d423253b985ca1aaa9d8c6c127614ede395823507560e029dac0392495223e17c888f117e20023f5c88d11aa1faa9d9c7f3103d231646a849511894e0e2109382a4a3494434753b180720b4c1b28308a75f07046d253ad840e36d29c1d38300c54eae0368071057929c653893a9893612c29d3c2db06854e9645f888ea747137c25753a18e5e1ccc14883cea73f2afc9cec3bb17b91e5e466879700c54e6e42a819b10561f52545ca8b00c54e6655683b3157d4d8e03193630385218e466886309b54e5e09e8080a72b0a2c0fe5393a6ce4d9438e539190be1efe46c87bea71f13a4040538d913221c29b2c14126c9230e47088c30d1d4e2e23684bd144d4e269c48b2b073a2c8a9c4c39f07422e7a3ccc79900c54e1e43087b591b61ed29c2c41d09b54e0e9b48794a703218c466937f8fa2068a66bc7310e5e335a9bbc0f30231335e2a38e010e5e335c67accf50a36147428f8cd499eb4ddc672852f19fd335e398872f26fe342c66b853b19e9)) (q (ReplayFast.packedGroup 6 0x1f7c0f4556b81ca55aaadbc0ff0d5556d60148406ab6703cc08355b18e06180aad7c083014556b60d981dcab5716840ee55a98b46180aad3c109000e028aad2c5bf0bf90c9e19983270d55568e19c86aaab435504083559f81ea041a440c7b1110156762089464ab3723343e0c7c12b331ed4083559780be01840e3810d2b2b1f743dd5593862a06b40f55583810a560aac8d3690f59563e328863704c216a2ac6cc871896144c652554f8212553c08c558b84ee031aac4c2d90059561e04280c2ab0b016c03082530569560e06087ad26d20292ac0c14f0f921e7aabfc08f01ca0322abec6a70d360d1aabdc6830d1655e69649577a4760e02abac22303b955ce3669571860e0c2c11281daaadf03bc92f532b80764caaab6d389176e2cfc1cd8c1caad7023c05c5569911a1beaab3c6052591559645088ce8d0f1a1c1c05563811a0302ab0c0e101ae3ae2aafc031006a00cc7af555d82ea03129d0c0e905224e84929555b8656048294dc4272535556644688f0838706b40e1555784c6076aa9ec2db2a79555609d8120aaa7039c06555518212553e3da87c0aa9b19b43aa554b83023afaaa4c627072d551e16d8344aa8b0904948554384264c92a92c2db07865494a9355418f4a1ee2a9fc075058954f61e0953b84820e62a9cd39109b154de3688750aa6b23d44565225878a4892360c6e90d8154ce323873eaa6303e408f552f85960c6aa96c23129b1509e1b29426aa5723d447387530ea2181433d8738aa53045418d55278dda0f0c3b455258c5a0e62a91c3b51831548632a8742aa130b6c35546c18d825422a8ac8750f1a4d1447a9514aa3f08bc1cb551d8862180aa8dc1c10d721652456c3bb115954661659370aa2f186c1c45515876a1d4c3a886130d0e0e22a88c3bd2a21544e1ce88d2aa2319b43a9542785a6509a46ac6ed0cea2352a87c6d326e1543616e81fcaa170ec411a88e0aa130d9438e55078c1a1d02a82c0d90151540e0a68386aa031b94a7fc4df0e3153f633a83c50edd53ee0eb830aa9f30b54a4894e0a9ef088c16254f5887219bc239481190161a3a3fcc7f910220d7aa79c7390fea1d42a78c76b0eda1a7ca5e52eb8d7a4baaa72c6b70c92539265bc647196d53be372876aa9db1b9c2e654eb8cda2e5aa71c2cb0d6e538aa74c1d70605539e0eb85a8a6874d0c18c54e587421d02a71c5810dc24dc2a70c2d50725537e1d68c36a5f74bec3a852fd8cde4bf2a6ec6cd095d536e119839f11d5536605e866f0509535e0b681712071535609192f901f60e4aa69c8a111b9534634488aea64f4c9c0cc54cf85a24ccaa66c8b30989532e3579412a63f045498f54c98c6a09c2a63c1150dc64c7aa62c2d10705530e92b8382a98304fc09054bf843e0802a5ec62d0721489633a8241244952ee03c83f6a97301e40d454b78d9a12b2a5ac4ad095652ce36483f6a963186c27e54afa55613e2a56c14106e952ae1f584a8a95302dc0b554a785aa0c1aa52c13b0239528e0eb94a18ca216ba96ec15b25b9527e21e9478a93b056c923549b84660b341c354998caa1d22a4bc34d0df9525611d8390a9270b543555491872e09041e8548f8cae02dc2334a8b95161242a46c3f50955522e477878b0e71522632186b50e71521e04c80cca90b08ec9485483848a520612382c2a8ff0504040547d887a140a975c6e725d550362f6940ca8f71bac3388766a8f3195c05b8462a46748cc27a860b0c221ce43fa874ca5d717b49755477817a3c3aa35c43d25ad4bae2e285cb0c3e19cc975946b03f551d62e7947389961be2a38c7f50e7551be33985c4a8db06cc0ec546b835e16a2a34c2cd28cf0e74a30546587ae101aa31c3f509614cbe16b932f0961518639d9341070522ce42e88b2a8bf19c4375842908621712a2ec6710dd617342e282210c05516e0d3857ca8b305b48205457a1e611b47645455844207eaa29c8e70e7151460db81faa89f4b7c27a544d87ca20dc031544ba4721be4a24c893119d511e46188eea88b0d341825443812e031aa20c6bf09c61c72a1fc78b11a150f609e811ca87708b42fe543984760e5aa1bc22d0c01226e114836c909310e424b889511364b7c424885d09fa11cc0c084c8a86b216443754338ffa1e52a18c241072150a6a1484f8a3c743e4828817723c550be04b80cca81b193ca06542d8f2a1ff415c542ba08212f48f25429a5561d02a13c6c1060d509608d87bf0f11508e36485a6a5af193c96b5421812e4cdaa0fc0970191507633a941b8dca1d9aa0cc50d086e2302a0bc50d2729505633a876ca827144ca08c6470e71503e32786c9281b0fd42d3540b8c9a4ac2a04c6af280f191c28893e125561ce29ffc84710e14fd63298742a7c3125c2889395886e13d29bbcec902ee3a929b2c22303c14d7e11585fca6b310e427a535781f204729a3c4cd0df14cf611a8388a66308ac300531981d2032a97ec231115d4bb68a985b324014ade09a92a0a5671cac9ab52a78e4e4d1a929c04727fd130e2c084c289674f5425947f185561fc2304c60924a5490e070935ea4731b7c99852258e5e4c6290fc04d243d23b6399922491c31cac92148db8b024fd246cc73127c1235639792ec91a71cac91c48cd80824dda465c04b272923261149364918f1cac9ac48c18e524cf245fc049254d22f632b92b6916b) (q (ReplayFast.packedGroup 6 0x56fe03b807506ed54e603e807f06ed4e4608c939109a9539e2e88c948f431e840cd54418c3613ea441c8830f2950ce2c4858b08114a7e2848c76870723bc40d838283431e5c0d04ccda8660ad2542c30d053d26164c28af90a762ba24c2c53f0a8233324becd8b1b020bd46a04865845a0db240bc875268a0e0a2e1c6c30e9117060ac8155005912be32f86d12591102e36594e686bb0db41bb830f0de654e408d40538082014c75241f1a53e1352029cd3b1a7201140218f1b1db2102c2df85c10b862a1402987192c2a1c6a029cd391a76010c76c80451e36102c2e18a852c2216fc257897d00a63c7c949833903e256ec2d385ad0ca25a82029c97d0b1e12bc0218ed92bea3bec69c8d3b008a3c6c20585c3150a58442df8f290b62013c02980510dee17a44528887102e2194adf811d061e0d724bec4af00863b64afa8efb008a3c6c20585bf1e520c34767897d130a3c7a935c1b705c925f60218ed9095e0c347678d391a76011478d840b0b862a14b0885bf1e524a4c19c897c950b011478d80431db2102c2df8f290b8612bc69d8d390d321afc36495f5061a3bec76796a71e3e25f6add897d1e21102e25780431db20124935833f06720cbc77d80431db2011478d929b1e22102c35f86c9061a3b3c5428f2912fb1644946897c950b0884b54440b808a3c6c94d8efb00863b6469d840b00fe10a421594411e3e2a14b55c30d2d425a9632885a6950b3ca47888ecf0b5a2a12935c0431db2011478d8d3b1a725a940ff80272d5649ac08e56ab808a3c6c0218ed92d4a07fc01392931e3e497476784af0d7e1b24afa8efb2d4e3ca4b54c42b0bfd5a9e35f89858dee2612b52c0451e3601fc03d8409005204724c2c985251b0bd474644af8d9a010c76c80451e3634ec69c928d095e04f409f926b1df63c7c2df86f71e5112be25786cd00863b640228f1b1a7634e4b53833f06724d54355528da51a27f2adfc04f00a604ec09f8ec91e3e159c26d528d895e1b340218ed9008a3c6c69d8d392d4a4a34b53813d027e1c82257c0451e3610ac79484291e3e109c03e86cd05ce010c76c8003009e014474684af0212127c3dd811d102a0c3c19795bf1df52a1637b859115095a9e08e80292c22170c20456a580920cfc19c832f0e3616fc20541a18fa20682b51d6110245568e1ef840ea4d701f403d840924d60f7c19f95a2ad4306bc0ec569f83ba0c3411385c6ad3b0b841228390ad371734a2a85c4ad3316bc11385a696f7121c23f8b7aad2f195c13956318d6258c2b4ac7010e121aaab49c0eb08c55a460739442ad1f10f4283568d892e13f2b45c3c324395a2636e92c8ac3f587c4675687844a0782b42c6e906895a0636d84972d015a0ea38874cacf3125cb3c56818a1e48ca91cc581247146b61a791acacff04ec08f567d8d5213fc9118398acf74aac27d56798a1e59de39c92ab26b150fe39c943f0df159d616586e3114159ce3769508a8a71e3431e9452ace3009c0fd544b8cc216042eb944aacdf04f4090566d91262372b35c07502394ef636d93bca6ff1e5c9bf56698dd25422b33c65104e159962ed86f8acc70bc42ca55098e665422b30c8f1111a1be2b17d2292671562611c823d2b11490636492408fef58bc2ca42b7842e036c05187f7056d597e06d82b501461fde9b487f6acbb58bc37c565b8df251242da565985b20c2ab2bd2c90c260e02b2ac2db07210dfe30b837f118522c645788b0aca7234437d56518a8a1d9ab27c22703c1593616588a0ac971a7424e87192c9310bc1fb56478d0219ec33f86ad26ea216418d84c5069a132c38e44c38802130ab22c72f0dda590e16986aaac8308cc1c0563f8b9e58f61548678ac77173ca075639835e07eaa40c6a92c1252041cb5637887a11041fb544591e623c49d2888d0b2a1bec0de9444ac47588c479563583ae194413648b9911622e2ab4d56911e158ce2ed85952c5e1beab18c5db0b2558be44588d0ac5b48a4964562b85b20c1ab14c27504e2072c11e802cac4f126ca5b56258ba2164ab11c8a70cf1588634e871eac3f48a43a6561d8d6e0e7439d561b82b64ca2a73c65129cd202e9e881e5113a202c19054518be651442e656198302560ab0bc28103cd585609e87170e1e1c1c2e3832f2c270474b08c0fd01f61aaab07d58b0f11583609f811ea9db03cc08444678bfa53b4301446188ce1894230539b81c24e6c247560b85ae0b741b6560985c209141cb5607821258161ac9603902a1eeab00c41307aa041cae983e4906b1f7441a55ff8b6607a2afec02300560fdc05c86c92bf70734afcc6510b5157de00080a4abeb04f410f832f06e5562e3ef958b03cd57ce01780dd0f1157c6313863508c557be0a080e7265557b636585aeabd701140209048ab7319c43b747d7ab721f5aaf4c3e5106e1ea2af3c6012bcb01ec27552eda5da484aa9fc07b2a7d578e08b800d03cd5786ae98106abbf0b14114822b0e4157762ad8557241d576e215840cabb310f49a555d78d221a7425655d58c3e18ac23155d3906e1ef2ae8c14309d5573e33b921aab9b1c5c30055cb844609caae4c07f0589571e377867303f2171aae2c6250c6a09b2ae1c6c70e910d261088033008204ac992434186921a7c1a055c1845a10c438b8602ab7f1bdc1ad55bd89d61afc37386aaab77129425386aaab73) (ReplayFast.packedGroup 6 0x5902bb5c34f0dae1beab85c5812e155c0e09797028c6718ccbd3548b8c7a522aabcc63d2af15ca60949728ab7b5854ade44d982661362b84c4132e115b9610696e4ad7f01a4b5f56cf825e5b3ab25c4a52c95581e0989606a8a31a7ca28544b8dbe512aad8c42d2b61563e2c3958e909314dc42442a583020a920f6c20d03d9150e0468542ae871b44bb556198ab25d0a30cc0d12c310dfe30c837eabcf10c4af3480b8dc2202aabdc60f2af51fc633187f0af530b44bd4569b8ce25a6ab44c65f2d115e36212978caf1704c4bc556ef82625bbab7cc0d72df1046609681188387081c0e156cb81d25b2abd6c12f020d560e0689582abdf08b4af755ff841a57faae6c22d2b9954063ba9500af3b03b4bce5791844e5e42ad5c2272b555c1e1129706ab53089cad45701885e5c02b18c63b2c6148e63339238ab0f0344ac355578446555aab0c0e32ac1556e09e955aa81b1af4a0648db8db2236a466c1271199232e10e88ca916b1cac45a5639843658e2029c03f00a556e637595b8a9471b2ca5157ab8ca6489a951c1af25454a2601c9288af5308cc1d78380ad371bacb4d57a78202027c0ae57a582ea05e477b57a387865952a45d48b2d11524e16c9492a6a310ec9a88153072d55e6a3896888c0b18143069578af431bbc2e6535b84524d6a2e4c6730b915e7e1fb802501715e761118263058d4a66115860289af230c402831889a70ca494c405f89a6017c26b47898842038c3c4579b8d9216b2bccc6530e915e5e01180b8838b06b40e257958d7a16a2061c00b01854ff6121829b27f95e4e114953f06e95e462d181dcaf1f03d40998106af1b04e437b84da800b00d44168797000a0f92acec0e9288540aeace841b20555e2e17a810cab3b567420a902caf1351742fc578782de5b1abc2c61f0c5a09b2bc1c01f07ed5bde04f809d0c6d524e16b802ca5ab00ac0ed527b8e66524a924d43924f6337e0ab815325a9335634b869d0e392bd666a8aff15ea14bc5834cd599be335429b8cfa99bf14f42998cde854b5bdc07b9248853b0a94316829c850b198c14257818bda571a2e1c64d0b855dfe94886c72efb189c3a4577b8a9e141abbccf1d097a3c5abbbc1cd03755dd647293a50b315dce16d9430ac4b18ecb12577181ce507abb7d6df2a621422bb6c63d2c395dae3579682a3fb3c7423691fc8f8303cc3e05769824e56cabb3c13d06560472adbd3692e89040608095b6aecb1154bafc0852ebd5d8e2fc92418c9e49020f6c28103d95d8603d807703515d7e06880a484c3098431b575d835a079abadc03508364c923d0c7a101495d662148080adf30234b7c5757a2d20c4c8ae575581f20582ba3c7610a9907b62d981ecab7b10a40a1856d2b7a1022af4c4532bd25d1aba9c0dd0f315d4601080c884eb10c4ba7426b84d6189c13a5249a492045aba7c1432de1566616c928690c3168c25844d989b25664430574d828a0dd2ba5c1452e395d260ec96a503b95ba6215840691031b34b74454381ae11bc2ab84ef018222042a1574781ba114c0525745810e0292ba1c12f02f25ca26d5cdab1db95d0624d8508ae7f050c6d5c0e703511f1e40a87c68f83049c3e08daaae7b03ac0d4573b843e0db2b9cc0e701915cde04280d101815c6eb8d972aae6b584408f573381e65cc608387b50f9e0662b97c4ed0a915cb62148406ae571f3c0d1572981e65b3ab93c45107c95c9619683230d555c8e1139268ae374da4417971aae431bb43b5492789361412492c927124a0202b8fc4c12da15c761168376ae37115c1f2800b01495c66009801b01015c5e008801901010c0618082ff0d55569e9b495a6ae2b04c417992712c07580c086571388ae0292b88c07500f213aab87d6112c195c361ec83f6ae17230c44a85b8ae1301141ea944cae0f0bfc0ee5705825e567a04ac093012a18dab81c03103461f3c3e887b500071e5c0018106ae03168c1fb56ff81c2035c75d56fd850202fab50c21b2d415bee3e88198adf311b406056f78302558a3ccc0310f315bd6018813308421e62b79c13f2a615bc601b80eb010120ee20983d508060f94417883a823312f408c56ef81ea0bd408456ed80f601f42df8600add710ac2df93f2ab5310bcad456e98b420c32b73c795102a0d62b72c043083216cc3ca87e503d55b8e07a96e18266041c9c384d4adbf03f408f56dd81f24a4ab6dc40d081e01e401280c6adb3050cb6bd4b92ba15b5610381ad038d5b4e11682250b515b4609380f3030a566ab67c19b252a041ab66c42728c95b2e14681fd0046031ab64c035083a4c92b63c08d017d5b162ca888b11295b0e63e85d118fd5b0604b92d4ad7f011c03282a705894e7e9cf8c1f17e60eb456d539fa73e0ebc1da8aba9b9f0ed45594da19a9a36846e782f71a915af632a96bb8d2a1d22b5cc45301ba02a29d6c2f3026204226d5c0f3022d32262eb8c88998317446604d9f9b3e4eb46d541c385ee070ab5bc7b9020d5a9e07296a6ad6b00e401b8272ad67204c1af56b1810e028a6d2c5870b1a55d26a6cda51a9a0bc46a14da585e60bd46d256af86160dba6cfc213041a367ab56c0330426108c0219363835a4d8ab54d6a90f25569e3da95a6ad531ed408656a7811e031a6dacdaf1b8608246da4daf842e08346d75615885250ca3e2c7c5023157d6457881f070d)))) (q (q (ReplayFast.packedGroup 6 0xd3ca9742bd84760af2a38c60528e160d646e8613249e4ad23f8c5d703ca1fc2b16c2d1071151061688729029a62e4c1a9440aacf03ec091460f844a5e12303d5670c0e183cb168738aaf3197cabc58a384725e42224c63d0e71096631f82ab08920962a69c57f29a65222bf2c03b006e11920cfd8a3095d06760ce8057033d58febf2885aaa0f08fcb1f52bd90361e2ca8383808f131e143c448b5916a4af49e858bf8cbe522aa20d441071159762ed965d2c61606e21a981ab17b0884100525183ca16da470c61b0c2a494447058bb869e467aab3c72511864dc447788e32acd62e61d682d1029a21d2c5bc5d70b6962d63689316b16749349de58b18cbe4ef23f5c7eb27dd62be16682fcb15b0ef496458ab876a5902175c59505d61beab29c34d2ca562a605d82a6b14f0e1cc52d24f11110a161558284b0670534395950b10ea2074c1984fcb14723bc40d9640b0bf10e4c2f58a18a921daac4fc62d04e1559eab387388a170564221850ab13b07cc14f589b8cd615043a658999b0a5a740fe4d158bb63452c4bc2cd29a65872c4ac63b115d5fc60b2816b01220572bf7c1d92fde5fc2b65c21d2d95624e1d89512a9b308cc1d882ab29b162460ad943885bf0b7416f588fa39e476c37b9194b11b00e4185588b8d3e1dbac44c8e72821621e3c08744aaf71c9cabd56578cbe18f4a38562dac5a2372abdd57b0d1e4dc49a288f12cad55ee30b957ab10b3c0c0be90dcb107087415e53118e5e19d498855c980f25722c40c72f0cea49b2c3fc15b244561f63768768b0f74764781818f206961e605e853d1e3961de16a9430a1c33c2481d817521c1554611b9304a4930b5411d9249117a072c9a84b5981e6049caa84b5796ae174c5ac5875828606a2bd1c23b2f4550c61e29430ac9b1b5cb2658738ce21712c38c03b007216baa87c5812a1d61be3db884eb0db524c355586b8b9e61aab1fc1f52c7d61ae1a6871eac431a5cb10586985aa0e5ac33c4230f2d61962fd9530aa531b8ca9458638dce1712c30c6990d3e1c7ac2fc66f115d6176025804d0b99616e31a826eb0131974c04585980fe07f2c2bc15b2f8d4dae9b5848eb0ab06bc0fe45b78cba175c36985b6b0a70f0ca42585182ea066ac27c15b30094db69b6819a8f43021c06c87a0aaa3554408b584da52a066ac25c5d70da61bea2d5c64f0b555fb61e197ecb09322dc33c485d8cc219e23cec6df0b0210e4297840110ba1e729dcc02900564ee2c23c0b72be24c12c22c02b07da5a6216fc2df0059610eb5086ef2d9a172ac20c6ef0b9560fe30d8384afc3571cbf09220b07b194cae1583b86520a8ac1cc07d00f6180a8d1c0ed234560de10f829cb06b207427d98338c2a4dc2c18c0b72ba95f2616b97c8b05f19c437585c690eb1cac437887526e24d1430b8388a35f07341364ef5a35e062477a48498802212491c582d8a8a128ac15c0ad02cd5f2611c97c8b053189431a8272b04f55fc0b35825847e07d40dd5823807200dc135437d86fa4dc2c10c675078e487265fc63f0c7632fac0fc02902b953ee080815c8d971b2ca7d55198dae5462c0ec0ed0171606e32588aeb03308a415e5817839609ca86ccebd1fba063c86c581581f25d9a1ecc3d908895e967618fe7031e43f2867d7a5219e3f6c0c78ebaaf4b5e94811817d1d2d604e7958f55031e39f2c08c16d2031603e0bc980d82fa3a52c05c07700ea0dd2c04c5d70cf1601e8b18ee92ece05d4809439584820e52c02c5050a0e1aa431a839688b7116c22e8636aa770f14a9d56338c7658ca45cc63b0bb658c445c8678b007187c315845eb00308a41ba57ff87c658c2bfec3e308bd5df6bbe8396aff7198c33c57f98bda5dce37385c69b8305ac07693f69b0b0f04bb942858fe619043318231115e0a146c2817d1b815246a488392afef018c42a848eafeb173c0de85a8a353087c0fe48b7912622da8d1c22b058d34468d4901f0982468a46fc8df0c6a141a678ccf11a2214bc681429f853e4cdc15357f3804a0322bf8c6010b515fbeb4c807f085e07642d457edacaa18b490e57eb88c2118c01d843a8b73199c20088490b715fa62d492350b5d5f9e1ba830890bb217426456998b5e5a640ec57e5913216e2a27d3bd092e14c4a2788eeafc722a445b57e1845a10ac30157df8fe62022beed3a5114e16541278678afb704f408f563f8ce60a7cb1f85c6afb3173c33c57d7a85e033404c8396a6ab571c910842b26aa49f428457d58c264b22be9c6430d6a1652251d7cf0b82141428384a3088600b2be8c1f703755f3e25084410a055f3621e80b70cae1192b57c43d259d52be21b8511295e5222182d6af06095f2e01583df2d355f260e581baaf8f0b54a1c57c5a74a1144b1857c38e764d0447557c1847609b2bdfc5db2f7b55a425755f58e5657d2bddc22d0c05588e32f863b095e176cb1157b9aa4e18b4bd1533f8ce6571c0fc85cf267d5ede11d9654a56714e40a687530ea2184c308868525655ed691096e92b8d5e9e35c85db2ed555d632b96972aea09c2a14c4370a2250a2b62c63b0ba25b14bd357b3aab212babd8c3a104620aac91f93ef2f5f1fbc4745471a8e24b229a1c63d0d6e1b4425785db11e623c447793a5111a1e2c2ca86fb05e21cea370c6e103ca4d0cbd35513ac3a4d04a8957a78ba24f42b20c2cd0736) (ReplayFast.packedGroup 6 0x1b2c1f79588a6130d4464f88eb26123242b29c0f30f3123ae1a88ca5087e2d043478b7907560c3c1bc83cb193e0afc155916906a2329421f8b410736170c5dc965319211a3e1a886f3061e1a3c39a877b11d60dbcc3998f9232923ae34786af06a2327c31e88eb168208cc1cf97c315b523ae3478351193e1b345068a0b046e63dc6489309069a23ac18353098d9a1abc36b9633037a0c2c475c6a931951a3e1a882d10e561b5cc7e987331f663cc5a08bb9194a32441cd82330d661b1432688eb092a1a743478581193219cc98485cf31e94c2696396a10b8d1a3e359868f1186200c46897f491d708cc1cd835111d61b1435986d7261163ce1a898730dae1ac4c799633168207045dc58fd86a2594c65298c38b863242b29c6cd06a20b4439586d70afe163c3588c9f0c0a630c24a86a91186594c18358fb86a210fc65257f585f25fd437d58f9873a2ee2c65c3510dae1b3435798c3193d4ace1da92b28faf081c3eb526d8e6249b2c22c64f3089150e0c48542ad03147cb4057d18db6632a65fc63d197d5c1e16e97d0aa371914a8d55ef808e57baae6c4312b99540635f9500a5cb06ccb8348ed82b60e5c34c92e511d9583e021960e86bb04b41ae54458d625112997c699265d223e1cd888eb1ef1944a5181d704e61b2c1f780ad292563d637d88eb91a2206c4758adab1e70d4464f58e780ee180a447c6452a36070444757ffa74a5ffac61d4b70962132cc6158e5825e1e62c6ec69d0a05621e3158502b0e70d3c5dc581b8caa4ac2bdfc6eb30e551f62a2947ca4e71d9c939876aaa9f08fc1e45475836a080aa20c77319394f063269870a76f01c401c806f06ea0c0a972c6250e912bf69a086068f1f1e3c14348c597662d6c1558b228d8f0d3c5ad4617875a5102303c2d1276d181664885db193d13c6079954e86a30ebc36b8351259219ac2578c5686a31814358867d0d5a13c41a888f30e565e642e18b37188208ccc0d8c528c0b0d4430286c709e20ebc36b82d10c0e170cae187450c7223bc40d872b27822cdc1198389028e05942b8962715a2053463846078c0a0d44363874b0de6621a302c4f106a223bc40d88f3274a23c41d786d705a21b1439592270c9a18144628b3b2c822eca302cb372c822eba278c351087f19549134351875e1b5c168837915fa1814c6e835127121abc478888d0e5613c459b843f1666181c59683f5281e51d4255443f8d9a24b449886af11de1e2c478888d0936589ca3984b1099610b459683ef0dfa504c1a68b35060613840ea81cf01021704c7a435195fa1abc477881b11e20ebc36b82d10e5610fc1a8860725ca13c462080b702d2051c1c4861726e2125c63152e585a21b5c1d786af087e18141ce88f126ea4b945d789630c86639cc728bb286a32bf421f83af0e961b5c37982d10e560de418783510d9a13c4638849b2c4e12c421696370a125bcc1e68ad10ef6410408a8c6289e31abc32193c086a32bf421f8605073a0b4436b83af11e24dd497288ef0f162ebca448bb32f7e0d4221fc605073a1abc478888d075e1b5c16886c90ca261c4278834d29d2259cc798607174a49041fa80b728e60734232843f058563ce16886d7075e18141ce84f1069a53a435788ef0f1623c444698f728ea1b24c7958f78d921944c38840b0b52503c2d389671756074c0e68ba507de126c2e09413175a21f4c7ac1a702c913c636486af11e2223437e86fb0996173c205940f174a191c27898f3975662ee24d84acad4b0f5c1fb4afd95fa23bc1d782d118d6125c2989517029a2b62a8bc81b25be545ab15c6c92d492bf663c98bb11e24dd41d7874b0dae0b441bc830f18d6321457e83cd15b2045418d834d069e2edc36696272c564a4c820856b207962ee63c83af0e960de437985530efa0c3c1e698bb23d2589cb6c856521cd62ee379830f06de62ec5db58f18c7e2d1ac77c2532cbd606e335981ab1db1cc42c4867324d963ae23f8cc49687143c2898b42a7831b342bf88f311e24e944469371092a52dc25884cb07c64f02c74c3f52f9951ce364940f07ea173ca3984a8a7774eec98253c18b321bf40de93c0b1cf147c28794f2af7f12bc478888d0ac259929c8c12d27214b960218041064121f636484b1095a0fcc97243518d5e62fc25788f1111a23cc9d286d72c465efcb1896652f8a038c1a983512d9221f428a58e5875e12bc478888d11e64e9436b82d10e5615fc35896232f7e58c4b32937101c60d4c1a8841d092e07c2c71c4ad096213741fb5517aa2e13f2c70c1af2f21637e1fb84b0afab051c99446078c8e13c628894f32822181c27888dd2452493cbea58dd873e1812462c88d1189636e3158464b1ab1b1c3a248c58afe1ac446298d4aed71accbb558d98e5608cc32088aeb1af121424481f0b1ab58c4b3283e3099612a2b32c6b12cc932a623f84871951500e21684b0a567500c91d92b2b1a74d1447b88210f1a125c29887550c23184427e46058dae1abc30258d18bae48e23ebc1ad0fae071a984d3090df9633e29d8c5eb19b19ac29a8754b19719ac29d8754b06b038c3c9460585a20ebc302873b306a51c2c64c2370541631e03b807506e5097612e82650c6d5f56bea8388aa5b0aaca9658c5815e10fc23143ed8c9e10ec1f6802caccf08ecb3343ed87da117ac61c3e32cb9630605e94f4aa5f)) (q (ReplayFast.packedGroup 6 0x8b421785feb34f34a46c382511b01669611081fcb347546c43f88e3247d668638884acb33f62942c9596b887265aaccec6a50d2a12c2abec5651be5337e66f839691971a6c35385890b1a0d14465957cb33700cc108937eb33310c4233599781be4c8accac0e50101664e64c840118b90be6166839d05f15aee31096bab32301e403b85fcb31f2de41558b409b8f19dc6e3479d892e1e72cc6cd9b0cee361acc5c4df0efd200616686b9046607049f7880105f166263528695330f10b42565985800e5eb2b60c0f92d81660e38e84310bf906660978198b3033e8c7c1827f1d1965fe21b8439187160660779818a48b18f4922597d96d60aac599597ba202157c90b5979a202159c9075977805607dc20452039e4211b4901543f8d5e50facbad20708da3c9acb9d2df0f16505c33f9410b2e319c4375985cb25b1924c96572380725c8acb7c109001a071a51dca3b147200b2c69cc9f31a614fc29d8aeeb1a72bec2a08cd09f5712e47d558a995aa315c29e8c66b07f1ba446c57e588aa11bcac15759809a5d62befc6350c4e5f92a67c15b24610a1e99997df050d4e360f198a8918310e4460938d257d4f3e09e9530a56b23bc40d88f10ffe23cc3f693a50c8a08cc166839b0d720704a8d92b504ae0be4c9b82fd0b32107c10b93cea4b360fc92c483f826a4dfa061c0630f2e20fc3d780c308090a0e3348282a8231444a0854078a7a045482452f1875a533a3aac4390d1e4ffc23946138d6e501a1c4c531092e634ca8b838911de184c3aa48dba5e24b6446d596d8db614fc3aa52bf8dbe4afac36c6cd0e6218bc221986cb2d714dc27c58958afe6252cb4c0e90589659e2bf864310e64f2a3c8c791070d64be47493caaaef08d4c9752c98b12161c2ff474f8e9e4b243409576a5934b2433d874eaf530e7cbd453b3875e5a22303c63d0e750f762e685c707ba5ba2121c6c90b0e1bb43978627046e090c16196450d565a641f782de85070eac30381e527660a0a1b9c22d06e5659611381dab2c70b841228398b2c31b341858307044a52b2cafd03502ea3c0a777ceef02ea405acaed2ef057d656e1f784b08c2348a498184970a6218449de52bf8cce4afacacc6db2d0548ce24b85310db648cacabc221068144e61db9138aa6b1e34a9a5955812200b29beccf526f9147628e8bf2afcf1b34038803900de5f9aca9d28932a31734c8e85c6b29f176c2e98c92b29b3bec813817521a54d8e0219362aa171caca85594b829a540c34684f6b293125c0a684fcb28f0e7c46393412795649ea3d9926aa1714dc0a684393256207c438950b0d1a13f2b2dc6d50802199cb2d53478daa4d1aca2c39f1681650e31a845eb283153c281593f8a7a3172bd9c6d12f6564f61d983b917b964ee1dd8be4af675eccb32565b8ba6596ac9cc535181962b633698acb26f096c06d8256af8b5f14a275935899615f2991c13503464c8c1ac55598da262d4aac9664b26714b4a8859318fea1d4ac97c3b1070964b611883708d0f1d4c3a886130d0d64ae11a985e90eb21d427e59298fb6204ab1fd63f09912c662e88b18b24f17e490d59258cbe1d4aa66c72b05a2045437194cc90931b7c4245923aa7e4d32c90c53327c1647e4779510b23b10ac1138602b10f1a5c3488545310e5942c8dcad1076a3052a1fc6d30c7a175ca1f566d8c7a16dcb368738b23319ac29a874caad31b44ab498b4b22f31dc2ed8c70b22b137cc89c6bf0e39220e44185eaa35f08e48d759118cbe14fc36d874cb21f10a4204590d8d8a12c2c85c3eb2f9953eeb7b94fab21303bc1635907aa825da2c82c4cd241d640e2a092feb2034a6c25558ff84324dfac7ecf2702ea4172c7dc52531ef1b6c98b58f58a1e5222c65c1b5068d4fd63b993f4b11355649de55e3908e11ca9b1c20726c51f0e3e187e32bc561fe04280beb0e705d478557f58d761d0aac6c42d0076011c074935aa9bb0f8c2554105826603d4082535981da0b1a28ec51d194a0f2c60f86d70b86324435897f50d8a10fc5a08c9f2c6606f40e0924b177123b6c3f88ec8a3b147463d83cb183e283450592dc8a3b4d64c39830f0de60dbc28e8c4b0a221cd437998caa6b31474625851118ba10d435783cb183e0c3ca6e9359048261a456d81470a6e23ac27c535985aa144421a86470d5e1c945bc94a716824bf434488eb26b214bc63654dd8a3a312c28886af11ca504228ec51d29ba31ea28ec51d31122d0435783cb183e1bcc18784ed2fea56345dc86cd15fa492c11294ad06ea13842a88574ab1b0b2c1d0923f11c61ffc17c81bd0382490464854dd8796586c60f451d8796307ca6e83cb183e563464386f30e6a1df462e84ed0a3a63ce2a69216b1971dec8d958898796307c11d88bd037a1abc5068a0b0dae5fd49a88c912c66327a9a8c657047622f405b83f5039a4d4423257f5869a2bf4c3957c38d9a0c2aac6c735190e563428794ddac3631eaa53c3d129294c26299940695fb1b34a5348eb8f1a6222347c4970a5e4d621e5c3510d1e23ac3578b7926120f2c5a08649073e2bf439d530987560d4435782d10dae63e45dc86072a26207432186090c8e2234648849528e6312a1e5c35114162834ac486cd0d1e2de41d588eb0e6a0c3c1bc83cb0de61dec302930923da0d34181830703a256a4354860308625372ac4d4a331ee) (q (ReplayFast.packedGroup 6 0x220e09280e11aa215942c685872aae350c69e8883119636846a499bd0422351418a932291070494094999d335a35442b280ed168e111c216803b2b1a4d6c696804d02ea353c20a88829a37161c2c68db52aae367a66ec0e933ad33663e6819a994f56dc3c94c2d81ea1e62614c00903cd2d5e116932a96a712f426a4b518842123c9ae84d4951f05bcb7c497d897a07c2447c16f26da5e1a441cd2d1a9e11b49cd4831806200cc6a14491811e025c0b44125824a20c4cce86a50d2a12442b884ac89231244352869516a512460d485870b1601e45a84307828615c40d4412590621244cce8d33024a10bc44783070bd71c4ccd44307b33a20c42488d33024a10bc3528695060e668496443079b16361c10a80e31a8204c4018858b0b0e10bc1fb8047007618bc310858d0442089c6c1897d0086118c047802d01e204243dc9325286649fa092cd9b084635040928d2901ba17ac18381310266362cac68d94860f0c1c6c092e91b0606b40218d9b042600cc01d87930f6a220cacf8d7091074ba46c180e9008e025cb608d5b2c1e0c5cceb8d908bd7049469480dd1a82366c21183071b02084c023803b0c621884cc699a704de25040b196c1184a356a092cd41008e00ec2c3858d0b160394047802d01e2220c09281310266362c6ca842d2b1a1c541fb8d87331a17ac2a984ea9107011c2c5858d0076023c01680f11a82366c1838d81151e038c6c392e91b0606b4b53827716ae04243d987df2bfe220a5abcd411b020bdc6c74a8f9b360c1c6c0821308462a3c023858b0b1a00ec047802d01e21e646a04a8f808a220e7018d92860f366c023803b0c5e161c31085890b1a162c2118b571b1608646a08307168e00c40988d87331a118c07180e5011e00b40788c2d1b2a220c3798799151e67045404883885a361c071998d1b36108c01d85891852139494d80811b26086c02299b3110530b66c58d9b0d361a5426586f70e3e30a6cc68c9a96af161c2c6822503b618bca3c8b469517011c01d862f0b0e18842c5842d028a0fdccca84629063124454545eb888e366c211862f0b0e162407182170926213c3db88310216041c09281310102362ca19821f044a66cc6c08d1b0bd60704a3c8b5696a30fdc31786212d252a2e545999c969f1584b714a8b8c5e18845a384632afe34e22eac5870b1217e2248d99d09221754cce86a50d2a2a2c2564b4b8412094c13e965e9517162494d846f33be18842c3858b085a0fdc31784630ada212e07598748f830c543e044f1824e13c22ffc52926f117562c4929b08da364a248d99d0b1217fc248929b1b251246cce858925366674248862f0b0e162c21783f70c621a9c2c6869528f21ea46a7996502be5aec6d3830b1bc20e5c5a544918c5e1a9431886a70b0e16247018df71a9e1ea45a3844702be02dcb5d85091af637841cb85d5092233b460b839f16a117566748b4f073e30a2248c0310846035c01f85d10baa1244545884b02661eac6f89563031237d42b68548984b049cb294aed8b662bb25d0c13b03512d4e0a184ac911f161c2c4935e8bff17fc6cb85ff333a1ea431786310d4e161c2c6869502be5aec1cb8de71aa22d1ca3c95710b0e16340ef8b4b1b5117fe31783f9082a667431886a70b0e163444785ff0f52057cb5d83971af234fc5a394792ae6077c6b98b4b85ee2c965d08bcd073e2c925a3c6a50b0e162c34a99868f5318bc2c386210b16118ccc483f68bff35c42ff80d70c5e161c310858b08c634a41fb808508aa029421687a91b2a21542b0848e8bff00ec310858d0b161a54ac88d5b0e9217fc52085c115e6063c0c68d991b2236743b085508bff56446ad8d4101ae16342c58d9d0bfe170462785110a1e5da4c37848e8bff161c2c4806b00d2012c5a38a3733661c442ff488f8c5e1a940a3850933c2223c289850f194e51e45a5858719b218c4353858d072e55cc6128bcb03be0e7c9d7488f8d4a18bc0a385090c421a54447874919b9223ecf0862f028e105406b86a70b0e16242c6850d33c61244cf294792d7633a46768b530ba230b4ab98bcd03be353416686b9111d679e38a84eab3cb5aec65759e3828e212c3d596f9029a30b631886a72d760e5c61659e18d4a161c2c5869533c2111ccc3d98707ed6786352862f028e142420a80d70c621a9c247884b0f565be41cb8c0d029a313a701c5892535371e6e38e029997332c9bc59df88da37d2caac13b2a61564602480f932a94e2e38885f8968f3654024804d1ab64e2c6c94b45ab22028a5a1cb4716862d12ceec03f2649339ece08ce6b2ab16342c5803732a94ba610e828d25d1676e04380db0145676646886f8b3af0a44a2159d5849e070ace9c277285d674622a80a8b39f033c06459cd81ba1e4ace5c0e1033560d62109834b3930a4498c59c7808608343c94da582864d32183c6a70d2a0c1c6d259c584160c540f359c398e2070459959c18ba6174464d59bf808e012c15352d18cf24b4430359bd8b12163410e81fea9870534290850f298566ee042965eb37301f403f8374b36f01f403f836cb36b663c64f59b39b26360c2d98d9aaeeb190c35a9775291166c60a2871506e94e1e9c384da8a3b14746514cdf8c621a9c66f59af983e0eac5f959ad8d4a1a5425658a58fde096ab20d51b314a5902cd5cca531f2307acd4c5870b12) (ReplayFast.packedGroup 6 0x38e26a1c49b0076643269fc0370076118269ec57f26e522ce24b88b3298d2d165058b45121134de27584aa9a6700ec9d44b478c7a1cfa5a2cb45007612ac037806d006e004c00880711a6627749e6811f168e27ec69b816302ba126c2a284b130420324366898b06da433c1a789649a6f4f0c2b8982124e534ce01b855300de01b40d4816a9a5f4cec30d994a9a5b191ca144d29831206047f44d279d8a0614748494192824eda692d09905ee430a68dc6a909612d1e037803b00e612ac5a292ef29fa15ac2754b4580762a66348869d09612a3e831954b1fbd2a2e0a6881709ed2a2650e89e49347267c50e89a295031cd43c1493d8c86192449e4a5f810a03445a2987e945b29342988a668fd315fc45487e927dd289652f8a250a4a28b252fc5290a762922523ca890a7628c23f5d51b07361faa521c237058d28a6523853b145124d652185311269290e52f8535144924d62978a429237246c0408909123602049548934945718f49794a1d8d864f024b6c3b5059a0e74a3849418d9a0b4cc4649358a326084505491b8a3260844298a450a3260844298297852e2492489c04b00921aa434e834a90ab012c02386350c560a9a429c853122214ec48748538a7e15045134409881214e42a08a2a8813243c29a8912852f14f453041b5aebe11b49b54099808600fcaf590011d4202640da891b1c5a250414b864f251221547fa905b0812214c809440981d2620a14bc29720b610244b64297852e250448d8e2d036a026401f8ea100864004110859b0b3a410c7fa8453126a094480980e9058125b648d8e2d143a115482a42979282246c7168043200257ac94488551fea416c2048a81143a164414b96a52085250648d8e2d0132010c80095eb0cae194442a905b12820a5c2048a1c9283026432886572bd65a9482195eb0086400404c865110aa416c32b891b1c5a10242298a1c923706d401f96a71d412156110842b2b490a6e2b29702852f109c2299042836b40c40219001007e3a841469013036a026401f8ea100864004125824f04a63fd471692890c9e55aa0dac03f1d42010c800828d202609dc00080512cbe55fc716409b884e5a9204cc03f1d42010c80095eb1ada35ac04c807901360a5c14c829b207a18dcb7593f320b6571cadc840917da2a641dd891a813700fc750809901ca38b4074901300ee010c80095eb013607ec1009639036a16fc7fa826f20b6214e12884091281026e01f8ea1013203a403b807900864004af5997703fa16fc04d905a813300fc7508043200257ac6b688550131102642986772025026e809867713e9026606380250046026404d928b30b2102242ac03f1d42010c8008d6d1ad64ff406448538086400401f8ea1051a0874cb4483fab2a5bba3fecb790f530ed45b1463181ae5d6a310c215332d17fe17a8f988bd7176c32f86430da24c5c47997432ad24e94b31458d8bfe2892231c4bb01ee06149c8430b8dba0b441c4419d8522031a092c7b50f9e0672001cd3300061ea4cce4003800604942b2999d335a1ff4092830b2b221884b8287b908c61eb4001842d286655f4022813f009204bc018803b082a2a3c9928d37040a6652185d99d000604943fe812f00620c2ccd6858d0f7218c46df8d67008237f4b0a957d082a4c9410b82151bf617ac6ea463180061594092458d800604942b287fd2ed2359a231d99d0ffa04943da970500062d1c22384632ed2163431095910aca359a310c003024a15946be458db35a349cb798d2488c74da43da99850149000e185999d168e18bc31084631a6620fc001858d1b8618c410a8dd88b1b000c18584230b1a086410b8db88b1b34cc3fe97030249000e310883f1a6666745a3862f08c61634001863190a6011420a88548b1b0c2ccd6999d0c5218c42c4858d040a36d454581ff307607f242ac1250ffa04bc6168c251afe56446b7400390aa105402299ad028a1884185883f1a6666745a3862f08c604943fe812f088e10b401d80b524ea346c6168c25000635d4ac88d5e90ab66b40a28621061620fc699999d168e18bc23181250ffa04bc223842d0076162442980b524ea36bc001929b1b79214ecce99ad085a50cc6fb40038062108c33b8493109e1edc001483fb35a667441f8717335120fe699999d335a10b42c385890bfa0814113929b024a1ff409781a32e061f3c20a87b50ffa369cbc58dd29063037c0d147fdb33a162494d999d168e111c092830b1a8e037c6a784151aa21594418849310aa1f5442987fd0c4218bc231819d0346017409482b91a7a09dcac88d3f02de5a9c6964831861666b46a385870b1219dc6ac938b1aa90c2ecce8b470c5e188418584628d2b5504ba2430b81da16342c39557333a66b4216812500761a9c34a830b107e20c4ac6935b01c201240268d291a8635946978d5d1ac611b417b896c9a870494097888391065da2694c04d009600f4024812501c255f40928565082a36a46b38db3040e3092418c125107e04bccd6858d0b0e555c4188da1021a1ee46948d330aca36a46ea82112c2a37cc0228d41882a4c9269cc419264934ce07081249a530494070883f024a04bc2c685872aae3684465c10d11071ed4b95483fb33a66b42c685872aae20c4076842d024a00ec6a8856501c2220c024813f28664d6c0408d4f1a9208140228415107d))))) (q (q (q (ReplayFast.packedGroup 6 0x242635d87770e8922a64fd86d1115223cc453801100da01c4162806f143a24a433689f313ca18ec2ed86790556608c49648a9921224a230ec2f31ec517fe4538039007661c42d686392fb116ae366924a8b1b051c0b4406f80de280a227c2f10bfd113601c803b0b5501be0378d37089a00ec03789f30d7e12c424d858d089e63dc2438a48889f4b342438a62889b01bc69f8a1713e611fc507406f806e00ec230803b0956132c226806f1a6624d49e689f30cbe00e450f86af1a9e55642e7979b143101be03786c90d7e1b3422689f3006e00e401d84ab0996113c49a861d143e260cbef923f2d2e251230ec6c92ab234fc50c444f93e6238c46e888d2452113c3689665145a62d2227c9f30cbe295c9de8a6e80df1b2435f89f3007612ac265861d11ba01bc914844e8c3b1b3435688a90c0d11364f9861d089a1ab4366860728222754454c01100da00dc0388169058a056cc1193888c3b2374914803b279a113436484ab099601bc227ca5725a628f2037c8dd2452238c44689f30e9601bc036807100e61b44c5a966512c111364f9865f1a6624e2225c3a10c8e15fc0e0844f246e112ca7288e50fda1134457444b8896115cc52861c889f0e843238889112221fc45487ef11c6096c22794e4889b113412d4939939a35244ea474f873e1d3a484d8ad121124ce2198464925300444a549218d9a4ed240cc2cb1a79192e98b87f5089110d632f83bb2915005e35e85ac8027197c33c40119032004450184350d7e00ec00993a9086a005c35f893f0c7a192c9d889211b0a4e2411b96b50ca22792490d3cd0e761cfc35b89750a1e25c2009c4350d7e00ec038806f00da01cc48d8013125212ac25886a909362484039858f168a1d2c01c803b00e217f43bf85471451248637495c703f21c5cb0683468c9701c4037806d00e6246c5a288e511ba229c91493390c9627cc32f98f7324a24e41d48237267d192e5a28a4f31ee2a3200bc07100de01b4039891b168a005c3259339149e4b4c51a464b886a4ec4477878b0c95005e3248435276201c4037806d00e6246c5a297812b8e173c00b88f311de1e2c91f897f12f6197c35a97dd2795005e00b99a312fe63dc4b7401794fe63dc5264011903224842bf843527622d146a18d3f279a004450b8a1312d2285435c801731f6286a00bc497168a1b6c21a93b112d21c9c4789371059a36144d74011886a4f340088a49090e294a008c435279a350c2bf93b1168a00444ba8a630d72005c32f8a78802f125c21a93b112ea2d1436d807100de01b4039891b0e4e1d344789371059a36144db40119a8600442438a6a80232d140098011002a005c21b850d289e197c3358a3a9243287421a8b4500de01b403880731a8634fc5268a69143210dc9e68a750a1a513c32f8a7e9033248440c8a891265206621a86bf168a00e44cf89a3132a49044c789a10cbe352440c4933924227cc21a86bf007200ec49d8933150e52844a349339266279249dcb45140628e45a2843511de206c3c597a9247e25949df89a892672d1432f84350d7e00ec01c92410b5e194449c89331a9234cc49d493f807200ec53f85af0ca224fa4c8c041184925865238a4c92432484494d3cd086924864b08435168a00ec35f8921132a266c29284b1092a126c4cc89a1125223bc96f94171a7e263a490c9dd168a1b7401d84350d7e1c9c512899111e223bc42c92df1362248469f8d430962275424a9417137d248621a86bf007629c452d8b450dba00ec25584cb263e24824d8c57f00761ad4a44850f09621254354849b11866234165897093232d145128b450dba1d3433589c6930f1ad4a094961886a4f345a289610dba10d435f803b11ba48a44f9865f0e9a4ea42c6c58d0a4a14c4531496191ba48a45a2899525a62642494c65f277a206669989988c9748fc4b245038cbe18f4b414435944235542818a310d9210d44c38a870382351401c803b1a8d10d62818a210c9628c435686cd1aa2206449488dd24521b2421a4929a47e1cec1cf8960886b2d141258727136219ac21a92d3136a2934119892932cd26c65a2806f00da005c038807313620d444c8891b2f6a4ce451a4a39938e4b4c4e648199a6e20644ea8037007612ac0ad81630ada249a518cd3313aa20666aa8b451aa228844e685312812280a281cd551aa228845a2874b00e201cc2818a670ef6180c6a6881925c628c42ed8a3894cf00e401d86c90b5e19444964503807200ec28186c90b5e34cc328893a8a0735546a88a211a6e2d143a5807100e624b43bd86031a9a140c5334819950e176c54a4503807612ac24d8037007260a4281856d1031355601d84ab09961b1425886a9092a28746a18d5113aa27944f986b10afe2d14368872700de01b403880732ab2599448d8531119e5f9c4b7964d132935465108c9b08f228f26a4c4370a22513a510c037007628842308a1e94432d1401c803b1a9234fc50c8a1d2f361b2451085cf14361abc32f8d4f8da200ec25584b10996284c24d86f9311228526a4c037007611846a44a29a692486a49ac74b126a28a26a4cb450da235242658d4f119e599450d4d4f94262d1491492d3141d353601b803b1cf2114c8fd4d49807612aa4c3c6cd0d8a261a533ca6b0bb6299a69bc06f007601cc69b4d4788aa114c8904d45806e00e401d8e3b08a2) (ReplayFast.packedGroup 6 0x329e008958890fb004443e43ed80220fb216fc01105bd30b60089248984f0044c164c2580223702251c01109452d460089492968b00449ad4aed80224b722e0c0110b812a56008967c951b0044b144a898022520a543c011290129fe008932e94f300449fb4a7580224e3a538c011272529be0089366919300444644a6b8022488a21dc01108750b0e00882c294d3004493a4a67802249a2016c01100590206008808092fb04b44be4a6594ca1154229917494cb392c2288e4694c729cc52e8a4110922a4a52dce5b04a2446a222c09f08892796bb589e5119d295e10094bf04421c82529c57f0d720b2c4614a4f8d4a1a7435086972d4529360088cdf290a0b5439986cd13622bf42d584ad0d561c1c112832d2e992926c988606948f19d433881fc947b4ddc0c6817b1fd9045e0958116947304b425e846d16a128d62378557031e123c91797369467146cb3c479d8cce1e723e2c0450f8926a60be89a88f870c5c3e1498b8282262a225c72508951d56297875494631c94c964a2f8e4a659a1c4c6db071128b601993629453154c9be4a258d62596a510c729325527ee35a89fa911f01144474631807e18c23d4c3bd0f511fae11987ea90030e6c40043dd8c560f72424c6671091287e29994c6943b1abcb364a1b824e53b20cec0e903392866103975c942f034cbc34a1581a261fa509c6cd24f5284636696448133010404c4a0f8d9a56aa12cc61b04b1282e366944494070ec4c1949fb8e4a534a4f9c6b12cb927b6394985e93cb1accb2649dd8d6654624eac6b12c6518ce36897bc8c5f18bc31949cd806a5c224e3c04b2d7d26fe34b964a80730044218822b26cd000622980050f460294000800b007126de197943c8f8b03846a040c1831e049c07984c101821f124dacad9157e0e7c55149b38a522b6c2958c5c8a5314b42948ac887031e2c40d82cd2c3a18341c049b180225f1c36681572496072c16149a18ca21b241fa9241039a12c4058c01107ea127c161843b0162119242dc497099253d4423885a932b0d2c1a180fd2fb51d2635d8748930f41640c08f22926f0534a8a933a922b283448a8937132a278248ac9e1126e24544d0847f130e5eac21e977b028e527c0ad8a97150626e44da8942930f270c4f08477126f26844f08915003e01ac4878a33126e2904bd583f70936643249bc9b111de1e2c4c38a1109364ca40a3949d293e26cc49b89b5876a651a4d8c52d009a22b4c999339146e264c9108950934326844f089af88ee27224d0c915133f51ac4e1499588fe247248ac54d141a10244ca891514ca28bc21c899b1332267c97f88ef25be26844d4c04d009205d44d1c46d209126865328915008e0124750816d09fa125c525499f808e01240bd81771d41266e0338065035126560338065035210244e489950aca266602680471d8a11b48774995809a011c901498f81f259aca2147c384f608243e143098d9a0c224c5d5bf0351260e073925e92ff04f4b6f8327024125ee20a84211cc925d612999da911f1064226483d885a51923d8c02f194d100e069888e81831ec441e80c10016100a4b8c13105ea0d624b4c3d508260f9a4b2c3d52e4d252e0be819a928301e403b8600927b004434e871919aa08b4a3f492d868254341a249299f3a3e7c7428f691e6a4f647d0818f15d9248635f84ac91d3106c21191ee8dc304fc27545ff95aa13ee23c8ac685fb04e407181f085f30e6c11982cd03821ae432288e511c623749d287ed0ffe493c91b8257326e0be417e8387083e08540988c2c889b00ccaa142c18d9a5962141c48708f2309a039c821268a1e3447484fb0c161cfa038c26b04e206c40ee406f802202049ad822b0e3500ee0088049272d00e601a8453006f106ca2640158c3e18b413940118022250401b4011807601cc01b806f0022005403893b103f60a0c4f98a0b1296262c37282d1075600e41a686e113da60bc338871307921da201cc03700720c0a141c073135100ee03989a9006e00ec14194a313c90a0e496844d05820e7c14182c1073e24a416080370d9a27944fd86af13e61cec33182ab0bfe2392141c037276201cc3668039007627942d685ed050627ca226c2c1006e00e401d86392bda24f2039c921006d01b675c8281214900de0398a0312d226fc01b892d0022252c4b2806d0b9e11344f997b113c901b64f9892912d225940398663140626fc35b863d006e24b41d082ab25a100de008806d00e20b1401b80390cae5f7c137496f9e5247b4140915a92d3271c23c89f292c31adc2244947a2223e0c17b916e928b18f4c49493f8c7a0eaca89493b82f606347ec48a985ea425a3a1c6ed07864e9a160ca0300e701cc008806d00e222a435d87430caa0b044a5892d13e60aac0398037007224e68b78e4f04aa4442039c939143a00440368037007201c43b88941058a09ac03880730c0600444a589e512ca24b44fd89f30bb624ea141c011129624b41558282915322a469b42838022252c4f689a9131608d4141444f889e464c17b8f8c92770044036803900e2092c15581c10582443a49cc06f141524d60f292be91534f3403788a90ee6282a454c011129628744f298d512ca0044c0d93ab143a24b40e089fb007201c403989f30c060aac2ed910e8fd319143f4406f80de22a49e686bb13ba27ccbcc8487137d)) (q (ReplayFast.packedGroup 6 0x46d255ec4cd143d2abe5b08abd07722aba5b0c3bd07762d82656cc9b090e11fc656522f86a60c6c09686fca457176cb205223a4425ed4b66802b2d313aae7e3906302ea3aaa8fbc3b716c547be8f7818702e2060c74851ef951e05bc0b68e9a9a53349c694816d02e63a828bacad522472b3c23f8ac89a4f448c6948d26a2473a9c7e1818f20d5448609481271e95424e92f81a902861c7282cc4871659410ec8380a29f6304c43cc4e639f6239cc2288e629f63114c22a91f69edf06ec1614f459dda11b48bf4745b2ea11bc2358f1a8d771dc435d87449c7b084410a91108c331154236861894b7106c0004939927238f452d42a59d1a3ec47df84711f1e3a347a28f3f1ede04ac1524ff587d600b2143c1e50a7a10041434fb383ca04547fc44c38cce130a2d6c3ef0b593eae34f86990e3617d42fb80809f4b0534981924f296248aa30bc6e3092e144430b49378a1a10dc49b45898d9a16243779642945f10ec967430b829a0c2a27bc4970a6613da43bc2370b0f161c32886368e9f08cc3a742f991ca4e9417c951a8c3710e43308a2e850f02f43379333050e202430d95e2905b1c1c97295ba87cb145443d8877105a1f241f2800b029d3e760d881d89f23025c04e82a29f0b04c417a996e9ed30cbc9494f678b464b54b8045bb81ce5fcc203425d835e16ec025842f0b464a2412e843b2e193ac69a984069cdb5844b3f4e65897a03cc26c4e478e4a625a49ec6bf127a248271dc6732ff134a60b78d289c731fcca964e03836e07fa6fec131026a3caa5a6c487169937ee21084da9bef03a40404df581ba038c70c42a5862a0a926f9c0dd01c238526f8c5a32c9d33ee024804b0681088602582210101308e119962c9843198c330865d17092e4e5c9847917012d3623c8b4c960f61242da42838506308c23f8c2095ff41d433b909295ef10043aa452d95ee14b4293852119f52bde57b8b070a362bfa57bc5250a3e2bda6f3c6270c3e66fa67ac035006600bc71c43198dba0c624c2c529130910262048af4945333d45144d0b805200ac1724ccb9f9e05d47584a29999628a46854de19f420bd48ce44f9886e143427c4dd98d9a0b54bbe4dd58d9a4a1c181869f05ae659438d4dd382b629ac1cc4dc38882110c0164dc18de61e026dfc2d703b536f6aaa90409b730334065802300ee07ea6dad28d1d9d36ce1e197209b5f4174aad91b69b5308549bf4d37888234da6d3c0030d55368654394b69b3f01d41b64d9d8daa225c446950f0b6a12d437c4d9b9f223e141888f669b330d3c36b86fc9b2f07ec10f82210e3536563398241078207e4a9e829f012e0a9a6c9c6e5269e660c38d4d91844e08b41844d8f859a34f267cc5250a3e33e2684c5250a6234226c5d4030959361e12782f116451996332865f29d5360e11c97769afb1bbc94d4ccd8452089413547c38f865bea5a9c0f32759253620b8b5292930374ba24593830e297a1c0c39d070109362ed863b0d6215fc4a6894916ce19846be8b790e4e1b446c18b6b0872646429a88f32ab255a49d288a7115e04e42c9859500261074107824d090633326c1cb671b0635f45bc8b670ca610f45b492d308be5ffc4794d8388f22d926becd7f0ee635f26c0c47f16cd35fe5b3847f16d935f66bd874716c935ee23c8b669aeb10dc32f93bd2f8a23ca6b9d93d16be0ebc5b14d6b81ee06040a7481f8466636440f83849abf31141558b649a9b1ddca054d498ca25e52504cb45306d031623780c493d703449b68a14938b0eccaa6496382725b9a484c43728221444b3d4907920e2b242978aca920f14cc29b8c4c91fb086cc2a4843812a02e2401c2d50d9516f62de925c8b2f0aacbfd43ed815e0fb222cc84113d627e44e589db08b2278c48388030b2e27c2401c843137a23f40018889112248a4401890914021ad428789d32bb24ca424d961b0a3205540ac89a72672352450489630dca29fc46c49098ca65fd44f8877131f62822483c9e3120e210c4de49079a9a280432997f513e21dc42cb8a0911121494b17445993b61164500864d120e28243b897f4920f27c448398fa88b3276c22c890913a5241e4e288f108ee241c4de4909908651ac4de4907912e58ec91c484388ee271222cc9db108626f422c92af2831210e287803500620fd47d24841921227e46b58841137a27ac4e5884311e235cc5049501138a3574483484390fe225c6ba89e3281e173c6af48418a2210dc22c88411086137c98188e51af6258c35b94109af700c4a5b8495139612ac7d984f525363eaa6bcc5112a65116632384589aeb00cc01a85998c8616626b9c665277935c60e680b1095135be35f84df0eea1b9438e4d6d9c6239b425e8e689ad727e46b189d29acf126c4904d65844a0db26b1c6bf09be62ea6afd239138935762e788489213280448489f89ab700bc019803522465e7473145978c76165a6acd23925b24b4a6aac62b2695354620094069a9f173c2da4d4d806600d4bba4459805e00d421b851108b135260198031073a62ba2cbc033006a17442cb4d478a8a57622ccc6b50b31351601581b108b60fda3e3c18302560c4c08b87c724e1350e605839d1749285e13f8a169a830c545ac4d3f83860bdc3ed87b91435090e104831505e6581a008c011048534de008986c9a670044bac48ed802223b266fc01126a1) (q (ReplayFast.packedGroup 6 0x31433b8715028a3d5c87f93cf1fd65da43dc8833023613ac2088429085a43c44b290ea82373d5cbb487b90fb6436c0a284dd0ad6440c08d818f1d8e011c072808114d2089485699d52141046e7ab82e709e22d64260830f21e266c408d8825844a5f0a062c67701891f0e36680030eb60404180849b2fda5fc2062c09121f2045c38a82e7279e03143e193770f051f0e2a9913a818b037c87c811705ce3e647dc8f3d0aca04a441887cd0f9e1eac4128879018a4cbc39a983d087e145c1d3956b08f20aacaae8e8a818b3cf40948fb90aca20c43e687ab01be045c87c814509ba15ac7de81790f8608241568f6d018a29a40728e8a8f873cf42b58fbd02f213740948fb90aca20c43e687ab0fa601046ab80df00060514bad8fa7094a4de41128301252e1f0c534833101ca58e4745827701894de6be18f63023600cc3e28faea6ef60f421f971101714dce2b38dfaa1f343e40b5536da96e127cbed8116a1f343e40b2520d86ca1e0a87cc091296e127424f8fa10cee038c25596cd022e0b9c9e790f926da44ec2b2856724194db67dc85651e7a3edc7b68faf0842082425e89cb12f9464e350800300ce01d41b582c31f221dec0e7875d1a893e8602591928f873d5c79e8f6d1f42038c3e14e69821a286c09990529c6338c49af8e68a6d7043450d813320a14d9e01f8e9ca6c704bcc26810ca6bf10644c8535dad9a101c9adc3df09614d46b8b815c92fb01044be5349827a00ea99fcb3705562dba997c7150f054bce82f81751e514ba60429042a4f305f40ba905aa3272d4401681af2f8545360be81751e751f0e0bb87c29e6b05d40bd8f34a1f349e487c90f1082e4b6281fc17502f640fa8a3d7c9015a0b0a705c9ef0bae27fa01dc03b06c24d5a69cc0451a71035606a80db1c1544fe59a82ab16d944ee097810d252a20c2465c12f1195400e35492869f2360f421f85c32f3d3a1614c96389c87000c3c1877f0dca1c7c272872f2e6920560bb8e84822f19dc08b47c78aca3ee2351c48526fd0e9652794c1296d045e08b82e7074a43447c680df025e04343da87cf034615948d843a5a50e045c1d286a302560854173811b0f8e00c496e9769062a1ee485687c522991f1e7ab8fb90aca08547b68f57062a665a351c11702ca0b9c10a81170d4604c408687b900624a1c16986a9296e046cb6e8feb0f8a412a08dc04d02351a8e94382d30d52566479e9293296d0e9608b928705a61a7c181804b254649742e2811b82d6059435486cd012212c41eb8b50822f045c1d28f8d00964a1c18191930d520b4c10d811b102a409472a825301b6410c04280871df25dc483e43a5a5c60e920f3c1e70f050e961d2811700964a1cacc83030d3e1aa416b92a304364974b1c85c5102a1f1cb1c827700961aa410d88150532390cbb487b90ff64a8c34f925d0b8a08540b4821b0d521a9c351804b0d9a52dc25881431a660f5c0678b51056a5bdc12585a52511390e10a8f991c423a2c12999ba8f8f0aa43e38168902b1b346c588148f8f1b347c884b107ae00b21d2c215022e0b9c1d2830f25ba1b340018d571e7a0cfc73643a5822e0e943e3813105ce04343dc87fb0062085402592870606046c354821b2c7240cc13b82991d4600fc06a9325082256147178815ae9e52da1d2c215022e1f1c09882e7021a1eec413881525ba0d7c37982e7250e0c0c08d86a924ba40cc1d2934f03ce1e0c21f8a818b864a221d2c6f307960e9439a877b20bd1f1eaaa8f3c823704ecacc811c822f4b8c801811722763e3417382a9225e046c8ce91b915fa0f2413b8f8d2ed21ee43fd928723261aa40f387c70352050ca5b47c7819e03ac15a82531ca9046e9749192822f400c08b97690f762054079812b055244bc57e82e72c0e0d7c1878313062a451c08d87c722b5203654083a68f8f1d7c37990032ed21eec4138afd05520b9c943913f0d520f240f387830e6a60f421f9227074e189c12982a12ad6390a0f3c571296d046e18783cc822f4b8c7b69003055244bc17387c71f420c5409582e706b220343ef87bf15fa0f3408d8fc10ec2045c7de411b801a079c13b83c8822f04ac08d81170a4e12ec5f385711f6d1f1e3e38f98a5d35da43d987df062e09ec5ac81e70306002483e815f1caa094c06d90428f8f04ac18a9271101a1f7c13d99c5001200343e38f4302be63bc7105003a0064ba479e5003a5e60c3c801955520494c7e6b98b78a0074bcc1878031055244bc57e82e7026204343dd87b5102a209c1af86f3263e4cbcaaa903f0792417c801804305520b9c3af933f0f061cd4c1e843f244e40cc31383a70542094cab58e2ea67f15c4c1a9050a65f0c3c188955520054c7e1878afd265e0c441e6931ea65f4ba4801531fa5d240fa979c2a9225e0b9c96e902525d35664b3f52e385a64a1a96ec1312c0a043296ccf5713223faa96ac6510d7a169a370c4290dc14b3e397872d0efd4b26aee92110ac2485a957cfbb0aae3efa954c263303944d6021803f1d6d42ae0228043215544be89a912f042e082489d512fa26a44bc1069164a26b082c10c821522694a3689e820922cd429e1068219214d49fe856820b21a149ee20d80852bd149d631b850129f549a6ae98968a49704d4ccd40c3807e11b420a80c2a49304fc69952378432619a146c28d043a07ea5b0d1630cee) (ReplayFast.packedGroup 6 0x3eecbaf95411cd13e3e06a87a706ca031438b94b7093e0dac08e86a5095657bc21796270e0a08b408b82a91f5e26fc2f68fbd1f1e1524a0e4fd1987e14446374f8fa5361bcc7c74fbd834e24f47dcc9c908f2270a7d7c4ab085e52dc35483f50bfa19cc7a196f12be20a8494497c28d4b3ebc35480d5018a1e9c38b811709563ef43524b71955a2dac5b48b7110922d9a352c0d5018a1e9c38b84ab1f5e1a9435486a106d608b47db8fb9056a2d5a7dec6cb02d602dc4df4fb982d65f0c05a8f669f1f151c5148f8e9f6f10bc0b597c30b4650ecab986731a893ebe06a80c50f4e1c5ca5b4f8fa40e3efc82e92111ceb105473247a7818a035411687a70d3a3e3c21895c12b9a051427584a5294639d43d38f8f094a031406a95c12946051421895cd0d3a1aa4be1816b1af629e453483dd25ad3e3e41e80c4929b1aa4c128d5e8f4f031406a822d129a05047b687a6929b031406a822d055252dcae095cd028a1e9c17f92410d9a12c40b583ef12991e9e06286cd0f4e12c24a6c69f1f1e01944a64f8f885e4cacb8b985d2f0a02e27b6c2d306e93da6bda837481ab400c06a4e75834e02047a182b49abf1a9434e86a10ce63d0c16180952dee058a5c9cd5f165921861558b74855b01945a840d5818a2e4c2188afd022e0aa417392872b320c0c34f82d3044e39d437984e5023a3da41568861049653a42fe8f3f010209d407383c901a93cfe366801f30ba18b498298de856b253c1558930855b3db40b540d58552035415a8f3f055a0d7ccc04f6d818a2e4c2188303044e2184a748e7509ca1b3405b80b31bab020400f98de90c3031408b8e7506061b344308dd481ab0aa402c8df506be03527b4ce7517260314181822708621b347b492870d3e045c13b959905a62e4c272811d0de60314181822705ae10c417385ed1e86076c040824b019e02cc0b580e7056b0ad479fcf8f204e395c9748efa856b085415a8f6d02563cfa7cccf311e9a05d47404f6d842a04c415a4f6990c217f21ead1f9240e3c9c73b83d524f53d0e339985c9ceb0314735c3030d9a3966ad484b09727045c3668b9319aa12b25c9c0c5296e1aa472c8308822f031408b8b931cea031473581169ceb570473885c3265d39c62b8816a9cd71c4c41e46598b36196272cd5a909550d7e098960306bd26be4f089af13851fe6243847918a10ad63fc82b49727031408b82a902092dee5bd8b9316f935ee03c806501565eec0e782c2929b02ac5a841058e2620f421895c12b9a05144a6810503ae073c34e84eb0ae2059404882c300ca617453c89758c564b5a4a6c5c30d9a5f0c16092410d3e1aa416b84b103ce0fbc0b28091005a0194c2e978514f120f6a5b84ab0d521e9ead497c2849f093c231cb2d08f22cba127c2ab1af6357a0e1c2d90d5202bc53f411b8c0265c40404117818a4a1c18186a9020b1b34a5b84b10e2256a2062c2a90236041457f80c50cee0b9c73c8fc101ea042c3dc87a512ea476a062c677018a03ac08d82a9020a2bfc08b814105ce3f0407a810b0f721f6c41984630f4e038c90c905f038608946999209082a25944c891fb041210b441e41c3a3b63f0436697c3225a1aa412781c31b1620f653493fa8f4f118c17381051f82046c1548aff01ea042c3dc88330fb603140758117009248643d3883d044a5d3c924842d241225948fd483da3b63f04160912d049e070c7b493fa8f4f105420d9209107a47ea231c2e7020a3f0408d82a915fe03d408587bd10d203140758117028252dc25586a92f860894158936d2432484c904905f0ac204cc4a641058cee04121d3c65910850416082811b02d1079ea5b871503cd041606281170d9a03ac08287150ae21e0cc1e843f0b8602e401195730d5212c46c58f90820b045c062811b08c60e9c07580e302820d3417394b709561aa424e849f2f8606f411282b1020a396403082091cd61e9c8a84e6ba4be03cc2a9856f2dc212f425d92049cb303cc02089912dea203620a91fe820b0ac49b587bd10d21eec41380e31fa240cc82b905101ea04cc21085612dc237ec36a86f313aa041482584b920b615bc40642b1809a109c040410580620ac4082803d13ce0fcc0404463874e03ac7dc8f3d08c639647db44639e8610842b084631f7a15bc92f4e598ae2497a3d3ca691f4206bc1f980ad2ae50e9e07583a70ae22e821d3c1412dbe52da08dc0c502be046c33b82e71cf23f0406d921923b6115412980a90f461edc50d995520bd046e33b80c5022e65540af87a7023615c4997983d087e0e9c0718d5713220ac4717d0591669355e242848b187d0e9e81990571c5e11541298b2c8237045c06287a732aa057c17394b726d6127424f87b90f761ef43d2882710d2046c02080f31aae39647388e6b0ac20e9a72cc0e3208602a40418455090a3e844c8820922a90e9e07981271cb239ac1d384211bf65b8439a86f309761e0c2b78e749aaf038c15896f51cd6094c8e6411b81c640cc717825302351e9e0af82a905ce37d47108fb91f32094c22a80a90f461e9c9b7882732aa3cf46ab8571265e1cd41d34d579f7212ac7db812d0842158426a84bd10f35b347d740c5818a499c17388790cee159490c48798cee499c89d8fc0818b03140b243a58d9a0e94aad832f0666265419340c5818a05aa08dce2f33a2415a062d0f9022e)))) (q (q (ReplayFast.packedGroup 6 0xb9c57e8303250e389472c869f05ae1ee453281db0f4a170c1f785a50efe1704a7d8e378eba5b34060d76508f21214808917b01824622540ce4d1c9e65540ea8219041a084c7228e3f1c6e2a0499746a59ef63df42b086a49ce75da40868133201d39ae22a8e589cd308640004e59805e00fcbaf87a30f6e38947978f811ee204ac91b4e33828606a47268e4f265e390c92d821903a936b610281c3020a035400180c502d2209434f86a905aa0b4ccaa94b72ec239c42b68dad079a38c40ea9173231e3bb48c681932fc938c6111822906053896bb4810d1beb04c480341d583aa38626dbc3d51dd936b6508927287ab5d948c641e79c2239e406b8e3083ab38247268e2501ae29c20e1c1c3020a03ac06a81e7034a0f54a5b84ab0d5207521eac105034a6424075815f018a15c42b684dd1a660204024893c83cf04140759875296e1aa492f928683ab07541f983f12f2e55ca0eac0812e2e007405c940f2ae5070e08280eb02be035406286cd05ce01fc03488250d52070c258979f1f22163c0ea8303043e08a40f38aff1f0603d408587b90fb60f52082c10502d5243607080dd1c65177648690bf1fb2429484b8991035a1774acb490d825e4d8c086893b0f6a1f3c4864add890e11fc56e4d4589de1452082cd45020936468368ec903023fb26bdcd270bfd351603b8069104a070c53c4105820a05aa68ac8d90a9132b685f8fd914e3108c4c8494b8aca3ce249dc17502f23ba2486ce951296404a2fed14d1cf605e47444119826a04a47984105aafe041406280d50bfa243408c8715265e60f4b888a788bfb031406a8105127617f427084dd01ca24369ac82e702ca1cb6b798d5e8bfb15ac26f84e106ea0b4c26e80e526b2000c2fe8081016a1cb43bd8a112fda1e9e24f849b2fe11cb616997c32ac215ac187834d09ba154c366800305ce1cb491385c30c3e55cc944802b004e35149ae98e30d3a298c1a5883b0f4e3ae47ec90bd031e2d623d3c7a726c520ee7be8f2f1efe3ddc7bc890d08a2130441d4a63ade6059249dc0d50231039602380e5010104660b280910231223e2eb8d1486d732b42ed8ca886d33df42b28f4a855b035c44741198d9a0c0c94386a905ae12c40ed940f07de0ab453c410581aa1b34aeb81050e3e0da41b58118902b3cd440a8e7a820b52dc354882502090f561ea91108d4b3df470c84550d4920964129286820b03540828119a96e1aa4255816b02ca5f0c2fe809102310416082816b296e1aa406282e7250e5f0c09e979d2afe357a082c0d5020924367bf8e7f08e23de2447c10d111e1ee241eceb91fb2063c85e47a7b01e601a381c93b02ea402a352cf7b1bea3cbc73f8a391ef117fe2ff8ac8820b52dc35484ab02d60594be18091020a17f408cc11900f20fc453c45fd803a0194ab9940f14f1046624e8081058602d40e783f6820b05940b58091296e1aa4be19287095601f403a8f91232615d43c140d5818a0354082824b0f4e05ac0b4995502321c5c218871109ca1c0ca748303250e089c35485fd0d4a00e404080cf01ce3e0c80a8e4f2086021477646a580ca3cfc7a182c482331e9c0b586cd296e12acaeb81190d5210bc1fa8d91250e50ec352871314e203bc7a195de8f4f1b3405b80b302321c5c21884e529d20c0c94382270d520204258801f2c910466a5b84ab0d521274b8097c2820b035406281050e2608b41b2836b0e2e12ac3d395ef02311f5e531892282336424a5b849f023a12ac35482e71dda461c7c190151cd203cc3d987b90f7e1e943eb907503020464b66917e8faf057cbe18e4f1ece111cbaf47a781aa04141b2836b0e2e52dc24f811d0e261bcc06282e70f4e0afc06a81050e2e12aca5b86a90d42000c7db47a7a30e43047c1918d026e158c73487bd10d237ea365d35d0b990f56b6a9136822f06940d38080820b1b3418192870d520b5c25885a332c9035606a883d022e57040a2822d1eda1b2a06ac117020a050406a883d074b10c427540d5822e04140a0822d034e299c0018dad0d521a841d287a70d3a035415f80c5107a10c425287d70ada02040af969108c2398c776901507aa063c48647a7845a52b43d3920d0b86570441e47a78ae220f2082cdad0d52035415f8117045a0314173883d2f8605ac0b28431028a04146bd934909d602042a987a69b5b035415f8117045a000c06294b72b8257340a285c306ea28442c4877b1b951f5e3668003018a13840d3856d0ae239b43eb4d5fa18246342b2859c951b316c64b884918f1253631e86af25a11f5e533893c8f4f011c2ceceed21823e0c80a80d302ea4d8a06ac0d508621f5c354849d1b22180c300859d061205147b4459d8d3a3d0c3548d91086216740e78d5f0586050c3d347d781aa10c413b86cd00060b9c25895a91cd608b4bdd9437028a163c2e185b106ea28442c481f90ef636dc3eb8dac927b45fc7c19075202a5c7c8c747a7ae2e069cb8841178d9a4a1c18186a91cb10356a5b84ab0d52127421795a91b22180c30083090b362534bda94ac818b0aa406280d5045a1e9c3828717022e1a96a5b84ab0d52127424f842f2f861b2cb8085fd016e4c1432b862d30ba2a3208bc6a501aa03143d387172c4e0dac1b2822d022e635417394b70956127c21795ef023a3e3c9fc82b5127a5bc40d3913f090e65f42878e731e46) (ReplayFast.packedGroup 6 0x35c0708e7c8537139437f871509c61c44420816b01da5e740b2892912f6271c102829b0846113c88b82f32231271ebce80ed0d7e000c39793592572020412f8267016e352433a89c70c6e04141e2849b0c5d0a6e4c88a390536408251cc2f305ea3fca4bdc0a912ee2644211844f214125de7ea8fdb05e23f72494c0d72dfe03841798ebc90831c543b884e509c6137c38886f3108205aa48dcef102ee3a5a447c00d17592106132810d0f7200c400680ed1082223c48984870916159448d820501024d6405b896a923700c49928991007e3a7a489c2a912f225dc5ec8bd1010218f4102821d264a1f14c17842317ae197436f8b06911f099400680a9092207562458bac8153081405481d4908301641af96fe8f87039c5d0479f9dda41d40c090148e5b54c483a4703a1823bb40ba90148d4b43040b690148d431c0c2efce95127605dc3b08ede8bbb2b7456745d9947a3c3c873817520811676217809b08cd12464c8841f007e3a4220fc0312d5110267e5817721010dae7a590a5217e0834656428f86d6223c6414265826204bc0938fda83ab429c93f41d19d2a3bac76d8ecb1dc2107c1a441c388360f9a085c5e50bbe176468e40d59eb2428c85790dd1a7e3fb2051d6b90146021478840c5808e37da060d717017102a6025808080bf4a0c7a68f2b1c2a3d5c7a8812b1cd1015e93e97be807747bc755817b02ee3a3a006c03b01aa0304205824b018a0b9c0e194b709561674354849d02d22094be1928732aa072c0a081d1034e0ac402b800d15021a94c2380dd1ce60fdc3dc806b0f4a56bc161400d8182070ca5b86a92f86072c02b8825095600ec943814101aa102c24e81d1034e575cb1386cd058a003438c8573295a23542a84057808e1244161400d8076030406a840b038612ac2ce94b7093a1aa441297c3250e05040e8856f2bae069c15882c528de09dc1328553039605a4caa849f0d42589c21f824b0d9a000c17380a900d6104452682c329f6020c14782930cea1dec3798841001a24a402b80dd01461e8c3cf936f0f56042c7438e891cf612ec02f410b94be561c0c993d680af38747098e171c42386c70280d7041a25f2006c0570216122482180a30f461edc3f1800d26d5042e39687c3021a1ecc3de87ab10d2136c72e81d51c5639040c696fc81530ac413b824b07ee5c5c0408a69088e51e40ae8855078a1dec379805708123eb47da8e891c3e3cec06e8a3880af015c2ee80a90f461edc3f1936b2ed20036086810b0266003482395ff1ff917764bd872d0bba1f0e7038e0f1cca3832396c133024e38aa2eec10d0f721ef44288869091e136c23791fc80af016c02b810d0f7a21a426d80dd03ab035c70741d1a69a611ca5c83f6838700ec06080c50286070c0d384dd0ae215b40ea8f8303a2045c6998049008e39ac727815f127907460e8882505820c0c169811d14d217720eac03b038615b426f857109ba069c2a9814301aa03042058e3103aa29bc69997192e2e0b140b48047003e1cb4c00891b242e3c9c73b9207084e037422a81b48e5b1b3457e928702ba1aa4a4f98e2838700ec0a180c503861cb47c187c302d2393c0d480e72de639aa3e1c84b00751cb66d2803a83ab02dc1318db6838700ec0a180d50182102c21f80c50d9a0b9c3c1877f265e29c42719427250e0c0c0b499550d5207442588da5308e026c1fb97bf003e380c040912f019e039c0e181d480770354060840b02d600ec2ce45dd849603140e88e31222245bc80a91371a7e3e0a2cec0ad016e52dc255849d093e3e841fb806b228d00ee0b5957f018205ac05980b702ca035420580c505ce1cb42a9803b2de617746db82630b3917762a980c505ce38c42ce403b8e5a137c26e84e10aa603040b580b3016e059406a840b087e0314366877b0ad61cbc01d8db70102007cc7186a9250e66c43e189128077092c173820503a238c41819561043e00ec2ee8f2f1f023d947ad91212d591cb6060816b016602dc0b280d5081603141738a711b5a36dc131872c9b6f1b34be183030d520514082c4b11b1604126d6c2e71c621cb2538c0b3016e10fc3668783265e138c272928706061aa40e88dd4820b5e0c04040c1820a03042e0c0e70b4b1244064435b862a0d6a213c423082a48220e1ce3f01ba38943dc87a503863964bb28485132240420e1ceeb14e23a52060c1051b5a64240e180d5018a1b3417381690b8252dc25586a9250e5f0ccaa8141150203742138e730f721ef43d288690b4a37ec0d382b1018215bc6db40c181825d7a2d2c2e7018a655473987b90f4a16946db442789561a942138eb08b4b031406e814132aa03541738e730f7a21a46fd85a5035137ee7728eeb1dce3a5421081330ac226442f28dfa8b4b019403c82e7018a39cc3dc87a5296e127435084ab00065d7c22383f70b86073c2d2877f058638dcb7b4a819c3239347258e4903aa39cc2118561026617949c345c1838605a40828dad321203142e08e7132aa3e0c7358e4e8b8304140e1816932aa031406a8105038636b4c848169150217047c18e6b9b6e1e8c3db97692029170608281430352033c0328079018a03540e18dad321205a454082e7259e679c2e08e3f9efa39ac73f45c1820a36b4c8481c301aa03142e08eeb1d2a3b6c2118219132117060b48105321203543668003018a)) (q (ReplayFast.packedGroup 6 0x7247a68f531e8e3d247aa8f41025610542608033062a03dca1241c993225da420a87b92192427c3ed82f50391107e02f8059020a13840068cad06ee081420f4cad80be129421684a700b20414270856b015602cc0548059083f038cb66809481571dcc15480030e5e0034ab580e31b3632b4ad4841f00ee019405589410c061bac33892632b72163c1f782df02ca0e3408082e5035606dc0dc909505424fe49c488a31fba426c4c889c72b2d366eadf8a78995b038c154928f083e01dc0558cad2b724a6c04a4cad80061cbc006875f0eb61aac0b2838d28da000c3978101195a16a41fb97cf29f532b63128a71a696057220fd56b017202446bd41ad841e085484c410580be1e0cb88843f14f1025633b8a7080b310b402f800d020a081404a84e106ee02a405980ed00b242c4ad481198422425a054c205023602a204ac4a7085a129410280030e5e1e0c08c843f00b256a43019235212e0fbc2cd99710ce2498c108809510860b7cc6390b080b3016485f836b2d4249da082c4a7085a129402f800d035a107c27081051e963f646569769132256a4b8e87b9082a425c85887db216e0bd404d929b0b1e16fcb6a90a4820b03b4bce932d020a355e115811a820b03b453c8267049605940488349305e16a494d810514e20aec21180c714be3f6c692c9911e99297e52f8f2b122637f42484a5f825626447a3897b145a3d2220fc1ad085a017c3c1873502323d2c85d8fd92ed2264424584850f7a20ac28b41198f0610fc07691a3023106b6216805f001a033c20f95a914be138408d82212e3a08ac85290b11e963f64ab09097062a06b4bb4808f2b161eca52fc783087e55ac8d19560883f129c252805f001a297c2a984e10ad6107c7a590bb1fb25584bb484890f7a20ac28b90b31a864c2cb53441f819e0034bce932d02ca29e404882670b52041415d80c701ae12242418bbb083e5bfa5ebc0d70912107c5e14a5f885a017c0678783023210fc52f41198f065e7421f92c72f3d002e0978118800b00145eb800a9a3b19dc7d3400b806a1e5c3d184572e26002ca264d0b9fa232125ebc7a32bed00064c880012019017e02f816a94e34b6420a90f093b729c44ed4b61975a121c5d24a5faad655823e3c41b084645da1b4c2110432443a14dcf5f1b0e3e4a02fc29b00be1c5427184df0e221afc379800d06d212344ed80e104ca29c433b902523420104079841b0f320814107912f2d56445a1b4cb6101c204d452f8369042a19dc7d38f3d006a106c02087c726fd0da61b48f8096c32d845cecf4b0cee3d5a5b0c4b1093a4a0c9478265080e220c07184891fb242d485b80f32c01220e96c867719590a6e02f86ff0e2a137c38886bf0de61cbc00195bb0536123407089db04ca29c433b9025110646c2538c0e1200e458407985652c325b3c5b081770ec2457a4edcf710cee3e32246d0b10cee434214dc29b0366000c397848d01c204d40b280910202297c1b48f811e7a1f1c4ed8215008227849bf802d07d6355a1b4c13501c219dc211821906d2277c4ed937e94bf04d40708a5f14e20bcc1af88cb042a15948c54a7181c2474c81988838aca220a52fc0e10cee108c10c899117ae4022246c00d251e297c05b8a71091a3d2a538c0e30cee355c96c448da16632b4179848c94bf5a840ef8a71281e55ac5ce429b801a0a6c0708a5f1a16443c7b19119042a2f5e179835e94bf084452f844f06be1f1c5d64a5f81c219dc2118a5f1e5e0da4020924a85372f5c947829b0cee3d5c227835e85373d2c17a829b1959342e33b842304323d6c4c88fee94bf084452f4bd7a12e19dc8504b9daac20dac33b92d8960f0f1c1a04a81a7122eda52fc2f506bd28f6397970d07ee18dc685875f068125de7a890eb213a42a487482f5062a16cc5ce4879808a010c7fd4835808600fc749448d891a12245df41d5a5063f9c7f5897703a9107e75a82f11d790d26025821d010107567ea8fd71fc206b42c88451038e20d41f4405f8ee2139438a84e309be1c44379800d03aa03141028223043a60bc1a4805f08b2059466e841e88b3106c211841510f23e9a20fc11901c2107c22c8f8b1e623d742b2804100664dfa22cc11901c228f47b08f2d0aca010422c4a3d80660bc47998d9b00824ada20fc11901c2297c51e8f8a80bf3cac7a68f571e8e3d245388041025600cc18a81ad083e37cc02f96e52d9a3d4a20fcf4700663d340b2897b05365b9a1a4c0c5043a088c102800d04ca0d2420f80e104ca059466e89132ed226443da848b08461f3c0cd844f02ee4472489ca391fe20bdc80b441f81c200c4062821d040a03a408687b91226122c2b28991083e010c7ff434994e209944e3834894e34a0c21184152d9a43c24e3cd25089b0bcc17a909a869300c408687b50536264496c99c71fad0a6e006848d1759075627286ff0e2a138c26f8711053605ac379800d2f3a05944e38205043a60bc0ea897b0692108c2278f6286930464420844d06923cb41788f32869301041a48f610aca116622c937e86930bc41a48f951d061f4c2b2985092f7228c7a682f11e8d07560ea897b0232210452f844d9f163e647408f8d1eba15940cd803f089a1f4a52fca5f14e2252c5d64a7186925aca52fcf61147b15945d6497b90823cac7a68f571e8e3d2489a812b08461134409835a9083) (q (ReplayFast.packedGroup 6 0x594bd5878309c21374abf97ab0f06154c05a80b7001a02a4072800b219e0414ab085fc820b5e749ac822b043a557c10281d501c2177c22c937e81cb5eac3c1800b0aa60394ab0810501020814005819b0f9e1ed43e982b304425a8408c81d1089a0a6a159c2050016066c3e787b50fa60754bad829b044e0e9c08c429b83a23ddc14d8f88855b066c3e9815d136a03c4b8c96cf040a3a0c3188f9281cb5e749ac822b043a557c102982f03aa103422e40a9af561e0c2a980b5016e111c00680a9219e5e9486c981305e6099408687bd1056145c9c4930b057e558441e80e51b0e5c5408d82271faa04545d440a9af5602d405b800d055a558407282210236089c20f92412f1217e493e867108be189c15080a8855b02dcbce93590456087415f982f261610344da82ac83bf0acc1578b1e815302a499f410580d265c40ef811b281d02a65518ab315b25ec45564093aafe017c049807909ba1e0c21f80b901220592049c093020a154c0549561001617fc86785fd815608542fe85df83461f3c3da9769184a0432248d6a12c560c32153c7cf0f6a1f343ef87d308fa02e408d8205044e0a9c0e886c90bf216c40ea975b1f123cdc7b595931ebd11f603b89410c061bac33885cd0d924d72226c6770c623a2a1d3c00b305e44bc206844d03361f4cbad845d006234720e8d7690bbd0466005819b0fa61f1c4ed811903a25a84134942306190746aaf81d106d2677208cc00b305e44bc206844d107600c422e40a9820a1384049805900be17fc86790d930260994179956101ca003408c80b301520e9c2484119aac229e403b89410c061bac33886c926ba4a042e684912d42085408c441fa1623f6485287c11e950e9e242847d18710a9e9ae94a12f1103960728b9c83ab010441a410b82fa3a3a072d283251e220a049c05900be03b4bce80e52b724cc4bcd8093049610fc3c1855309c20d24206844d2abe0754005810a83ab0034adc82a7081a0d0494180a90bfe433cc0981d514be09944bb80f301ae1224b008ec0854f35ec20f85fe81274d6415f981d043a19d404982a681cb016402f80e5049610fc3c184e1074e002cbce955f01da355cbcd8349305e1e0c2a9840d089a042e2ff85a9021617ee070842326fd16a693c8ed71d163a8c7668d3f1e011176070819b0fa21f4c3cb87c511d111360208878874f03b402f800d00b2039421f878309c20d24125875b2f3a02a40b283a7257208acc17928303aa113406b848910825bfc4948bd71d8e175c5e0444d94be34921d3c0a90692132c15d9821010234cc08d8f432f3607540ef90cf2f4a604c226897708a225aa0efc9191222247c4878a25122d03963af80ed2f3a1cbc9ac85fb04565e6c275877300060e9a02cc05901ca129c2d440e580b20fac05780b5094e10b4252805f001a03940a2897b00061cbc3ad8a3d0d55039602c95d903be129c21684a500be132c30784e108ba55fcadc929b0aa602dc1fa800d0eae205486780e50d425e749ac8a39040a2ea45d88ba706be28945d7475787ea56e4aec83eb015e02dc1f18165150230843ab969d02a600b415a891f1172245a3abc165015e02dc001872f2fe2009c08082490ead2a0633a876f0d9e2b5c4f98ad0883f29c420f41df894e077c02c85a98ad616a23edca8f23de3a9c0c68fc283bf01641f580af016a02dc1fa84a7085a129402f800d2bb2183c270877308ba56e494d85f912f602a40ef957f219e604c86c87db05e62a024bdc36f06ee29a4376834b114701a416f41df80b20fd402f84a5094e5764307845d2b7217e494d877309c202d421680a903bd1d5e3ab845a83bf576405b800d2afe05943ed97f1136a009c0ef82ac8fb756e4bf6930b2d3a0afc1018094855b228c86d8ebd2136435413289c70559117622e80030e5e1d7c3ad845b0d5605941c594fa8c1f016425385a980be5e643c140ff99062be436a80fe86d7271c4bd40ff990627cc5844095aac202541b54059894e10b4252805f001a0164082855309c215ac07f80ad0fb656e494d81650bfe03942d4860f2afe433c40a86a18d4244ec10a80df184b0bcc81597028b530f8c00182a92f3a4cb412f8267266216a41fb970d00524a1432d957f219e205451c8baf11722ed2072c041025205dc0ba817923ba3e7c785841501e6038407282050f31183e1b783770c1e4872538c16d02ee05e484147db80be129421684a700b204142b580ff015a02cc27080030e5e00343ad86ab02ca04041c687db184a3ee45384d9b88f22722612c02b036657f40dc98e30b3609b2538c38d0946057251ec32306dd1f6e001979d265a0d2412f8267147a355c2d440ff8aa60034ab58d9b01fe1f6c6128a79019e17fc86788150d420854b8188cb05e640aa3edd56b0bfe05e40bb987281ff0034001872f0eb61aac0b28a7901fe0e34048807700ca51b40ae8c27269658dc0db862507ba5fa22efc9130219107e8f78eab02f63a3a0e4c6771d4502ae2ef893b02fa404a02cc4a7085a129402f800d00b20aa408284e10ad602ac12580b3015a107cad4974b044202a453895b90bf24a6c2c7859b1b5a1f6c13680e3046e031c0e48f4d1ea6105452f47db81c61f6a6d6cfdb1e563f7c7ea8fd7062232b617a92dc94e302b42b582a90006129c252872f0eb61aac0b295c5071a040453847dba156) (ReplayFast.packedGroup 6 0x93c4008e2e815705bc0b68ea4815302ac0548ae30a1e2b7a610c0e900dd301633b8fc09517125c54546a58d4a41d2233c99120bd0cd63559725066a0b7c38d806908cd1fe63fc8c3908fe30fa601d26721812fde846816d20a9090e079824297eb3f9c0c68ec297b300c49bf4bd785ca380c11f82a097ab024405c42498792092416e98ca97a3056c2a4445f855a117a5e1d24125ae5a841ee4a39ad9a0fd4a2e49f3947227cc63e847f18a52f068b590b302f240225cec5cd2d3606dc9314b4d969a4a1a1f0c43b1fea0f82430c00310c12d366df83029653508cbca946d2b7522a65a892868d4722a41a7835501c21a8c5ef4b198daa1b4c6324b1191d20bdc17991089617097c133928a8d4f4a1c18186a704c12be60e5802c95d70a2c1624ae9b0ea05aa350c0410d41291e0d78a4680af517c02b498b827e262a547c22b018928e66418c690a3631da516c27b04fe3ada512c49b2f9e5764c6f445f88be2c2c5848af915d22894641498b8e5e047ca6086ed2c2125de31294c8927f187cc4f444b8586112a496c6b311866762132c5db0bae32ea005c00b04c9243635b8bb490f310a42064861ab76118241dc2f514591fde22d8a988dff18ec35887f72cc909361268b6e8d770ed49ce4631888a0f6451c461b90c22cf22ffcc5900b311e46234001801a01642b880010e2a262a2d6c6c932b5113e119839f0c35112e364995b005906e6b8c9350813b1b24afc400180b2050c2b8890d00025efc49684e30d7e4d72000c059028615c449686bb0dfe138c35f809d121a24fc0dc800085470e845964269875a47da000c40d0001080633a82a08003050c0d480eb00ee4d3400684b102d2041424f849b0a9209a415185ff040244bc0a181a901d6118407380cf269a0e9c1278e33107600044c88df4854711840ae802303b221e2134cb0d068e60840ae802303f906e602c81430ae224b49a6890d0e5e1afc37f84a500061aac0d48077001a24fc04e80eb02d204041518e03225e51b407380650d7606e41c681572d3a0a7401685ad07d62dec5b08269089608c454786308373050c2b8934d0e5e1afc37f84a500061aac0d480771c0644bca36810101d6039c35d82e5037221e4a0795d50542113a151c72f0d7e1bfc25280030d561aecb3482dd028615c40d4807728da03ac073934d121a0a8c1e38335225e21e4a07844f82864d344ed844b12ee113c47442a38682024c52382a32be221e65b0828315c221e44744ae1a7120e6c59f48e9a216457417a8f72892312446418487178512462488bc5090e2f62248c49117822c44a1f4491890e320c5ea940917a10276001843f00b2050c2b8890d127e1cbc0068b190d7e138c37f935d03524d34bdf807700ca03ac135816915d606f40a38101013a4b54082849111d223641a380230a9205742ff8571096212545bd883515c2205435a96c518e62424621409d84d656ecad681b30ca20fbc016809d04e12c6621f80590ae21e0a58ac50d18f12c465e28bbd0a1e2efa586c3c32a8d207e0a6881e960b2d7c1558b269603378488e4af188f2310a575d40f28f2118452f95ad2b752b865ef8be708ee2f8255ac3a10d6e2cbc59a8b3114662cca552cb9b07422c9a134cb6116f6198c134824f151f2a3c40a83a11c5d2a3ebab9008889f5b0c9c4847f19d21744676444ba27e077c33b848b089d09a6318826908fe121c5fa4269980630142258bf684c309a41304619a34e46c477c902520fa186472a4a81a712205252fc62530b528e624e84b093b72e9c23f8bac938f18f431d8c8e92f72d9c1558b2e92ef443c8b682f122c9113e2278f6313223fda43cc67710f124fe02c8571125a1afc38886bb1c8524b602c81430ae25b5a494d16320de3b6c2a19160922f04bc99343e1805a0b0c1f0490d8e220e92474d7490d92077245cd3df18b522a64e38f471e9a0bc47a7419983324a54b82405994c60162441cf4b115242c230ec119089e187488b4879889e4462420c63d0c8263c241acca918f9205662484871909117622e8b7a8fd71adc30347db808a010c01f8ed281cb008c07247c780fe57923e0c43126411d5e10f83251c051a86022936684cb0994795812b1e9918c65a68b28889b10c4301978900f6113208cc11919123232307c1452a7213aa2ffca9929f9001622b80048bfb025c14c80cc8bbf038c48645a9804a607a2c5caad05562a8a28bc1b7066a0b9222fc55f0aca485202cc05902d5117622e847917c2316c5d3893f181911765b28c4917be302c49f8ba488b311fc2438c38883f3b1c20f8fea855b0ab458a85d71621113621484ea883f063487243a7882a23a2159caf115822bac55a8aa50bb61faa055cae101562c0201dc03b0fb50ab62ed8b1883a3607495494a0820b1a6468d40e5804e0572055c511161902a6286851316090256313994281271bb4496405f8b164ee202cc05f012601642b587830d8a12c424d85488127016402f800d012654e40a295bf14d24cb4ba58377305e081411280a92afe10340b28091012a039412580b70bfe02ac33b85a881cb0034996956106ee0894bcd95bf14f257641b797ed0f06154cadf953914d260bcc10932d01ca02ac9fc933f2712041408cc5db29cd041693c8f0081cb057407889b5055a5b3c0948f32815305143b984ea8127016402f84cb0126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f0a02bc057281e000405484dd09c2099c2b685450aa602ac2f982492de603540768349001a60bc43c860f0eca0afc06a80ed058e08a40058205281e4d94029874700061cbc144922508b65fc4aaf80f106d60422133c057016e17ca02bc0a90ada154c05585f301225bcc02b981d00020356ab08c03156e1174b948db680af000405585f301521514980856d04925bcc28c872f01aa015cbdf982f1616117457140d58002014c39780ab0be602a42a284910eca196400184dd09c2092c2b6855301220924b798879084e02cc00682ad2552097c1338349265a18dc06a800b088a0f64070801f1ab60204102937e855b300cab08ab708ba5ca4156905e8cb3024436486312b1d12460548001269e15b42a2855301560924b7984910c1f17641568f29220e417c7e080d32e51124628c940b01ff176457140a981520924a0780010f8e5c442f980ab2de603fc1d48bd1016e057c163800d15be300c22e8565155103fe12480a9281e000405596f309964d3c6ea83e3085a314c2ec82ad01fe48642b29106815309240019711015617ccb798bd502be20d43b280a90a020554248800108ba1772248c09104be3812147c659051e4bcc2ee40a98be602ac124971102be00049808bd52de61cbc24880572f7e60bc58580a88923092441a872f015617cc0488ac32e222f543b187a7001a000498085190996183c24847a780061b2408087a6906b17cc055815f00025bcc7014491823212423d3c09d039a112a0fec1ff11aa07f2353c4312f1117ce2f986a68d971b2432894fa8d4f0924b888ae881532b7c22e80a88cb30a3c88345f38ada05aa28bd01502ee45ca124c4df04910dae21380e126fd0426aaf800b0d424a0c7ac836b02121ee4992848301ae2c9475e445d98064bcc33b870287c3093c3534335a7122b845db42839e2205d482242498e5e02ac37283e10e1611742f987650506057c048871708625bcc000800326020404365815d001a1e9c28088d90a2e12c49ae85cd0cb2116c96b83eb049208fc19a82e48cb3000c05c8659135e664431b844b047e0922365c6e50156000c2f9838d1a291a9e381898a8be70a0c055845d02be1b94b7980010ed2187cabf97f517a226d2141c00101560f8422e85f30eca139438584310dca1cbc001828300de099c12f93c924e90a0e37283e10e1602ac39780030202000422e85f32a421d941d484e50e2e173c0a3854909fe140446c84b12afe1a9c1c683e30a2e02dc05998c9059226bc7d58cbf16f60a0c5b08835267a1ae4ccf45f389ca1c2c38b84310dca62843b484ff0cea01bc2589785044e364a22ec16b08ba1b9439785f3087a218496b86ca9003037407180d71c111b2e055838d0dca0f84385872f000604043b2843130ea664400685170d9517ce1f088010be617b4372870b01561cbc22e800302021d94006854909fe23640ad84b10a2e1672416cb151891200637283e10e1602ac397845d00060404272934d0eca000440093c911aa5cfcc3a8077001a15245eb88d890030f84055845d0a921b94385872f0006040446c838d30ea0f24032999102b20b74225445d87c21c5c37280010ed235ec30f86752fea000405596f301262f4422e4093a69e655c049445d801a1172143c3b7050d0f8600086e50d7e1c6c65480ab1bfa0244400872f000604041f087651c1a05743d3800d11b212c4b9282e52a9e116a1f0c6e50d7e02ac39780030202000438d84e51952503c9e987471bfa024440096f331421da46ea88d90c3e18b433a957f28ca20b4037826d128e0f8417089b58bb226d24a3c2b5128e357a702c267250932a600086e50d7e1c6c9e980ab1bfa0244400872f000604047028e0d02ba00343d388d9195212c4b9280771c0d383637286bf0e5e1c6c1c683c3071e1aac00693e300d2089410f8f6e9c0b02ac6fe88012de63812703d5fd05c93816000957f1c0717642ee4dfd82d6200637280ab0002057c4008dfd1af520064008dfd815600043728143269a371c39786bf001a61d403b8ca9165313fc2a44801800202ac37287690cea18b430f872f0d7e1c6c1a6956f17a200340af827110021afc314861f2da62ca26fdc0ed016e0b1a6fbd0d31fda0c548574df5886218041139762815702ac2b681649be724640f28904887b10f42a44de1824e04c48134dad9b5a46426c9c5a31b252c465888f7105e23d6a4dac9b5159e43742b291d4815702ac99485489bab600c54c87688fef1a6c3fb4dbf8cae09c26dbd05f0cee40526d6d1370b6645fa6c8c67723d9361e30f98da9af757543b44d1d862e0c548cf4311a082401418890268923476c7e091b905e6124268dcb3507422eb2654c71b2e4a4f8a644c0ed1aad262e563917908a24632055c0ab02c9261e4c38ca88157322435f8d1b266a262c00084df1a3a059cabf80ab1a4b2b245678477158d347626f987501d605a268dc4df0a9101be07692b900d201ba676c06f00d20b12501c497140532ee7739011030241ca4c3c987211d2b8e5718ad699530ab490c4c059c9e19dc73c409391aa024a584cb09210a05dc7e94b0982e25162561c06b00ce13aa55bcc051f052aa66418b0915522adc9158ac2991315b4b6c4c538ada5742612c16f1e1d2b8e5658acd15b250245634adfa31a19dc90c40ab9b2202ac75981751fa520061418b61106a) (ReplayFast.packedGroup 6 0x2740ea86ad0e8a099c5dd8bcb17924c245e640d581aa0004005947b018237d4037813f0e5e371c08f80fb29821bb410041e7ae42530206ac0c100de04fc0558001001651eca60960d2e4255fc195833b005203c4c8787db01aa15e4ab095e709d62adc601912f0822639206ac06f01fe5304376800100165c84b068767015655fc19d947b0052643c3ed96f301e2008419b832b0182043c07580b92f0a1f0455b912f00022bfc00587670c52187ca3d872f2b76508c1d380d501ae06247d88dae818301bc09f800100161cbc372941b023e18a435f961080df0304000800b0af201bc12f80ab03ce1f1c6fd425f8002002c0f3825f00de02ac07680c128f615e4af3828301222f54954809d051d0a0e0608164849f05f40bc8ea480df000400580ab0dca50740f3953f2b921afc03741e78002002c05581e70182093ca3d85792bce55fc22e424f83ce03041278001001651ec6fa84cb0af2300ca07845e849f000400580c10af21772124c5331899079e005800128f621e4055957f018203fc22e87170af2433c124874530f6276c62882f3255d03fe000800b015655fca3d88790e8a2b22060c0ab0016000439780c1016e03fc15f931d11aa505433a82890fee49ca07fc0ab01d6050c06080b7088e61d40af8001001651ec39780ff2b9a2adc56f8dc72afe079c006836f2e421bb419182018ece56ecc0141e78002002ca3d95cd15fe0d342738a690002002ca0e94ef28f621e435080310aa61d2c21387450402049c0f3820514ea0ad46d68a3684033a942a18dae81ff030405580eb30ea154c0af8001001651ec1418df50559030605580eb0016000406080ff04520b1446a941d295903fe00080ab01d6050c005947b01825734c3a8ab702be21e421384df001a24f41bb867701c6081423340c18002002c055820128f621e412f814301d661d40af80ff2f3a0c0ca3d9301124e13741a48c89084e1d14127809d0182081414d86a1054a0a9c4c880f51fa50a6e06b84891e0632bc1518bba849f0c0c4c38267179a2eec2888bca81ff1b94a0e941b09ce03fc31683490d320d1c1cb9272840302ac075814302be61d42a98283056655fc000800b28f621e439782ad08621f042ea8221049e19d41008627046e210a127c24f2f0a0a6a156c0ab2afe0004005947b10f22adc57f80f5127a0ab433b821523710ace055957f0002002ca3d88791b664c74b048203056610c430087c10bf201a43648a870962166cbe0824e85672bfc55b912f01ea0ab601886a1084e37840f384890f310a0e05580eb09be61d20f3c7452fee074606b80e31dd9035608c8f288157002c000872f03ce02aca60960d0dda03ec06a87668157000400581d10af20004005947b0156079caea876715320f8c3678df5281e576426582ac83a302ac000800b28f6079c6fa96d92baa1d9c3b684612be21a4434f869b0dda10b494d93f5281e0dac141800d03a24c740a1980105521d141e9822305760accc3d861d16490f4e4e4811683a30afc32b81d086d7079c0558001001651ec6fa96d908c24a6c2a9844715be0dacbb8816886d72adc60280dd084e1d14247884f109a1edc9b497692eca3a92156d47b023227ccc9342959fda44140c78ec88507337414893a12a920f2212fd9c9282a4c620f3c16b01565b6400682950002002ca3d84dd02d25bcc980887902d25dc40a1932d034e0d24a3d93310e8a079c98e89c9022e0aec12f938918b5097e8ea82831cb5079e3a282bf058a092c102822304be0a0c0f38e22854f26447d89026852b0004005947b10f202ac0b49771052a1f04135893908c5093e127893c85371d9c3b686ed07910a5656f8c0505071d1422a8c3884cf18749e3425f9872122424291b322523eec8ab813110750926a138afd29de50741e441d58e5e5c3a084c1091079074607782c52b960afa084c93b301a404a07fc4e909ce33b2055c0010016506caea80aa81ab18a4add8d86815700340b5800b0002506c0b496f30c3e4ac4a0e942f09be13943169875269a01dc13880ab0bba2a04c3d40ab80160004a0d862d0c3e09c4315934b283a50bca7796f309be1afc31486e528f61cbc6d9838d27c656ec2e788411cc61774055987b156a2e92055ccaf196232d44248cc280af657c86e400b8be655fc0054037962223a2005c0010156092402b843118a617ccb798519000603542238df5269e1bac05b80b5001a03fc2a984e114722f0c08d82210d4e593cae08205080e0f4c6ab95610016557c0ea810903a200dc14d41d18f721ed4bad87cf0506066a084d0dd24ca43048698df72e2903fe6fa86710e5e1f1c226843d0c9e49047ce863681ab000c00080ab0492015c21885f301221cbc06a981d2662097c94c934f0ce21bac2c386c90a0218bc0e8838d2b7503561248003000202ac02b843118a617cc04896f30e5e035405c807700ca5c444a0951d0a8a4d3c33886eb0d9211f43188101052a112c31b81f50b360f8206ac24900ae10c462980ab0be6000400180b301220354270811b045a5bcc00582272f0a571410282210a8a154cc0d95610a32014c07f934f0dd61734b66810515c6557c15383470e0665342ff88310d4649946fb92dc81ff10c462996f30a321cbc2fc92c30d961d8c07f40d580061cbc561844d2bce1b2432886eb020246bc22540a996a2)) (q (ReplayFast.packedGroup 6 0x3b240c390e6936741840c390c4935f05c40b6903c8813535c204499595662b641ce8abe930b261467f8b0f0a7a33924c5c5db14151ea63d48bf521c110d635b84348f231adc166879081ab098c06a4987825a04e47ed4971826a04a480f496da0d6060c7f44947a306158c85e434186920d0249dd1892302157485d48e981e66392232c65712ee4c14232823d04723fd23a9c75311d124de03c98e691d32fb4a6f8b1c8ea72fb41d787528ffb1b34b21475387762b123a4c2dd068d1a6e0958fe48ccb19943a942b784a6021415b46258c921a6a286c6d12c3e1bea100c6b10df5079e10081e70c4a1d242e192272f5610fc31c8c6118de321c63e8b35187e320436d8729092e15fc21b865f254e4ef411888ef16da36142868be714a62eb23a4c5c3244e5eac21f86390e911df632f98b309f91d266308c6f1826321c63e8b35187e320421b857f04664a9a0f3c1e70a96157e3fe855e83cf2bb40f346538e56363a286d4b7093a12aca5d8a7883cf08043a486550ca618942a5852d03ce327c63d8c1f18962d0428691d107360cd60068bb883cf14b40f38c5f181e2b2c49b8c3a83cf152c19a87810a5a1b6c3be88ef25be206c0f388e9159a506456348e991d214b41da98ab1136509c1e690e323c2158c8f348e998225064605489b975650645d24749a5621d243c0477da62e1d4460c83b515a91896100845da44e126c312994084030804576877d18c2304c6438c8519022b3c36d83b50cbe18f43a7845d166a24ec5d6484d913665e219ac33510991a5e34b869d0e31157e4a3855f11d1251e87a855b21f91ff62ab87fc927b08e401648e98ace482a426d101241e157490b477d909a1df42a789b3242d228e24d854f0a091df63be8200909b153c426489b8aca158487d484f8d7e52aa426c201066a1df66b3877c8ffb15942b090f6866b213c19a420184021dfc3fe877f1099223ea9f889a909b4decc7947fda202483c2ae98f28fef4b84b40420184021dfc51488a2840308043fb87fd2952342a3fecb3519020e8444747f784023212152c43910da6332100c2a50efe213c19a820102c90cd6882856324210a964748c1d109a23a415287f7066a251a152ccf9054a341219acc7927da31ac24b8ca50db6327432f944f086e0cd462447f7909a1fdc42688e90ff90a9628d82a4927752dc0b286a9093e12740b597c301222be2499c57f0c764a9a427c5550ab243ea3fec84f18f231ac24b8ca50db6342441693ed0ffa0cd698b800d11e223bc19a8bb725be195c05b82cd02ce34f40a38c8f09fa0fd449948e9909a23a449e877f183e24ec608493d91d224f48e490d70aba251e2a391d0927b23a41cf893d18f631b4c7c8b41128e125c3bf86c117e60b443718ca713f632424a3c77d320a328a49ec8e9127a1dfc62f852531e524f6474877f1277147cc7948e98fee143c41688e9109f1dfc42748e9873e52a4599484fa39e158c86e484d909a1dfc474484d909e21346308c6f1826321c6429233073e1ad459a8ca718f923a69bd88a38a964762427cd0b182632141cf94a9166921366428c13073a2eb2421cc9b186e0f2c604484199362fb41a78bb2907b1e0ccae483b828a4cb241ad04d20be16cc8024831a40e486c2d99158905b20b4287851318791ff663a850f19391fde60e850f18211f6e7e28ea902ea41823d8c64904661e423d4c7a902ee05d478447a9a07605ec74f47a798320f2c5f6479d97c20d3c5d346cb9e4205bc84646ad95aa148463a46a7876a3072351cc1907662dca350d23b13891a6e3218b368d2b011c6104659b2f6155c2b291048c6318f498d4427af4a109c82a81751e4118be9f4827b04fe3b62314c6290c5e060c0c38ea48c5f3acc0c68fd28c533c3c8208181210918766b999af263d183e3078ec11fc60604832460f8c1e3ab40ba8fc88c1f05bc0b68e9c821717546938ccb02f2042a14ac55f159d093e14a824f31f917fe06e8a5a8bef197c52445f38d5226520dac4150369004611f80108bd71ca43ce426585a609922eec0dd33a1087610e8aea8bab051c694430b875e0c2a2dcc13726e516b629b98c08b2f19042cb45878a6a633a2a1c21112e1140636f85b889d312742d644e18dda2c32248c7172e95071610381c4890b04ec9a641d58bee075223ec21b148d119e3548a7e88c703643d8445f8a4234ba0dac0dd0369117635b896c889b1acc2f544458cae30b2213c17902fa3a7a1f0c17302fa3aba1ecc7fd0f520ec460f43d38d5e181a1d3d173202a0c4c8b3436ba092416c2d9900086d302346b54303a25e5a841b442c18aca672a15dd3f10a0d0acebb88926855b1154153c0dd0d290a9667c8d128537573c8c7428f809a00b416183d709610a26364946284bf097c737845323e906b60d69097042242c2132c8a328d902ae13280aa85074b2c960801284cf026c2f8929a84bf11542288e60813b074c04e420182b6152a0f3cb2d16622cd4a0c8b3281ab088c06a41e19b865d020eac1d31a9103fe31d8641166d03565a681e0818303045fb817302f23f32060d0691fce061487e40ab998232f2037c6bf0e35002e00580d500de02ac00094c1016e235415f400b81560354037813f00920004005947b0182079c08f96f30052008407e990f303a4aa40ce850530360b040b2803901fe4cb4a6086ed0006) (q (ReplayFast.packedGroup 6 0x367ec9f8c6c8007000c6cf4b4b80062d2a5e5c00317952a160018a848d57000c35549f3800627ca3fec0030ff9390e00196949c83000cb9a426180060982517c003145d38fe0018e6c84bb000c12e497f800625fa193c003064d38de001983e9c67000ca7d4e3180065bda717c003262138ae001926c9c4b000cc404e2380065aba509c0031425040600181008603000c1804e2180065c9270ec0032c21386e00195089423000c5084e19800659a270bc0032b753856001925291b3000c46c4e1380064a72707c003250918de00186368b5b10042d6496381c6258a706c0032ce5342e2108d0a9c13048c090802100ea03221dccb6b07722f926e1c3bb2d111a363468dc29c0f05ec80c4a8d951a31aa702cbe317ca21245f54e03a5f217626fec2cb050d37ee35b86b5175d242621b863d0e4a112448494d111c937de29c84f497872f0c6f0c6d31bc118c629c86309beb514ccb5488f857e5f1c4474de18cba62da5e4c00305aa5a5457e4a7187762fc24e2cbc9166124ee4a389c5127629c47e34dd582fe24ea58ac69916291c36001870d12fd26d61d489b4977701dc5dd477d8a621df23c8c39d0f212f5e32b8bd68aab132c2aa4a819502237a3fbc50f0fed282603f8a08946b5144c3149c582e62712427c49d109d0c0e10a830286b704ac1ad45f38d3a17ca475c6d1146913d628892cd262e19ec21b868511d613d2459c6e31165371e36b922e8187035c0614a0980d2282242dc52f10b5370e36f963e92fb105c4be446785b2119a181c34d06051d3e324874e86b7082c1ad4db384223e126d7c4510925342e07996e0905b555c0b54317905a342a189c2b513ed0c461888313062d36b616184ac9b3f1cc49374ab7956e4a324dac9b502f605c4759458b8b162b526ccc93f04d625dc6cbd2c303b9364e5598ad7069e2aea3edc7db030605dc83047db9fb605c47e2434b8fb60d2c75d81811fb50d2e0b7816d1d2d0d161a583449a3b452468e90409b233bbc86149879e1a40fc8724971a3aa15848e7480d88461084406469b930e25c434d90ca9b1f085410791129b0f09acc51827088b7000c22d4d7b87165a8258ecc9b17da2c741a88ac48b23164468b4d39841a34e251ac6d7146935ce6ab851c9ae300c401a8fa8862f0c5c89e4d6b9a262e926afcca1176e0d3c5f8462f8c5e45cc89b82811dd9356e7ba915f05ea443241dc7151075349e6418d271759355e36886dd17dd301e68a8b9e96bf00c43cb4a358da6301a4a0ca3501ba395230dc61b19351b1e5af86c716e916fe235846f1e29088611085bf128134b62108d2c9a9342e437b90be930f04dc4c34d2f88de11ac7714d2d8836108c8f94d299a52461410491509a53083410b9130997f32fc5a04655ad7a1952693c34f17cd345660d834f17b92ad655a87f91901344e623834f17bd07c621081f08f3b1e7462c46558476195449f89770c6d34268e584bd2061211e03b8d9e80e3195c038445b88b612aa12dc1c10c8a096a333c667108e21c267dc06900ce0ddc67d4d0588ee63aa604c879181133fe6eb956499f3324c0f28b7299db1acc6cc4ce58e4e19b411892e699a31b44357864a999765f463a4cc38972130481745f58bea0fcc96a477d892e1df2660cc4f08f230f265fcb2707722c7a51ad1b11caa3be451a9024997b32f429a853119a132f666d853b19ed21b624b886c996f3224658c535195314c46264a3588aa28d2644d8cf189d314e6359441176e2fc463c8c971942125c2eb87290b022792616cbab17ca0d3c63b4c218dc62062604d353081d300e35f94fe97ef192497e4b2588022c925fac667108f1004423889908e64e3495f4bd78d7e137c92083f51ae12f36339986297971afc1619668849b09345b94bc985562da2126c24d16e91bfe2ed86fe87070e0cbe84bc3a892612a5ddc21d045660ba5bdc5312ab12d8635786f8969704f4b09432185a253149b08320965b1b6c36f8c98964b4afc4a6c28129e902c69209473039a02c2241c6bd0e310ff635785d70da6181c4a688e511c6226444685b70b6a612c37c820907fa120c09c81f0961b47148e184bb205924b6166892c95d717b457592ea83eb19cc0fa85cc8163195c05842eb911a1acc31d85db05d634f245bc8b73011193e3278b0c8933160c24c9370962b1a7c38e4b118d6e34b2587c49d29552c361fa86c92d310d2e8d4834a9617176ca8d4389859a0e222c4c7310936162257cc6b71c8d2baeb6692d4857b090415e48d3a27e3202350c3b30d42234a0dbc1b71b2d06ee12282e103752ba613f828122652b8e16d96848e371a7c38d4ae19452485a4d7cd9122e525b6c87929b26b5251e4b689af21c524ee4e2906303223f0a2aac93b0aaa251a56fc08516952ade1058215226d2ad63fc8aa998ae11dc6224a858d7e59a416d8a84844310acb768220950b2a241cc4a81952a142253fc1191916653c64d4a5b813602741584a49844a0762309cad915962b3456386131565291e6358c0f073a2ea24d9caa315b20e8455944098812419c86f81831fc921de57e85a911510e2e43b82371509091e4d98eba820758241c58247020600b251cd0f702e247824b6c9af12d9251e4a3918893e71ba43fe442f885e08824d7c9af14e23f3c0bf8fc68e0b18f465b46ab8e1a1c1435549c5830a062c7ef49b5a0da) (ReplayFast.packedGroup 6 0x5b8425e917f2d9a45e422889491c9e03acabf81d1196e1782043c12702fa41d407b81070f7a20ac3d987c90aa6050c2b6918f030a13bcb688d45010e0da4260844708a2393c776917f2ad645e407582b104ce296a0becf83231a5dc4776812701e60324092d5a12ec903260af8e4e811743042a9808b1f050296b918938811704a404481252b65021e06e808708aa56040524089832e0324352870308c640540be8097339e010428b8ced1b9237140bf918d0aca4dfc2ae81a30426393c3e787d308aa4da44289505014a123c24986410116022442e86612fc5084e109820d222244dc2fec3291d09157606481972afe1c0a0bfc46319be05fa231c0311f0505fe0649015032e1c0c3528097339e33b40be80410a2e4dfc2fe8ab682fb105420d917f2d9a45e2064c4630192463c0be817302fe3bb483a9173032e025c07c9767230e463c2ae80491c1e15dc5d6962710ed383e7c191671b4b0bcc8b74d5d81b2034c7278cffaafe3bb25ecc56323190326064811f00ea2f648b9817102f641d4a0f8eec97b3118c8c384210ace032408f813d024633b419d9137156e010c0708bd91f05032607c907502de3bb40cb802108c603240668075024223542be854e88c733b467f8d5d22e65bccb0694c120ea00a419d816f226e2adc77680432afe5cb4727917f082a118c22a918c9abb33fcaad917299ff05c467dd6f320e933b60978f8299bf15948c64cb780ce01ec03e81168bc3049c0798991020e08143dc87bd14ce0ac44198869232245e41f485e127092dee1168a66934755fc72749659e463c4420d89648147037405148bd917a3bdc23691a4917b11bc2358ef28cb339b4688448593463a8221ecc29260e02dc21e956f02d510f666f865918522dec011823b2c122fdc32b98311c1e4c1c99b88bd035e06cc576843d016e1184223816b090a3694aeb8347196e644cb668d270369337e21f8c2916f64c1cb4e823b117a088c05b8ced058a03bc0b541b59ca63bdc0da91a48cb310fc6148b7b2d3a196466f8ced878a1dfa66fcaed16f65a7461486592e8e4c1c11d88bd016e06cc111846119be157c07782c499bf10fc3998e170eb61dfa32cc0b715da4c1cc188c29196e2decb04865700464c1cc188c2904762fdc707843d0cb2485c6d28561242132de28c816b1b4a575c3b38586985308ec45e9307044602dca54811707e211825fbc2e302a650e25bdc23b016e337caba4b4d974a11e45d94a259566503ca068a24955b23c444699350df128965d88d5d174d280e7508e2d036a41224fecfad1c3e06d474441e182b607824fcc6750ed11e8622a87a0929b1eac3ef8c29017d24b692e81af254a618a37aced9062a3a92262c31b0dea1312467c5331405230e0f2852722b122de45b925091674f9472044bf8e4a2fda12bc64904b25ebc12b44b5897e12d482948b1a40212dc82647ed9c3a048a351d439245a48c2285c6df0a1518462e19499166d182635786d12cad169e4c584ae88bf143c22f450b8802160439584970872230cb8588b1108a253430443b391ba181a142c4970a663e9212cc6490e7509362e185a709be093464d86d10d8a319ca4c8b3b26021dcc2b8856b09ba132c5128c8b18ea1ac412c8bb3307a059453c814700ee18445a688cf292d096624b8c9b19161ac4322857f0da21c9c12c8c190f4e0b341cd957b125a1a8c2e795c714fd096629887272f56311421b8ce516e636145f68ad5059622ca126c5a7260215ac362949909ba137c26585c3144a09345998b31167a2dec59b424d89ba4c042b585c3144a1b14a4c80ff001a169c39384df049a2ed463489fd191a27e463b86db0afe0704c5884970a6223cc47892b50fda308460d8bef1b0a5eac5ba8c4704b23392126c4dd260215ac2e18a25001a169c39387730ae21b14a4c84df09961b441d9824d06de2ab41428baf18c631c4359834f19da0b2c24b853119fd0a1636895590dfe07045d485311755093612685872ab109363938c6318e23054c588d8511e65eac568824d057e31041de843705090ece2d386d10b860034980877309be132c1e58aad0a1623c44469665175e067c35986f90b9e0464ae383b304992ab65f48e71173518d660584791819142e2d386d1001a4c042b584df259662d41d483b3076a33ec65b849b2696142c25186350c56627455645a7a6021dcc362949909be132c64f8b4118da328c28e800d0daa2ee435985a70df2235c9d28b0b3185169e64f85a70c0933c623c8c5c8b4f19342e785d7258e169cc218c98944b1b145124cbd997a33c2710ce2106dd39c60e086fe9afb187c32699532f8528b621084150836461c8bf91791afa385a49ed32902aa642c11ec23d127901b6516806c9cdf04b4079959a9cdb12f425d91a49cd7651460f4e47ae5a471a6ead3751cb1251e4a38dd518f5381629c8dd58a7e317a6cfc5330a7a336a654c6990685251e29c853318d924ee4a38dd512752bd67238d9e8b0f161c57a4c89957638145f0458799122bd42c38ca89cd30e745d543058d9a0c12732c39d17b939861e691ea9b13393460545fb8bf6362272ec3bd16d5334629c8cd09cb31b5ca974e55877a2d92725ce4b10dd393660684791831392e37296469a132dcc6c28bec9987045441a4b0d961a330c6844e49822a2fc26b4cd6926e1391e29f85411899)))) (q (q (ReplayFast.packedGroup 6 0xfda0e8cc8d175e0d3c5f44199842a086433c417fa1ce309484241518c36021a0a7cad5075a3062064cd9f19f9028e03a941e811310dc3be405b8d7e138c6c584ab0d2e2d5c66a403581f25292004cf03009a3c6c0258ed900923a9400f806b01463a3400482e714361ee4419803500b60e7c69f8ecf1262075c05b83f712c9016e0448ec901463a340248ea500120b9c50d87bb104e057c03280690746092c4d69869057a09041898086806b0024c6a8a0680133a340258ed900923a9400e8069006a34fc76781d93036281c0518e8d00963b640248ea5006a34fc7678069003a076405b89c301123b24051815f1e463a340258ed900923a9401a8d3f1d9e4f6c034801d03b2606c05b817f073a098c04382090b1e049c0798eb3009a3c6c288810701921ecc3dc8f110f921f7c4439791029e0544794805b001216ccaff82af0bcd05fe4c4896b0a2614444bc89730d92249c2b698ba806b3a3401a8efb003a092c5248ecf05ee259a051ce11006a3bec0268f1b00963b640248ea500ce007474681991d9e028c0bf97911e5216cc6b2984113dd05fe00689f681473844032806902fe0b9c051824b04a60b1c043417f80923a940258ed903323b3c0bf93da814701247528e1114361ee43d280a28333095469f417f9e220124752812701e6013478d817d8b1e032693481068113065c0b580c901123b3c9ed8069003a07640258ed904c6021c10480df1d1a0124752804d1e36053c78884131321053e0268f1b00923a942d1935f1e5102260248ea50252013478d804b1db200cc1038e8d01121f143dc40c981c20b9c0248ea51d1a286c3dc88330f4a1ed40188129032e00d477d804d1e36012c76c801d00a634e4794814f1d9e0bfc0be87930412021c0bf8f110192012c76c8209010e007403481db2aae092c0518e1082ff168c416417d809a3c6c0348d3b0826105c7888f1f0b4656c470b414f85ce01247528e8d14361ee40188129009a3c6c0258ed9040e1f1201ac9d1006a06643dc80491d4a5da4746403580923a940268f1b09823c9c25e8f1f00963b641058053082a05f40a782e700923a940268f1b097a3c7c1a6801d15861bcc374806f006a3c44bc88db4829f053c0248ea503321ee40bf4199809a3c6c20a804b00921bd447d8ea509823c9c25e8f1f1db2082c09580530f8a4c94764856d133a12044c9417f94363a320a7c0491d4a013478d84c11e4e12f478f804b1db2082c033806b00a610540a784eb02fb15b47468ec901e60384c72414f809a3c6c024804b069a3a942608f27097a3c7c76c820b02561bcc374835b068e204c16988f902f900d6024804b1d4a013478d84c11e4e12f478f8ed9041604ac01a814f06b6204c0bec7c51d9215b44cd414f806a013478d841500923a941a6804b068e1bd476c820b0256006400f80531e060bc476792a104ca03740e882631c2103262c7896881130bdc50d4087811243040bf814f01921e7c4d18f83011243040bf814f019241d43cf80e7010e61d48c69187055a5e3a064c08921820cdc04490c10192463404490c12ee23bb47c18089218205fc1c59014829f0224860817f202a06648c3812d066e3e0c8c6814f20ea057cbb883d51c9d053e04490c102fe40540cc9187025a0cdc7c181070f661f241d3918f010e1524276814f06d2020c0be43a79f0606648c38089218205fc80a84bb1cdd06668c683a7011243040438199011243041d3808724be115404490c1010e01e407397111dda1afcac1935d1e890e9e8b3916f011243040bf9015010e3e0c1798b5316b235043dc830f074e44dc3d284631096393a231c0a10bba5d9449c8e851dd90f560928eec8717049c09241999c9e03ac92f40898716461c1ea8e4f01b2066483a8ced01125bcc80a97331f050f56abf819920ea3e0c1c591872de6405477680d319da0224b9941999aba02240cc8f82871702240438bd9159d0cee17384f0866f05fc80a80f31f0505fe7c180310276021c6e587c300a63bb40bf8ba1019e03acaad8e4f22ce04c41c5907526ae463419d83372eca2adc3d18a2d0f2d0e2e04387c317423bb40758e4f07161e8c1ea438b9f0605fcaad916702621edcacf417f810e1f0c776955532aa05fa133c26b127e25dc1c5417fa2e641d40c3817f157e0b6c1c9417fa2e641d41bd916e8117034401793832ec9021e043808b230e04cc7c1408b810e05fc67690c0810f021c80a808b230e33ec13390c10112022c8c3918d010e40542a987a11c9e118c09f811f2afe00a4b968f4488c7099c8608089231a0b043e687ab0aa61e8472780e12ac633fa133c08b230e05fe2b6918f010e40548c6804932aa41d4277967f004e00842518acd031205f6b9c8eec81173e0c265857d010e40540be813d0062372c4bf842104ce41d4bc780f50f6a022c727967f0242009c1979137008605fc3cc99c7040e4644507911082fb459c0be8da50219099e04399552029084e3e8835510c505f62a987b50f9e084c8608d5d02f9084e1098087202a04ec8b3808b1c9e154c3de88692f1a46443dc80311b961084b3f81212afe014c9928ab71c7a0cec440833f1c25084e0458e4f02ff55fc0e8417d8112066a045c7b90f4a132c8c68087202a15f422a813b12921cb2043c08b1f0605f483a918d024e03dc2a981070f721e9404391870842) (ReplayFast.packedGroup 6 0xa7442a8de70cea290c31b41b9932e07945284105809a012c0238104834311b48ef4067808e00240338065009a0124034806b015606a42a281b908da41340c09088825702f46f94129808e0024026804b08da453a055c047009a515c004804902ea11b4826403d815600f448a40b985b64f5201ec0b90e6a02ac01e878313ee046e0058d66807b00f405c80ab0ec2242c4ec89e100ce01940d480470092143c3d441059da211b48a140b98236281c379803d00ca012c00c801f008e01a403589f72f5604a4cb88761087e041416380b907ee0a7415a8a65138504a60558dc08237046c055812901562452094c7711906326c23f8a3e823702ac54b8a7b08fe2902055c9f7007a02ac08d812913fe175c4e88d59139104a63bb89f7140e146409485cf0ba227a409589d9139211e44cf412b89ea503c4e141298a324ce44798899139248e44e8411b82361dd4506411b807a02ac08d8a0d0b621dcc2a28a9d152e175c3eb411b815600f42b7856b02361d844ff80690b6201ac30089f70bae2744485804d008e01248f1841f207e3a8c25e8f1882371cd43bd40ab939200f42b580ab0eea1ddc28c8065009a012c034812914aa2a4454d8a97091e1b9c96982c50b9a172c47988ef0c3e18b42e785ed274a1e2c54197d3023606f41368942825300344e889670cc20194026804b00d2283450389ef0db618f435b848f0dce5a0c16285cd0b960e8430f862d0bda24c49ed826c823748fc4c096270aa102ae01e808b0ad6154424d92f70ef5022ecb889ee807b02accb889ef008e0134055812b1392019c032806900d61dd408d804b007a075c1b584b70a2e3c5c8a5820d025247f409681a102ea06044cc908702be13ac0458e66834324742eb891e8253011c02680ab02562724033806500d201ac3ba811b06d612dc28b84231e2e035c025914b041a075c2a9803d0ae2002c87788ff025226a40d0436b939211bc033806500d202ac095806b0eea046c023804d1392075c235836b0a7a12ec789800b12390dae023804d015604ac4e4806700ca01a40358775023611ac78c8a550bae29620ebc04d009601241b5846b009a011c024846f1d3904ae4e480ab03ae65c40268047009229dc5258401159e14f42428f17022a02f44ce982112ad02ae05589c9025611ec23a855d0aaa1fdc4f04555808e01342aa8a7c8abb11d4055812b08f6272402680471496155628784ea88eb274409589c9009a011c024852f090a283423a890a88f7011c026804913922a8429a8485122a297449184758a6a10e4026804700924b4c24b88ef25be13f42ea81810ae25de2095c0ab139201340258047009204ac5508a73122a249c9a5855d1246056c315857109be15044dd8999153a2974242835102ea269478b97a108022a4a095c9150aaa27644e4806700ca01a403595d9124e056c2ae857109be26b409588e311ba22349148475124a4b4c48844758996013401e80470092168c5118a61153e1b5429e86af0dfa2d84242899908ea11ec10c88e927ad04ae493815b0aba26b426f8571099657644e4804d007a011c024890b0aca234447785a31202288c5308a9f0daa14f435786fd16c212144cc847508f604acc7f45a3876a640a2b2c92702b615744d685712bb2272402680470b46288c53086470a7a58744cc847b0ac9168e493815b0aba26b42b8804d008e214c1da8999070203842b2c8cb27ad157624d95d9003e01aca5a45558aa62452055c0ab08d1145e02580470b6611b476a44b7809a011c902846d1e49123e3738f42820b1934361801d00d210fc08297ee88d327844e481d788fe27da082c43f003a007c03585c303ae0414ab940ab8eee1dcc12680aa852f123c8be40ab80ce0194034806b0156214c14b8a448157274423480ab139111a6023804d0036006400e801f00922a6c51d891d25a647f424288ef096e12f496f8f17030211a436284fd317629b2055c065009a012c01e8047009201a403584eb23fa121409684bd1e2e452c23c85c30c06481433b820d22fa022c16382c51cce172405b80aa8a1703cc0924507809a011c024860e86e71aac1b944f18d8a62ea275c5bf2405124e3689661095d123e2368ee889030afccda808688c71bac5ce441380020e9a1eac55b0ac246221d3c5552302460c2ac90b884af06f412b43a397760b121c5c6cd16a2369a1becba917c60d3c63443478f8e5d3217fc54506265f3c17f947b081e0d6c6358347001632721a3c3470aed0d6e2a285070a0a18ac34e9650868f655458642ff8a8a5764a2082ff18b50c4e15e8312866f19b4cb642bd857a0e7419b8e4d1a850cdea4f956c862755b464e8c5b293e0bfe23c8c4885ef22046d342bd974e02c45d58bb3173e2edc15e98f90c7a259cab689951b9e150497f88f3274a11e45d298e92f9a195c05b893d175e0f8c13986b528090af615e89db17650af65d380b117562ecc5db85452bb211e46a140b1974e2edc5d48bb3169a276cab680b7092e2e7c4b3863d0e4a26545d3814d0a6610e4330968d10e221bc3c688a7111a239c47a98f717720af439b82f7176a1b540588baf0afe0df4c4a42f78dca1dd4c8a9501144a08b42e7963d00e10af64b3967729121abc5d78bd717690abe43c95db0e310ab611a850a84cb04d406f8da884ab0d9457e42078a4e4c520ebd7ab0b86)) (q (ReplayFast.packedGroup 6 0x160c2bf841d07cd02461978dcd067e0ce40868de3061e352c9718091101e227c0e18ddd05ee37a4c7085431b450bde2c0857f0dee086421285e883870434a6e40919a963734691857f0f6a1f646d98da3035e0c343648da7009a352c6f1978f1aee6554048816a8363160c2bf83e6821b352c1878d230b0a16040d88d8d021a129c25283271b9a4b8c17b92dd05ea368c3d081eb038636c4c708de8821b06c46c68d4b061e16142c08ddd021a12c41978db1089a1e8a258cddd0f0e04340d88d8d1a960c3c2c285811b9a0bdc25886c90f3e36c43d1c1eb0f431f843da97052de635da3cfc30f061a32b46d144b18f0e12c217bcd23041608641088db11bd2368c19c833f05ed1e1e07e960c889b08246dd883b1bd504366a5830f009e16142c185810afe0b9c971832f1b6204343d987b90fbe20cc0f5806107cd06c609f8d230666352c187804f1a4616142bf81b11bd200e46dd844d106e01546ee84a7094a01741938da31b1e373417a81c7325249c2226c44d1a9506c60d88d4b0386377402a8837089b1ef422699551aed1136027959e83870c3c69185850b02129c25283271b9a08640f58db106720cfc6d341b19a96013c3f087b532aa567c6bb405d885a00e4bc88df1044e00ac0d8844d1b7e5c0202ac5830afe070a027c04f1b1a04bc6a5404f9a96049c6b081331bc653040278d61024e352a027c30f00aa013c02e85850b0616043cf8d352cfe03c407c8d771a96023409887871b9a1f8419781eb1b611e7e07397512cfd1e5e5678acd0a1e2b623c9d1bd2052063c77e4791848e05c40bd8ea88ee300345d2468d8cbe198462e4287850e045429e84010d191a2608a92f912263cc41788f2c8cfb0ec421c8537029a542c344867d0d061a2c43a472d876a1d3a381c77f09011bd600796b68d8714ccca444f1849a13c2355c7ed0d4b5304aeb4697893e0b8c6d34653a2d21d848b541c18382275437f813906aa635a307c865028215f2301c4ad137e12aa2e9c5d30bae30ca2f3c52f0a662b022f0c6b70d5e2ed40068c9a85cb53040918121149e12b4255802900fa52ca11fc2e524d608fc14f45d58f8e0d1c50892ac83df07346c1970703de5fa22e4c239302d168e8d59151062a41420b0c10102c10bf662785a3159906fe35885db0c761b4447988f1274a229c44686532c62165400996650402125c20e81bf05f90a2e145826c87b30f649cc8ada86670b4c3668e4106664a1a2dfc115204d04aea7e83c5025516ce0a682cd073a205cb4645b1857e021a2b2c3ef00590e2e11a8790801300241c5405b8012016a2aec009185110f6004843c83c300240f04555801224f211ec0090479145e0048dac8a0f00245e541038012040a25dc009150912de0048a8083cf00240f3446580121192251c0092fd5123e00488a881530024054444b8012112a08bc009022d11ee0048a2e88eb00246e9446f801236821f6c00907d911ae00489b088d30024526446780122682226c0092e9d00e600480388023002400844458012309a21dc0091a6d0ff600488ec87ef0024653436b801221f216fc00905bd0b1e00484448587002425142b580122d1213ac0092de1075e004827483730024576412b80122a52094c009151104160048a8681570024995408b8012119a040c00914e901ae0048a6e80d300244644067801229aa032c0090875013600482c2805b0024016404b80120202024c5671fd9011e33083fc807b05e475f401da00a453c25e9152803312d44584009807a00644fb801d08d200246cd89c3003f00341fa948f0c9d00264fb804913ee27a417393db001201945038a0d009a007c023806b13921d1428c844d13fe012c1fb93c48097527c2a84009808e0024026804b126101960238009009a6354c0d940b12ce4f6c49889e900970704892846d139101260068966803738e44794019939200f400c890b133602aa00cd97100d201ac0458601020a006400d891f122224642eb80488037012c094806500cd00660258065009a011c3a2891d137265c4548804d003600642a28a5514da0574200814d21110416025806532e2006c00c800b152204142a2856d14aa24740ae84010a0d0416094804b8036006400e801f1476002ccb88a37003e007400c801b1476022c51f85d700d201ac3008a2700930134025804924124bb425e8834811727244858047011611ac0824129809a011c3a2410580ca04140948952820b0194082812980ce5072082c6e512ba002c163884912aa02e62a2857280cb0194cb8804b009202e415a812903ae0dac0828a37121e3ecc5134105808e0124082812b03ca06e474d811512310dae026804912b6240c4a989510802045481b4129878a253c15a997113de04a44e442b5931a02e637683c3017101964fb82b507520194cb8836b00d201ac300804b008e382c4b7436b8752011c37280b906d60edc4c9846b817a00221b5c3a90dca02e4cb88919121e2414094c1e502510ad61d4806503ae240c1d4806503ae254c1d4806503ae0ad44af86e512ba2544cb8895b008e012400582c7109225540ad8628858f173c2e887190d7a256215ac3a900ca075c4ae895132e2256c0268047009201a403586f30bae18044a9890308023c640c6904a83af21546f38e2e80cb01944a789ad0762242a032c3a90e5e0194025804700d2) (q (ReplayFast.packedGroup 6 0x2b32041c55723a9014e09d8053023d015608381312329014ecaa907f027601448ec8ded00423e6c42594c106665ce472d80291e060624029973708e2391a029ce5b1e06034401387af0f5a014c9b491952d6255bc1258a491271014e3db80f10262041a028cded00a204ecb6f808d232a014c2b6960d1f3600a407880fb026256f48e38045082a0154ba9884b1cb501568ca820b042a08641088085228245bc8ed911b01064702029c05300aa037472d405580a655fc06b8f0280a7473c02a8e5b01a641fc7cd80f5011a465409c8053238e011420b8799042a0844042916f223647040be80d480a7034c83f80f500a203ac0469195027204ecabf842100a61e64102821914ce476a02ac08d232a473c09c80d320fe014409d8421023e03c47cd805508a6470404880850f310236028813b01564504aad808d237d02ae1978120811b02ac78180d320fe02340c3805101ae014c6f6897f0d9a1a6409d96df0502039c05f87af01be0c3ca608373239e3e6c8ed8133084a2d7a06fc0ab1e06034c83f8187011a0a0402880d7017e1ebc3f180e700a637b44bf80df1cb63e6c07a80e923b625343d9978f03da473c8e3856d0e1e1b82074cf9b045a075c8e780d72de9039e0288ded12fe1b3409d820d23b61c34b8e40df8502061c3668593142a092c3d787e31432446cb438a490b4206ac8ed820d2c2d034ecaa805081571704028d0dd00a2298c06f91ce80a302ac8e380e921ba01449e7907f01ce556c8df80c5239e04dc0cd87cd0f56609c781808d0806285cb7e827722de4504114832f2ce226da028c0ab238e43740629195026a03b48e7842101ee5b34abf91c11cb6034c02885fe81ef03b48e7842121ba031402980d281db02ac8e380e9885256d4b0640aba1ba37b402280ab027e5bcc83f8f9b006203a48ca80ed02de05c4b0694c12dbe3c0c8df8027004203ec187833d1b4e067404382650c4210649e38a0f23b503b605596f320fe3e6c07a90dd018a5b3a074c0ab2de641fc7cd80f521ba031407396ce8157473c20b90dd026e01140628f9b01a64f3c83f80e7033602ac3e740e782e2556c8df40d39f36034c8e74085a32a084404240d3a1ba00c409b937f232a437409b81a30426232a042c0852235031606c80d3018a396a06fc56323a90316abf8f02814f15648ea4085a32a37b41058215043245048b7808523b5024602296cd238d023ebb88f02810b6384acc825c810703c40d78881044637b40778039239e10747cd8083232a05042698b7b237e471c04281011c3a41fc81a84bd03060cec1ae4085866216f2041c039239e04e41a6841d01e2008401481af04463e6c24796a103ba098c2c78e5b0106115c8ea4083abc20fa2035c4230842476c01c91ce80c704cc018842133990156153959e809f088c035403f842e037c4c84007800e01540b54007aafe37940038d6100aa363469a8175007e377402782c10f9a20e40488415014d01566a580551aee001c6b08041009e161407b80310b061bd40468d3501065ce202ac0ed00aa378c01f8ddd1bca001c6b08d4b01e6050c2168041009e16142c080dd024a041c69a87b301ce5a443ef804b04ee08140f487991b62108c2178de880ab001c6b0805501e6352a02ac0631b1a031421080071ac201042c2858300aa04346bb813d1a6a03a4047885f0f0a0214076413d80c6363402a810d2ee235da086cd4b08422d3c6f240ed82be34aa074c5611bc9018e21080e10ace352c018804f00c621a402a84d480c7013c3ea80630335015601f8ddd000e358425e8090807f00fc02a40a78b061604236840480c7001c6b08041009e05b40ba81771aee34d46ed8cdd1b76037c03182150412085c1078dcd1b6237a46d181af06520a64a2a403f906e1ef40038d612ed2352a003c0072aaa3634003803f1bc65b740b2403f800e352c01f8ddd083a06c441b87bd2e0a029a01fc0072aaa001ca6080071a963634018803f1b76013c6f196cd1bbe03a4b378dcc81d3085406f8045082e4c943dc812301e25eb2062c0311a9502ae3da978e814f4be46bb408f809e135201fc0e91b1a02ac6f1856701c2013c2c285831a9600c40478d35007e029c07880f91aee02340b780c4814f001c091408f81da34ac0038d4b01d236340558de3084203840538dcd011e06746ed81230062001c01380f9051a35dc6d881710086082c48b40ed800e03a409180a12ea903163c28cd88157029c6e68007009e16142c1813f085a03146f4822b151e02ac69a80ed007e34ac0178085023a03c437a8d4a818b04fc003804f0b0a160c10c8423021a368c111804b018a03b469a8d2b007e00bcaf980850f0a03c408e410d8432001cb6e8d771a9620fc0e340e98276001c09040a7800e59ba048d6cd1bbd001e027810d1bc602446d88007027a0cac6ed81c31bba029c102820d041237a46dd80ab01de03a40768d8d1a6a34ac2b3817b050227aa053cd4b006202446d88043021a378c187804f0b0a16040f587df0fca1084af987951a56035cabf8d34800f02446d8810d1bc60c3c2c285811b9a082c0f587e1105e001c1938ddc800f37340488db104160c3c2c2858103d61f843ec8d4b038e368c971810d1bc61f9c45282f71bd21ed49b4804f1be25e44125802b2e02111c05b81071a56001c05341c78b0a15fc17a81c6864f) (ReplayFast.packedGroup 6 0xc34ca885f9225e010c187877b00c729fc04391b91cf23f0409e80db0262569c40783588087599c135893f026a2bf418699510bf203240de80ab049605b40b88bb511d62ed4897877b010e46e473c915b1f82074442080db008604c4ad380630dfd05c63bd813d237105b61359667127e04d457e830d32a229fa09ec03105e63f0209bc57703cd04d611d966704d64b941c88ccd019202ac49f87330ef604d409b86910d3a0cb4710974d295a15dc964800d190104de11d92e507226544194813c826b032411d966704d64b941c88ccd0e6604d40b58141026e0dda09ec73306de04de2358300826b0cb437840c98476599c06486910d3e1a7437286eb072e056c256812f801604ae53f8c6718ae2b5463a88491925032649f8767015603243c197a302d606940958ccd06e904ae985823b04d6599c49f80ab1b7e5e8c095812f072e1d9c064878302d65a442b8813502b658e457e813700fe089cc17840d14fe314c644813b0272168c45e91a7204a12f4626413795fa4c2c11d826b2cce24fc0558dbf2f4604ac09783970ece03243c1816b2d2204d40ad9639022e3664208802b01e2103c09b813b98762b1c61c8a7f19122e945b88dfd188504de2fc878314fe314c09b8139985a1e7428884ea826f25048da4135806a05aa064c93f2f4609ac3b380c90e66599c055823b1b7e04ac0978e430eea05ac92f846b108d032649f87670eea08ec1359667015636fcbd1812b025e0e5c98596390e6605acbb0815b1a4a1d9c3ba86bf02661c7c70b800b0192097c62240c98d5a0322099c7110b3a12aa097c1bd0d321aa41c681b305c60b54ad692e52d3e01ec113812f2ec2059a097c11d300a1d9c98581670ae212a404d81672aa61dd453f8c5316e2322430c85e101a607443ce96c515e104aec459494824b0b6c23a410d884a1362083c1b90625040e16a8afd104a5d34a56857481fb5a8407840fba676208ca8140f7a4ae2374981845e81eb1b9424140f3aada00c2078c5cd2dd2171a076cacd17ca045462f40e9a28a45c413e8f0a81cf0b4411a866903ca4f4445a880b113a06043c740df8d321c6a06ec699036d03664e28c6681af19c4231405b80f2016a06ac10f0cb1034e187884081a31ccc5e440cf816e119202bc07f00ad031639a82bc817f086c49640ab8e661952053c0771411029634e812a81231ccc34b408f858e10f2046c87f05d50216349845a810714bc592406b871e040a030c4e309ca012a02ec3111a39015e36483f32e925e6a029c691195101460c881931d3100c601880cf00a21694781405181ae00c6018897100a600c48e78051206a342c7cd40538062473c02890351f3603cc0938041097a471c08387b900ae5b24029405780a240d47cd80f3024e041c3de88690f72214401891cf097a471c03084db0de6015c86e805d232a623c1058221228101760308205028201748ed82170bca45bc07782b1238236bc8ea405d8282014481a8f9b01e6049c21585bb04ea023a02bc051206a3e6c07996cf032e014481a805702da05dc83f91bf010a50ba018c05d009e00c486e80c50aa6014481a97291f35017601890dd018a014481a8f9b0082015c0b6817720fe46fc66e808700ba23a420a841b00a6471a02ec209042a083c8a091950bfa446a018c04f00a240d42b691d9006261ec0c2977120fd00c602791d50ada47640a18051206a3e6c0938031008201743d987b90f7e1f243d288cd0982471c21481a7022e0814041815f1cb603742ee9325084601ac05291da810747548ec8051206a41fc27783691e060aec566405d80a240d4bb48f9a809f013c8ec8051206a017486e817905290176b9f804f23b20144c3d8083159d013e02890351f3603cc093804f00ba0234b48815f011f3c0c72d812523a9023602e804f00a20234a178056811b43740708051206a02347cd405d809e014481a8f9b01e6049c08387b30f9241fc0b496a71e065cbc1b4404f80a240d47cd80f3024e010402e81430122023c83f818103063c0c8df934d13060a64043919522822adc07183150f32041c96e8411009e1ee2047c05d02be396c8ea8051206a3e6c0798127024a023a048c05d04ee014481a8f9b01e6049c08387b30f5602440af8e5b142a023a048c051206a3e6c0798127020e1ecc3d5805d04ee41fc048973f1e05024606b96c680bb014481a8f9b01e6049c86e80e100ba015cb98405d80a240d47cd90dd01c209dc07981270082041cb9887b90f6a05dc3fd87cf237e068c1488299010e450410498e509160ae2027c2e700a240d47cd8127006201048ca93c7009e021c0718215264a5d6c21191c100ba476a046c0f3024e5cc2042d9c905320214043405581b25c6a029d6cd23810146028805300aa02442bd808c8123014c86e80c501560154048819b1f361f3c3da805321ba5c14053409180a6024486e40ab80a6437402891d902e6029eb79907e812304bc7cd408d80a6437402891d9159e2614c428173117e41fc46a92f880ab014c86e8051014e4762029c05500a601442b940858412450202ad95520fe014c8e7805123b2156c56781890f863c0a029c05323aa01448ec995520fe13bc2a98ded298259fc07880fb01fa141402a91c11c2e0cf404291be80ab3e6c02891d909de106c22883e50a2a062c43d91bf0f6e556c02a40858316))))) (q (q (q (ReplayFast.packedGroup 6 0x162c5c981930a22249c6654099834e0f141e197c70372026cae483a3081a05c402d408580d6069c01a83c507861d843b98775010a5f1c0dc8d5f013657241d1840d027235aa042c571006a1d840428927006a0f0c3ba846f1859021602d806b078a1dcc3ba808527f2186c5c986af26120362042c06b010a0f0c172408580b60f1415f806b006a0f0c3b987751976066c2b8803508dd01ae2b8803507861d7c3b087752aaa0f141e18099015e582425583eb009a01ac0424113857e24a4665858b01b214cc83d8ef70302408a04cc55d2d1e57c4c34809906de068c23084470aa606ba04cd5f130d211842ae82bf2d1e364c04c8840806b0f141e187610eea051c0ad838d033a15c40af9691006a658402d813b057e06ac4208c2d0362118404cc79d025a02641f896cd022e0a5c24293d723fa081406c81df02265bd20d8c7750ee6357c2f086c70cc635ac2889309121208c459841ab8eea0dbc3b985530356111c23081afad9a22f40da8c4d0a66313a0d5c1712d9a12aa0b8c36f02e222f45d38c4d1872316c62c86b3261104ee1e18775071a0674cb0836f078a5a440d3815f02b61d7c3b087730262023cae483a3058a08ac1119829258610340b8813b14fe314c09c85112361068e15f858b1c8a458c8b097e51db5067602d83c5033a056c3b083c303460afc3ba81ab0212332c06c85330aa6040c04c82bf0212186c1b790cf10821b1c10a879d0002077c1559879017a1a6c49584cf26fe3b120d5d6a702d5068eb6e8574833b056c1e283c30ebe023c234819c80875a9cace8042833b1d843b987750aea5b740b596a700b60dbc21390cf185a066e6af85111ad5064e77a9078831733e45f64183828a1c5c1d240a184660e6c58581831122051c3f781690142096a0c3cac5017a30aa0c1c2cd161608cc1cd98a682ff0e6c00398d8823f48fc59b40538dd61cbc1e381f92b8e5f8458380533072384c08f417da8f202dc52f41799c9231aa085c10b00b505ce16a996082db076c182413d95d23b5413d8ee880970d841b1804a826f26d40bf41339b260dbc8d9405b95aa2b24099805b026a2b3412684df1596002c56b86d515b604f43fa991880b704d4566813715b218f4891817311ba016c56d858709ea2b1c0068ab3247e5874551855d157d016e891816d15ae35bc3ba857d00b615ca0b9cacb026e05b456b912302e604d45668ad90a222b1c0068ab30d6e1afc587889324521ca424b98b115b654043728d6f0eea173c564923915a619c4a06934f01e22b44194857f2cea2aea0b9d303026a2b34565868f159105b6891800d02da2afc09b813d11ba2b643578135159a1ca45598995059a2b2c24b86d5000e22820b6c137001a05b409a8acd120e184a0b6c00d156604dc09e88e5274a15745518b0b291a2b4209ecad90d5e18f409a8acd2822181c39c8ac70f2e00344ca855d136504de09e813715ae0034559843f1546222458585c315a104f609b8ad7027a2b3c0b68adb0da204d4566922932322b220b6c773260104f6bd58adc826f5eac3628add159e35343bb8602826b041c8ba8ad51592126ca3e84fa820f041c8ba413388fe2b3a083c49b026a2b54099877b00620034083413589be2482099c49b0266117426f92f68267126c0998ac70e8e1e0412692f682672b5423c8ac8825f0b2c26b405b8ada0694aeb856f00b6300c116811681bf5a746cc40dbaafe0a72055c23704e2188c133409b847604c41cb80432f8e02ac075809b147a497c26f930c8137026cbc281312c1208ec1cb82e3008602b416d86992f8e1a7cc0280db026e1d9c147957f0b0e1d143ce91b681b704c411d8397008603ac06d83072619036e34f8699162a137c849409b847604c41cb82db2f8e010c09a813701be010c098823b072e0b8c09b82db02665f1c09a94a50d3e60140b6809b025e18ac3b385c524ba036a097c16d0266010c098960904760e5c17180ad026e026cbe3980505b61ccc34f8135027a00b4a5286a904c24f9c95182750b96074c09780db8b0e00c406d808682e330b445e8c4e82db04c40a0c23b261a0e5a09bc13104760e5c09b813d82864c3209bc23b02620e5c02180eb035215c498641358282359206fcb150136037a099c043047604c41cb960905c602b434c828e8263057c021412d9b261e7429b8c2c8157018c021409b844e075a031c15f2461010ec27823b015636fc064804300c6161ccc584df062e485a031c0c9047602acb33826b00c64b941c88397302a04c40ad809b13061dfc514921720ba39dc9088fbf1e4e04b4285409b8476599c135806325ca0e5c098815b07220504c0a83a9199a010c37980c91b7e02ac49f8553022e15cc208871308d212ac186836d01365dcc6c296910b0e200409989fd14062644bb48127270e34a2099c1350266199462e413589d612149eb91fd08aa39d4733413398b64b346274131819215d40f3406395fa08ec031804304d636fc49f9667061a04c411381328263588449040638ae6010c06480ab0efe33544904043826a2bf41359667061a0324055893f0ef6010c49b8227323a60e4ccc81370ae606a2021c0c9047602ac3bd8087006204d41359667061a2adc021869f072e092c031815b25f2161c06dcfbf20ba46dc121915880c70c3c3778062808704d406480ab127e599c135824b15fa) (ReplayFast.packedGroup 6 0x143ba80471936510460c8c670d5e1b540358c75029a14cc0428b730cea0f1cc10856b18ae00d421c812b19265a340088666810b01ac63a9309188a05341d888cf059a2ecc508849f00a62cec1cf88c726820962035c6ed0e5e151424d8d4730421ff46228b731766191cc49404780b61bb400287730eea1cbc042863d008e1514493849b2696351cc1081470ffa18ac189921d0752178430388dd249e18d4a309577059a2d6a023c0850eea1dcc002863d00b6154c04c806b008e3044c498097801a2eaa023c6630c7a1c94005805b061e1cbc2a98097181e303436a85e7092e502421c8047181619c40068b9f291a30542ed97b1011a035459588bb045e195c05b86790c6e0aa44bb40d58afe02343cd40978c7a624c33e809680d731dc0358c1a813318f4392800b00b6026463b8c6916ea306c62c85330cea0f1c01a866108723254361858110e222bc1178bf48133002c02d830f013200d4023409996ce2d8c5b48b6b08721b0c006878d01322d6a023c05b008e305c6328c5518e610e4361800d0f1a2ec404cc8e72ed9011e357863d0cba011c60889d713a6317c62798d12896100444a8897099e2f0c3c588bb03325db44b19808808f175c58c8099139e272c62680470147003452340998b0218f402d8849092e303457c8097801a2e9a042c00b00b61dcc3ba8ca1010a2ddcc108545006a325c2eb8a8c810b1dcc63580050eea328402d800d0daa30745db82ff059a1acc4678c7880d719f462c40538cae02dc2e484a2807f2aac1fb8b12806f21242e7940f0ba500d6bda922100a61b249a9402f8c5a11f4b65826e800b00bc16d8035292a0494002834d0e86138408787750ee6154c01b95b903f214642b5856f057e22fcab08afd2d4200fc04b805b16b62e9c05e8eb9119639fa01fc58b27f2332c30d80d90e4a1b54462803f18ae2cec5b989f113ea10e405e885b247e1924118866f07f6239445782651a6100fe30d940917261b5424b86710dda00fc5978b1f017a216c1fc84ab248217141f89788807f1b54392923f0556238c046924116dd00de01782db006a5254002834d09c21dd41878553007e15ac2b7875d15fa01ac15f88bf010a17e4181803709565b3404c8621174e4b749ee4099810a00bc16d8035292a1dd43b98005069a138401f875d00d600dc9fc862501b2049466585f90e862bf4b50810f013229fc5808b71055609e459785eb167100de01782db006a52543ba8005069a138401f875d00d60afc57e80850bf20c0c2b788bf2ac21d0cb50856b061e154c05180371769028e2fc80972646352204bc34d1ab6220c02d817b1d960bd473f406b85b654ecc32806a810b00bc16d80350d923834094839080d70b6ca9d8cd3014654c201fd7ed005f00bc01a803f00d6016cc13803a80d702143ba8773006a001428c856b0a8a01ac0a38d931082357c3ce8c2d08720df4b46878d11ce025c5da86b70fd60e849848b3d0aba35aa04bcc2d06fa357ca048d6b02ae054c255969d07d600b2042c02f000a1dd40428841001615d2042c00500d70d3457e4045827a03a201fc03529a900be01a856f0ae2575c98694bd0edd0016002802f007e1dd40b9403f800a15bcbf6402f800a15bcbf680052aaa00143ba836f006a15bc2b8874b005e4c3c46f803f2462044a01fd30f2aa500be017930b2d2100beadc969d2616080c01f9901005e22f46678bfd22722b9201fd901005e22f45bf4005807e011402d8005025a433c07c97ed252615d2022c75d000a04b401a8775007e011402d4055aa7e54c2022c0551d7643140c680451fb501560428045aa624be403e807b00ea1d0c97c82db292a0e44b4e989914f204e404a403f800a04b401a805b048e1e4483b816f1de100160968035000a22fca17813a800b0014985402f81aa344481184b920390016096856b02da507c03a95310d36138403b80792afe50842ef8241006a19d404b829f0eb201ac3ba872f0aa6016c017840724fa0f5c1108d7b19ea34b40c98bed007e43349478e35000a431a01fcd2d02e205d410b803f008205dc08a81f1233100fe8108e2700aa406a017c69b09c2177c01f81ff2f7e066c0b8819d203e4084713901d084200bc022937f00aa083c80d95a91fe106760bb919b1ca246648cb802f08aa25f425e8c3b041e1184ad491148337177c8668fdb219238d486584bd005e11544be8c3b035a5e44230403f83ea180401f8fdb1e9a4a3c8768990807f05c44068175042e00fcb818f30807f05dc01f8f86832712340b8867702eb46740bb902482e3401c0bb915e82db04b401a953b2a7a559c09dc05b0fb641dcc0890c4825b01ac3ba836f05b600d409683928133510463a8b7318ae19bc04c412d80d61dd401a812d0eba15ac1b782db0dda54e4259821f095662640fb81398dda1cbcb66945d2f7e166c2cf8e311c1a04041ed802c825b1dd403597ed06dd02663948b731926315c59d8bb30b0210e4118864910e648fa035c06b0b55021648d81751c0d01ae16a80350d9a01ac9318129252101ae01a806b010a1dd447e812d0eb2284c2f99291290a091404c412da90a4a4431682452d1602660a982d515fa05acc05822517aa0fb40b64085806a5512035d4e1006b00d40b283c52aa615c401a83c507861d843b987750e9601ac042809908de0afc1b7892927f2)) (q (ReplayFast.packedGroup 6 0x16a07fd4c10dd23902051c2bf1996021a050c685260613f2007c4f1024a03fc05180050eee003c21f80a119462d04c618c6d0daa31ec24b87291772176c04688bb0b2e36145bc40a1824a03fc3bb8553014231a409c97ab187504e6368843f1662272c4e78ba90382170c63140a181fe003c278843f01460de4092830f000a1ddc36d80a1175631dc4eb89d316665eac61e85c3322e31c4ce18b0b0dfe2754444887f09a2133c1aa8489245222ec3ca92cb316a165c4148947077d0286051800f0142051c07f81250eee02243be8439027604e462c413baf562e9209cc0ff0146003c05081470112197c9de88f1092e1b6c39386c5011a170cbcc8c4081431b1416d977c801f0284bd58c0b087e2cac36284f1182210dc07f863f0eee306c0928b9f000a307c36889a71356028c02d8539316a23cc47893a51132229c4468b0b182a193460780890292052c007868b059e33945b181392446305a09cc6b30da2175c6f085b73012612c37c83ff04120d5c3c4400f89e20284608805b000a307c07f97ab181604945cf87270eee306c3598539316a23c460780890296052424b824d0da2269c4d5849926e2161400787b90aa237e4bc78d5281431ddc00280ff024a13c421f92270c9a04ec0508bb518ee2cf41cd812c814303fc3bb8005024a10fc913864d0276197c31c872b2f5613c40508ba5175e2c8c5d58dcf0afe08cc21b88ab095d02863bb800501fe049421f92270c9a04ec27886c50aa60284497892b166618440df813900b502860cf80a1323504ee6518bb91682028464841398da24b2cc4d83b51819049600680ff814600143bb8c9b193e1b4407f8c19087e049416995c30b8618e4645805b076a319c29f9537141629fc3778d7c825b4acc02d41259766016c21f8b3b01fe30640028c9f076a62ac9a288f73206315a07fc005193e1ddc64d86d101460c3c02d843f07fa170c59d8d0918ea322cc5682310afe191447989ed18ad028e00287770a3a049409680a31936319c07f86cd1bb25dfcbcc83a9188a051c63383fd18ea32f421b886d2a6d03fe5d9805b31520eec45681151baa23c2051c5c30eee03fc1b7812d024a00146b9851d027a23c409d888d13c632344f381d1175e318c05186fb0bca04e444686fd09a21bec39385530a62125c4ee8dd70ade17ea09ec0050eee14740968d7325960eec02d413b81fe04b409280050eee14746b983fd11e2223442c88f3114e4e94477863b0e4e04ec35885db2c625e9c2ca801304022eac5d4820f01c60d4c02d8587092e35d408a89cd099104ee5da8c6918ee125c52940ff824a1ddc0028d730a3a1b3421f8dd92efe0b542e1979901fe051c1d492cb0276262c6238c6901120ff463b413b828e318c620808902730ff4638412d824a1ddc0028d730a3a2fb45f7812d000a1ddc28e8bed0cbe2f8c5f781250e4e35cc5cd85c317d20ff45f293bd092e0234478412d887e5dfc16a85c301fe0ea42d38be8824b170c00287770a3a049460d8bef191a326c1d793b30afe197c47988ef103604b409c843f167904e624a98d9184610cc2798147253d04b600287770a3a049460d8c9b17de4ecc4788c8d05a21c9c6b98d3d001a2ed2092c0050eee14743d3812500b61aec25797b311e6132c9d294dd2c61049660a83cb17d1044e116974c821f34bc14b40f98ef600143c140ed876a05341c4401b877a006c19b40d58daa035203dc121024601ec014802703f603c2074c3b1080202f478340d58d660b3446740a38d621acc5d74099a49a65b2039c1e30a01005633a94f700290166026836a806b08e416e81ee803f1cf439f867f0d0218340398386802317e43759950801303640434005806a00440028773001251040068c1d17e2016c39586d7176e0bfc3598c79008e31aa004c0350022001402d800917ba2fb45f1801f0a8a2f845f284390d861e3400688e72eda2e6a00fcbe300b6007c0068b9a803f1b5431e8bdd0d5e1c94732976d059a239446e8899003e2f94493814717c25184c6883a92b722faa00fd303092e1b0c30a88a08013016c01a800501320eb41688009003e317c0a68058803f00d402d8005003e026400482d1075a249c0a380588013001401a809900b60eb436b86af0e4a045404280091a8e0354023c2d1075a011a004c035000a004400f809900b60eb408a808505ca002404fc7711889002601a83ad022a021416886af000a1dcc39786470c2e028c3ad80d52f9e249c24d934b028e027c004831328c1028e81e853d0145035604b8c748147313c62b8ba70016589a04cc0991822351c6c4409998323934605800b181e125c255872507ea30542bf85db13ca01ae0068b9e803f00d436b805b0e4a004400287750a3215bc3b087590eba15140358c1918223034607863d0cc20454a048497181600dc0068c1706de2e7c1a782cb013209a400f831d03c603c42d48164803f00345cf8809100a229c5299507003e305204cc2cb069e1b5c35787251cb23744408406b8a8a016c01a8011075a01ac63a80ed012e02161c088051cb101ae16883ad006a1b5c3578725029a0164023c49711c2011a02cc0350d5e00143b98c670c7a028ca3040478d86125cc5c40358eea326c62c80590eea1dcc6508005183600445f78d4718ee016c1688c9b0c7a0eb40a6800d0bc2519c5da401180b6) (q (ReplayFast.packedGroup 6 0x417c8dc915b062a32220a0c15f028105ce00282f700490526012800b000a15f40998005004a002c0a492ef02e606940af826b1ade00346b24149a8725f1c0a44173a8b6577a066c61f0eca48c40af80152745009602d8133000a06b401280cd07860b6ca9284b303c6081c63340d399ee2e3466d82871a1d0336002802500b604cc977822118cd00960f28025000a19c4a93813325de58e4c1783dd01e2089c0158d9703b100960f280050ce2549c5f6813328f64bbc03d805b004a36e406980cd0ada069c0d284ab2d9a10bcbdf40d3908e0dbc10f808102e503360028d6f01a66532012cbed000a51ec338807b305e173407896cd004a5f2c27484ab019a1c8c2b695c101a60d2c6c88c670d122eca0f2c0050ce2549c09992ef14265f2c07896390b5505ce00299150c1e54020a4c699162a1c6443281a502c904ce010800504061d8c2bc81330dda5554010800503ca1b9434e869102e6052409dc36f17da21042df413384060f1409d96910dda1d8c01080050dca05cc0af836f1b26395c09991b72fca3bea09dc24504060f1401080050d3e50e409d4245804206b410186ed2aaa0f143b18021000a079434f824505ef002c2b9424597da045482e85332872028a110cbed16e6324c1438c56826f380c09b420385ee080a103cc9318ae140463a42038406008400286ed25f250bc02d85d9040e15b4aeb420780420014a78420380420014376869f2a76088402d805d826e5554314402180422b3c01081e50dda1bac5f38c7f00ba0f145b6828718a10176375802118fe1bb45f381e50d3e50c41c894d505fe2db2010c0210dda01740f286e504060794376869f040e149ca18824524221d8c8f2839329aa414c0bb818d21f65a4478f42458d3e50c437687590eb647841c994d5209e05dc0c690f72d223c72103c6ed1575080e2668bee80cf056c033405d8042002c3768bec8043079437686e500420174aeb84cb068e5304b6c8afd04061d6c989820700b6045449d9023028e30b42878a1f286a13da103c5270a46146c573420383ca081c02d40c781f2054202ec7590ec61bb437586e50d3a1a7ca18969d07264be4101805d0baa52dc1b74021848a1d643b186ed0d3e0c0caaa812102464be403a80212a76031c09b805a86070c0c12287590ec6079437686eb0dca1a7c02e925d06120aec813811500b50c0e12287590ec61bb4372869f06de5214a188274848b079437686e506061d6c1228305099a06ca122c1e50a4e148c1224305a4220d1c57e82bb236d0c0e37281b303ca133402d81e50dda1b942938115060a555497c94c106050c16827834715fa0aec81143039472422a17fd47525e907960f28c6105fe1a7c18183c5292a2cc2181c6e50dd61bb417f800506061d8c5988b6903462f8c6328c6918ce18f400588b70aee0aa404d4303800a0bfc376869f060608841828b21154e51dc5a44305800a1bb4372948506de0df48cf430395962da41db8be284430884a17839885ff0bdc37686eb0dca2f8c6328c6916d2016c1db87f118cd0bde34f943083cb1a7c0f2943116d107960f286e504ee00220f2c1a30dca31a43758c650dda2f8c36782f716d2079463342f78d3e0f14a4a41e58bae49440f28899143a235c2b08b60801303e400442f58a3e143c325428783ca19a414342f381de577a149c71f03821c62147c08f05264c1a129d2171cee1154129828e8303424482e81811e4d0bae6a1825e85cb2a9412d42df8d6e5a0216ec1b9057909d613a85b0807b063c01e42218482521a0bed3a5114e165442e81bd055205f20f3c22103ce11dc0ff40a9839e02a20e5c2c32c16072cbe142cf8b1614fc06c41798e4a538a007c00f02f10b1e00787028583003ccd542bd801e0c4a058c00f01610aee0078d5e8573003c53842b1801e1a9a153c00f1a090a7e00789948533003cab64297801e20f214ac00f062d0a4600788b8851f003c5a1428d801e271a13cc00f102909d600793f884e3003c9f640f9801e03e2134c00f0ef1099e007877e84cb003c6474263801e2802130c00f167d097e0078c4884bb003c502425b801e2fc2126c00f1801091e0078b76848b003c5794243801e332211cc00f19e508860078d188437003c64b4219801e307210bc00f197108560078b948427003c62d4211801e2c6a102c00f171108060078d0083ff003c67741f9801e2e620fac00f194907ce0078c9c83df003c61a41ed801e34820f5c00f176d07a60078cae83cf003c66241e1801e32d20efc00f17f507760078bc483b7003c68641d7801e33a20e8c52b0a4e31320e3c2dd0585070e46c809105c20782033c06732c612dc1cc844108860b8c016405f8e62128402f41c18e121c54c5d41bf8a8e2b820dbc00f190906d60078c788367003c65041b18eda1dac31598dc835f554c2be41ad800a056c1ad41ab801e39ac65240f3801e03ca0d1c00f18d503f636480fc833f07cc3a4419d82ae50e20a8c2bf02a104ee15f813a80130afc004419b844656b20ccc3d52302155c8c14193829e2fb209fd99318d903fe09f80fe82eb30345b383ab17c105c616f8e3682df304c23f8c0c82db2cd40a9c47f165d03f6920984501f9052e00595d6801f5eac0078ab48293002c25640478e52011a007c00f260104f690b845123f104ee2c5808682730ed402d4125829a) (ReplayFast.packedGroup 6 0xcc191807706520ea4027856d0ae2020c1e081bb30320b0c04382712f8600240a8848104ea028c05588c50bc21b543a884971f7e37fc89582ef288d020e02781a70ae203cc26e804a80ef013c2b881a12f8603ca019c03301de0ad426e804e8067013c01280330ada15c40408077045a087c1b0808701e61cccb2a86270c5a090470a80ab0c5e0a6c5b94081809e137408b804e8083013c1b384e7022d00ce0278143006603bc1148081300100ce04e8277009e00942b685710106447c7d191eb0066044ca5689af014e0acc65e4033810e083c01980e31bde1c3c3838717169626bc8f6904108460104093942c8107013c012939f2a8a020a04ed819009e00942b68571013a021c8f580ab859e120204ed819009e00942b88cbf013a057c49c409d804a1874a70808389be0dba027c04f0262050c9a680b32ec25cfcb6c808306da003404e862f16e50276383963901ba4982041d6d90e1e04c466b8143035201e4bb0973d013a013c0c1934d016602ac9ae83650e0e1c3cc209863064a07dc30f862d11b2385cba4826f010502aeb6c973f19ae03fc0a1934d12da02ac4d78db700b6153c0c8829a8157153c05f409d809e060c0988143269a02cc9a7800b2e7e5b6438398a10ed2126c31588790a1202ac0d2809c81575554a5f8bed0c5e2e5c5c58cc31561013e09880b3009e27e437296d8809f5b64098804f04ee050c9a68087030602cc055954506ca5cf4b9f939f1cbe3c3c00682b723d902ae098804f02864d3405981011b0a5cf405582988203050c9a680b302025cfc14e410182865cea075cc670802315a059c0b301d61c5402740eb81d661d40a495be81d7050cc0581a8816704c40a180b30351030e8ac8f2720ba3efc90d8831240e083409380c2817f1d1462b40b381d603bc059814930161c1c38b80bf020206bc00681f2835f49cc397800d00b614642658bed18320624205826b19160c042bf86b5092a53346334189873e2cea080c2d5142661dc39784a508d621840438e63172502fe077980b01d61b344c183cd07a21ccc509818929f20b54120810102ae5f0c0d782a1017e0f7c7d041af810e24fcaea854d1452094a0a4c3652db102ce09880b330ea03bc043413182920c1a059c2a9130661d407595bf108e1c3c3838323065202cc70d97b91b0a38dc082854b0262020a059c299057a24fcc6483cf0a92506a056c1d300b302cc0568058835b17b407a40a5814a52720d0c3c30049065607c8009099a05420c4c15b29f10276374873109361afc3fe8e1b01e5015e328880317ee508c04e805707de045c01681573055061e328823b05c25a740e68d830516529a060c2d5290a0a3ca534043a616109c02180c082e7648c04d414f888a1cbc36686e51c6605a20a5c0b11755052638a971081d303a48348ec3031243f2074c3e10d95039e5b4953d17c5039601890290ec240c206cc1151b79034e31e87250da6175c32e86b3095e236c51582830c66124c47882090ac2038c1ab82e91b3a07c205dc38111de0e7434393412479022e11d865103aa4aecbe04083858e09d405182bf010e234c06c82df118901a628881b918ed017608a85270329015621c866d1462647a01fc3c5004900de6d3932902b2022a012c005004a27e4101869111aa1cbc355803717da053ca009040806f0014012814b13f1009602e8025006e05245814037804a0174002934f006e05240698cf7171a343c5f68401017a61f401f9553002203a201fc03f10f215f201fcf1b21e622fca178b08806f009402e814919b5009602e802500ba00149a7872f030e00dc5588b1715de2bec562866f0b0210e429781ad080208d455c803f108a22542398083126a06845f695a30dda1ff201fc4390cde1ca451883710c8600fa01bc005269e01740c384ed006e33ac5c38c2b076205340d79085017603948f48511195605cc8f680e7334a2fb4317806900aa17620b9c5cf281e5404673403780ba2dcc002934f00ba061c33780bd035e305c6178173109214442e78c0b006e540464d41af87620534787942f2109061e10881ff040207e40f681ef087216b49ff86c281d3187c6188b03171a336c07483b1017a5b3490f8f091e0a1144659417396c6305c0c38c2b15ee30ba074cc3119ee2c0c5c68cdb01d2343a034c0ef000a1cbc37697210ada54fcae481731c8201a41a041ad873a1adc16682ac82cb0ec460c405580aa0592069c0d3160506960af893e80bb016c005805d000a15f202ec00500ba61f43768149269e00440d381a532aa03940af8345006200541698298834b06940d3800500160174008987d0c5a187c37681af0e5e18a471f967f0d9a009c079803102e609b423e8a0f0c5e26bc57f837b16c505ce36686992b92577c1a4932d068501760088005001606bcaeb8769026e01740d3815f0282005600a893e829300142a281b08283003407940cd819a03e4bdc41199a3606da066d7ed00222f441e184ba80230014bdc80250016016c099800525de00442be80052aaa06940668005001a54044329914819b0afc0048151010e00341b788c5160a04541a79026802300940058133000a4bbc0d6823b17ee048c0a480310afa069caa98173019a1da40a081d904d6599c04396390022654408c93fb180a2b7c79441d9843a5e4c16283a3044608ac139865114fe)))) (q (q (ReplayFast.packedGroup 6 0x302402d8c6718ae3544649401998ea358c35f8c750032017400c8c7502b6228a02ec6e50385006602d808100c20c3c00c8277079231d40c986e518ce088462b811509361afc338807b01ae02f474d935d00f2032a00ccc1918ce016c04086e518ea01bc0f9801903122dcc7128ab48033018404086e518ea236400c82d705b2126c21d830f00de064c02e81f32e82051c0ac94c508964d14c978d1680bb018408a8c7509360204372843b05ce1b8c398830f0d7e1fb416881930de65d040a394c50642207441093750f960c6c02e820b06be252a00ccbb300b607cc35b80810dca31d435f8061061e017c06286e30e621fb40378193022a32045b985270cea315c041880510ae4bc40f180f1081e324c20084c7209240dc26484cb0ec20062041c2d103e6206c95e94db0a262cec7158c44810331d40838c6700c20c3c1e680810ea631d437981150106070404992f931a640f42b7856b0d3640e47ef855301c24e042dc409380c20c3c1e680810ea61bccc698093207640f42b7856b1fbe00ec204957f24861154714409380c20c3c52794c11241020e08a830f01b24104704813681030184187875318ea0f341338107010233f408a904125f2228a040c26718ce01de293854f23d5018663a8c6717da01840838c9f18ae06e403b407f8082322a03bc53f1832548c335849b0e6207cc05d874f17662cec2c489f3192635642e7840b14fd018624d81f30dda28440378c81026a2ecc03b80f91c6e0b2416d8c19018a2aa40f986b7265201040a38c8b0f62190c59d838b00c101de24d8a1117661bb40378c8103e6235462b8b7308ee31140208c8b0c860334c498c1880df00142a28d552ca101960f986430e0a010468b40619c4a2dca025c3b501750126640801118310106233940f2482089c1fa804109561f0403080b508c10106020897507ea2a6407e4041a482073c144849f00ca4b5a017d53d0d4609d200bc5ed25d65fe457596cd2d42005a015cff904fa3a6a00ec01d189a0074633801d004a11fc630401d809600bc23f8041003a0124360802f0056084c5d3894500b500ae00e97b918190076024801d0dca27e40158040805f012437289f9005e0104015801c805f0124017804b00821b943b489f9004a00ac037807f00ee03ac900407f8a1e079cc18827480df1b944fc8769008200ac017804b0cb601bc03b80eb23be315c46082810ea901de01780eb0dca27e4020802b00921b048ef804b00920104372876913f24d3c0158077010e0bcc2b390f280ef1b9413d8081229e03cc05192c511b100ae9a796db081e1034015807f2b9207f4317406f8092483a027d8bd297e01ba024c04f00b60104017800b269e21e40b280eb23bd00be9a7802f0016324a017c04b0dca27e40178093010d00be041801d0d821b9435f9913009601044fc8769269e1cbc4bf807704f609fc04d802f097a3a94aa98048805f187c78f91532d4e11f40178d6d224e094459c409b8dca27e43b4934f01020334079401d8dca644c35f804b008227e49a7872f14ae2d2c03b8093010e09ec00e409385e62132041c0410dca27e49a796db081e1034aed802b0e4246a4ae4862e809700949a7804b18fd020630f827b04fe453c78d96a7005d012e372934f0096576c041404b804a1b940258d673141012e02580410dca1da431594ef0a3227e49a780250996002c67184010986477c90484970e16060c2188d0727d6026cbb7914f012662f2025c0410dca1da49a780250b9e012c200808323be0204037800b0e5e1b942e780830c3e1c3c0a293d30136453c3ab847d1c2e16bc892859123e1026e13d8281010e1a5478d40818b9e1b940404083a7a61032025c5cf19c6002c2e880f519c10106020800b0dca009402589f90ed2187c3158215269e2e445c0808324722254445847916fa026c96b8b8e81371ad4bfe96248107173c2e880f5171d020635f87188097012c23f804080971b944fc804f16c6010400587690cb64d3c3978b8500962d7436686c1055e1c740ba8b4b00ef50ac8ef404b8016012c36f8581040a18f4372872f2eda2be447288990b6a1afc45984b4809f1b9401280673141012e2e785d101ea2e0a020c6e513f22dca01cc1b50426086433e82468067013c0d3803309ba0ad2019c039009e15c40188077008200cc2b6814301021244041804b09ce54e2041c29f057a0b041ec91eb135e14e40da8e691861020601c804f034e01dc02080330ada15c40a1808107b247ac041811714d208b4be489af058632f2041d1eb00fe10c40e589af197902060278033028600e426e804b834e045c53480db199900e603b804100660f3c11b8039010258d4ae0804a810300cc027807700820f3c01c9551079a15c4018856d05d60b0415e829f06460cb47028e011c2e04f2025c033009e01dc02083cf0ae209dc1e6832b0652069c2b6814306c2012c0e5842d1ae217040a181a71a6615b42b88587018500e6027807700820f3c13b83cd06560ca40d380330ada15c401c82b53392139c21684292a7235c406197c90586161a03bc033009e15b404d80ef056a139ccdc8d852b91010602780250e5e00cc2b68571010208a4112978528361d9c348869f0d3a5f0c7104033806608940404033808201dc1b7804f0ae200cc2b68103079a49cc34f97c280ef137c02740418082) (q (ReplayFast.packedGroup 6 0x7600c80210056016c1e180090ec20aac00282772fae007459a8c6118a22f9c11d8115017a14f41cb92f91d410076015827700425f5c00c805b00121d7c1e18761055604cc0e8803b165e2c9c59880bd003a045403d8ea08077016c002808f31220a5421394c10abd00ae01580cd29a900a61558009000a09dc014402b80b60064010800904ee018407c802b2d3a00ec57194550cee107c4c3817702f6072201dc277043e03340fd402b80c2008403380610076056c010802b007a011400480050a91019e036817702f609ec749406184ee006401082ab00120014ce992310053054c4694021819a00a4aaa80190012016c0278061005209dc002876102e6000403387610752001480480210ca6063c0c280751dba510c838406783320462014c00900c21d84027805b000a09dc00c802902125a9c0648bc108260462014c0cd04ee00a4b53898f02c500a6066800900c21d8400c8001000a0484091807d0052101c1d3810f18a101860048005026600640338001261a0e4431685490edd013e0068018804345ac8048bc1031e36aa004c0110011007659c8287164d0026004801d07860084a3d805b009e314463f8be7050e3182027c27702660024010947b003a0f0c027805b003211fc6268be111863152010c02100de09dc15f8019010e11fc4bd40218042002400e87650a3209dc00c807911a6018471187f880c300741e18be72f8e2eb41658acf18de50e417082e308f6018461f407984ee16c4037c009003a1d9400c808f0ff101860db801d0752002c6308b1527c20d34403886e804304cc0108b291425008613b80190042021c155806102da0062010c065057d002601080090022019600c8061887a1fe2010c009002200640058277018e008404382ab11a62314bdc819506de46b45934009802209dc0998a1300c200640638009004209d4043863d0d5e234c4bd8a330936028a030c2d5002209dcc2997c725f2016cc2b85492fae05cc1274037829a00da02fc0c10879015629a82a480a7521406f4049800a02e201ac6510069010615e814a807b064401e4037a4ae0e143069258805b14cc2d9402180420a5a00cc0531832017c3668049008207cc16a8afd104a5f0c0188055336206f407c8bed0de61c0406887132cde024424e81050252055c948802d0152006401b84ab1a3e23941f193a50b3100661d480490062016c00c80110ec20184290853319f901860728f972396475c08a81110219017e0f98bb30d6e014c60c8041193e004402f88dd260601240188041193e07cc00c80111902143c02d80cd17da62a48e8876123760edc5b98395028e65ac62b405f809200640f9873d0e76143c032405380a601240208c9f000a00c2029c05f00a62eca02fc04900b600640f982cd00be183430580650a1e03ea02fc1f30032016c024961d11ba4c0c927845f1901014e029804900a901762a4982080ab00c4a1380f880a7006402d8379009207cc5f6819305a2530c640404980b600640f9804906f205341ce8053031202c4c5483f70d9a322ca578c450cae02dc2e4816b032e0154640850f00ba22142b484cb318a145a02ac0b702d2195c2e486cd07ee1cbc00c84ed3062053c71986eb025501260208c9f003207cc02a850f00910156c548053183204cc00880cd19020154633805d112a215c402805b17da2dcc1db8019092e1b8c08a8abd143e132464d84cb07f21afc02f8c9303164f44c35831e80bf2fb40f9867125d6173451a8c8b2c7227ecbe182cb1765017600c81f30f1665cca44805c80ab07cc0088c81003261dc1e283951766051c35b83a1167610f46229411255613e2029cc9f0083016c00c853903e60104a918053259a1d44342806e80a7016c020801900a64acc60c405380b60104a91805f003214e427681f31832311405d8189029602dc02986cd05a64a1c0b5849f006612b2020c05f061e016c00c853903e6018447792cd0f1631140208c8b0afe63d46408d090aba2cec02a8c5680c3017c02d80190a72544499c806080df1444a95878d272901865b98d951925017e00c874b09da07cc030826700be06fa030c05b17da006429c81f300c2319c6229535324101865f6806100b6006460c830b18cd01862ae804100b62fb436e80190a7207cc45688ef0f1601840378497176601de3c5872514a6047a037c1f317a648fc5aa406180b6006429c8bed115a23bc3c588f1111a23cc9d286dd07761d2c0f982d529f22bf40a397c3069a4bec0de80610e6e322c2cc83e30956132c26f86fd193501860f993cb191500de00c81f3279635e401b405f8a1e320202ec07f188900de66380411a3d006602f8c6700ba0204030830f18ea01e4994805b25f20064aec849b0e62045407c8193027641043668763006d01760408061061e016c00c805d04d201bc3a983cd00ed020603c961b18e901e6554805f9902017663a81b900be0064030830f00ba634c421801900c20c3c58e806f022a1d4c3988c9b06a222b447893751cb22e8c36686ab079a410202fc05f00320184187805d163a01bc08a98d30ea6326c2b5807906a222b447893751cb2589c5d1407980c201bc08a81f30032326c61b80852c4e2f6a02fc01900c20c3c02e98d30ea6017a037c0191936018461783511a05017e07c8e6080bb0184187800500de1514c4386eb0d4a) (ReplayFast.packedGroup 6 0xa8c0ea85f5022e15d2034cc3b04be019cc9288ef0f164b7c006829512c2226c5df4053801200c401340498092014c28c802300b6019e29c8c3c80a7302c12f805b0096027a024cc0b0272013c12f8c0b009202ec5d240498a5230fa019c255001100c65d282a304bd00be00c800b1ace03e455a949f00a60062014cc13128a2db2013c0290e75008e00e8049005e0b0c011973900b6009c07c803102b659fc57a8180806300bc02480f90586008cbe780670066123c0184067809203e42b94031857a00c2024c0490032001417b4049805e0b0c0138049294a071c71b4049858606e40178049057a008cbe78067091d01260dc802f0586008cb9c805b00920f341e786e9033e0704018402f8af200bc2ba4067838200cc2b940658d6e51a2031c533029a125c36a82d1008e04541d69517100a215c2624061836601846418c770a1e016c0088063029a015c02240638022306a030c011183600140d980110062015e006804080a700440a0402d8a2265fc605802d174901061ce8040806b1bac0784021842611e412f400988d200640088009004200d4c4840218022002463d843d004200a4008800900a6051c02d8c4b0a2237d462e405380220024a1c803585b61472004c021005218f421e865f0012014c01a83a9299e48c402d814707762fe45ff85390a2221aa01ac03500a7004416d8d850d46311c034989100b6051c3188c76806b311c03498bf17dd002602b80210052014c6c28061268612bc477878b089206e401a851129960022030c05300b636141d494cf327648c40a394cf00b6197c010863d0a7221ac27a803480a70084029806107525edca67805b1bee0ee2030c0530da2015c01080290c124d0c25788ef0f165044a6581b901f231bc4eb89d318e2034c02a8c730b9e17c42f78117155900260048c6f18e218cc2e7805480a70084014843d00a612bc477878b089206e401a405387525edc5574021887a097c11d80532caa0ea403180610372004401081470366015c3598553036a0224032863309260d5c1aa848904c609740f8406580c2018c02986770c7e08ecb2a83a903661b44b11828308f2173c02a81d680a7014c21e824308f208e2029c0630372015c359800900ca014c02d406580b60024031806100ae01942ed85cf037201540ed40658bc6176c2e786d10d66154c1258539316a23c43ff9375111a1bf403282cb077654a418c8dc71cb2135408888672dc21f740e282fa80cb01545f4405380a618cc1dd824c80c700440fa4061887a09e202bc1eb176a004421e81b900b6015c01a8bc719a22ef202bc01100b6015c1d497b717720eec5cd40578052004402b8479179d015e25788ef0f1650445d540558d9257ec02b40518cbe194411d85390776495447792df09fa051cb0480570b9e0a0c154826d015a599a01ac43d006a1abc35981dc806b014421e805505b6016c61e8539174a00d412f4055801210f461e805100a6176c2e7843d18822fdc36480552c5657ec0ce856480ab014421e82db05c201540f081dd03be0d3c02985cf00ae085c15381e880ab014421e8ba505b610f4689843d187a0b84368843d05ea014c2e78057187d014e32f8cb10a190146008843d189500d6008843d189652541d4819d005210f49a18035002210f414a8c410012061cab485cf00ad00d63049343138226f462080d30d92310c01a86ef009a386a01fc81904c9000600084df04cd000e05b95d50cae00fc24d92472bb21554001403f812e10f45cf8051002a2ee421e80410259005635f8467016e1b940058015007e09ac03882250e3d0056029800b0dca1cbc21e86bf016e195c077801502d262ec71940538016213c372872f087a1afc23380b70cae059c0b080cf047a09ccaba819b004623640ae4051887a03e4020803080931e4c0289031031a3bfa022c52101ee2d1a021c27511aa07d432f804301e654f40a38d9502b6016c10d81b50db214e43a688ef25be068cb4684390425010e02182752a8a0502021c2750782050201fc657016e361c9dd402f89be03e2010c0f9005d002601e803f001230b400ec04900160062004c03d007e008400e8d6b06fa00941d482bb0052364c0048c07050a0ecc00c403f9a4e1e7423f8018807b00fc01e8018807f364c28e85410f3900f628e82bb005200f416e8021185900f66ab8502805713b428798f280531abc486402185760df40108029176a1abc0158d6b00120aec1be80291736364c08a853300422ed435786d5092e13b4392851d115a0eec478879d0aa201540a3949100770b24ab38d68805700ac15d402980420aec35b8029087a35ac015d3091b2500a615d83a1167a0d3c1724021857602c41ce8d14803b0df415d8d930bc24c22008c00900222ad2004c009007e4c2c0528548801300240088d7f0031002600e82770012001415f8021290a0192010c277003a0afc01080090ec20014c91953f019a2fdc08e815b0ebe023c02d82950085008600e82772a7e033415f8bf7023a002400299232b9203e400c94392462223c3b0810b151e0004c30401d803a0024002827700425d840b9876100c6014a010c0190052008200ec019004200ac004875f0ec20aac13b801d05c20e34171803b02a6601417182e100b60014064847b2d4e0a54074403b80320084004875f0556001459a847b0ff1))) (q (ReplayFast.packedGroup 6 0x1e2c00f8ba70006016c21c92450aa2006c3be8b5b028e0904a9e8b9b022a13242008bb10ce6008412c8027002e37ea010c7250e6e00ec1cb401f801e004434693bd11de1e2c47984970db6002421e8725247e2cbc21c877d028e58243278077166e2c9cc4a82db2a3d0056004843d001e004427685870d1a31345988ba908721adc91f83a10042239428181470d061b7425f80e68027003c35b806a800f001c01c800e800f11fc6068001803e003c009800d0002003c31e800718a22e9c01286b700b60ea40a69468800f003400f8001001e18f43308439002a001cc6c88e52c3a2eb4012805b0752207a00ac05b001a000c00084ed001e18f433e802b16da00541d6805d17cd00ae006802b000700240018b228057000401283a9002b0534007863d00c9004e009805a800300540004021804219fc33d92db09f9008630385030142237200fc00f06f2015a000c3790002003416040018012003c62e80010c7a007c65186af07a623942338c910c0a05f200fc009001e00ac6438c5d000218f4006800308ce1afc26f86b70fd6324458788e50afe05f451085cf0ba22de464c86e7179a571c38f99b7080d0006004800f002a31741bc8b41089e32440a083f501f20004255401586f2003c02b812c8027148400f400980120044006800f0042010422c80150026016c288814d006214dc01b8b11075200945d64031974e09245884021802600240088e4c802b0054660400980b6003c0108009002a004c6fb8097166600be91f88dd2452644462f402199e2004a004c0090042005463d8013001e14440068c1f00822ee435b863d0e8223749818c1f00b60534cb58c5c8043002400a800f0c7a00340108bab182200b6b0e88dd24520bf2010c00f0062004a004c00d002a004c00780211bf6002463d805b261231b2004c02100b6003c0048015002618f43928df7175631c435f86b7005a38646c284951cba317c70299110db653cc28188f311e24e9469e82ed08a21662016c00f0d6e1afc00a80131bee31c43928be532760b2c36e8dc3086a55e447988f1052a4e949ba8d3d09be125462f84a92a520f8c17885988043002400a8013001e1af40ea8021005e061c2fa805b1bee2eac5f28435052a137c0164031996213d2017c00905b636140ce808b039a141a010c0090d7a004c01082db1c3236140ce808b039a0132016c059022e145c0ab81668043061c00485f503aa008402c811702d500862438c86802b1fe4009800d05ba007401185191ac6003c31e802711ba48a423c8c5d31ee3132007c0450042003c0da800d05ba07ac02d8213002a07d40d1961b04320ac416697d50705003e006805b0346125c00a81f500a61b6c32f872703d603b410c800f0aba004c21b802d05b6096c92a88f1007e157400984370c7e0142016d439292a051c1d480992d19003e00a81f50346014c0f58261002a07d402d81a301da086424b86db0cbe1c9c01682130036091c017825b0572003c165925511e24dd442c803f266613240f18e3b052100be02d81a30dd254f46ca82db078212cc039821a802b0044016800d0e9600c400a8011043200340f582cd005e06d413082990c8208cc00382130cc210e409295f4805f046c016c03d0e96004401880f9036600340a081eb08ce1acc132828d0bb600b412d97a711ae05f4109402d836600f43a58011006203e40a08467051a00340f5821911aa091c0d1805b005a035401781b4807b06cc00681eb0d6607d4368865f0e4e03e40d1804f036e0124478888d008e1bec01e8043001208641668d9d0436014c02a81b505ba084c3508479048e63b4009405581da016a029c5190a62008c0da4047834607d4109853b008d013e0d181b3001a07ac35981f50a4a63ec478888d008e4d1a024d2d3042501160228212808f173c006804703ea00440058031281e09942ed85d10366086c35f86e5109e5efcc17871f080e5b3418699b7012a12a4b838461015e0132023c5cf008e06cc2ed804e808f011c35f85cf00920a4c373821b0ba2013e132940f0041012636d8727042619842e7800d03d606d424b84390042503c13286b90e9a1df449988f111de051c117837f1a7a08641648396808f084c26f804588fe06da015c55309da099c296802a8073016c29085530022099c015401f829a143c07b801e806307d40098031090e06da018c025002618fc016825b1c9a016c1d4801d000a068c00781b50dc6018c2998437008e06cc72586c2805b016c012801d078e00e2009c25f00b6004c62580311816013c0208ba5059a012461e8045004a30ec1d48533005a2a2a022c0311816012461e814d009e010400c8c3f052a0112024c013189600740174031802600446254013803201240dc805b0026097c024874b188230f435a853900ce2f7c02a8b651caa54442fb88ef001a4b7c3c5803100a61a8c35f8e19028e1254cbf84fc80cf004c6208c3d00b61c9c36e8dc311e200345d28819092e30ea02acd850091004e024801300b60eec72a8d8517bd004e02d804903721d2c033854d04be019c28c992511de1e2c47988a7001a18f4024805300d2194402a81d50b9e004c15497c12cce073402c406984be01a435b8ba480d3097c01885f680a7097c31e80530091019e006825f0c7a0124033992511de1e2c0348053001a097c26f8ba50fd6) (q (ReplayFast.packedGroup 4 0x239400489d7189e19840038b3305f205fc638843325ad001e0078001012e1adc004863d08ce31c40be85cf322e540423f8c6e800b0014007800900b6000c006946b26520b746fd81470c0e237492795771b024ca40ac81552bb200340058e250cea050407c87590ec2213c46c8171047d0016007800900b6007400189df001a51ac16e8bad1bf631f4303802905f2389459a400382de00240008c112bb2146400682dd0026003c31e801d181e307c346995880030024007863d0e4a13b400080070006004c6098015183e00146068661087200340058b9f181e125c00b806102821b5405b8467182a15fc04685db11761e6c33c822f055236fa00bc05b181e125c01283a9181a0014a808d6f109e173c1a6857310921d9460b8035035a078c1948c1517ba15fc371812e802b00040018c0f002a003c32f80090002000c009863d0db65a0c0068299016e303421c858d0ef900560009939000700440038009001e1c94346800318ba321c21c855d168200345dc86b7074200545bc998f04621fa46488257248100560088003001e13b42c38c5d0012001c643855d168200345dc8c6d092e10e4392923f11c6237498184fd028e54f45f9851d02f2308464c8c910ce6005a001c00d001e004427685870d1a18f400a86db277a125c47888ef10b2) (ReplayFast.packedGroup 3 0x64002800300220004007805b001a001c63d8b33005e2eaa003c0032c360022002c0030022002402f80330879000e002800302810016003949f0011000e003800500060024007826701f20704011868d00b615aca4f800b035631745a0801311ca23743f98899249e53645bc801529b62fca00acc6d002a491c9aa9621027e32645968d4e802b1cc40a384ff293627cc5dc4013800a002c001800f0c7a587419a400b8012001c00282670046527c28c805b0d1a000c007872d009600345914007800a000c0008c7b0002003c31e802d012d0016007863d0006001400080972c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36038 : (runProg 6 (evenMask 217) (s36038,get4 s36038 0) p36038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h64 h74 h78 h79 h94 h96 h103 h106 h107 h110 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36038 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3568,Z7224,(R u1 Z8 1)⟩,⟨Z968,(R (R Z4461 u32 32) u96 96),(R Z7826 u64 64),Z968⟩,⟨Z1782,Z5486,Z1782,Z1782⟩,⟨(R Z2717 u120 120),(R Z6708 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z174 68),Z3754,Z7365,(R u68 Z174 68)⟩,⟨Z1146,(R Z4679 u120 120),Z1146,Z1146⟩,⟨(R u40 Z2039 40),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u57 Z2918 57),(R Z6890 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3970,(R (R Z7485 u64 64) u110 110),(R u65 Z431 65)⟩,⟨Z1329,(R Z5029 u79 79),Z1329,Z1329⟩,⟨Z2336,(R (R Z5812 u107 107) u120 120),Z2336,Z2336⟩,⟨Z3085,(R Z6999 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z716,(R Z4300 u120 120),(R Z7678 u110 110),Z716⟩,⟨Z1469,(R Z5261 u103 103),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6294,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7116 u74 74),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7244 u110 110),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4506,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5521 u103 103),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2738 117),(R Z6746 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z3795,Z7409,Z228⟩,⟨Z1178,Z4732,Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R (R Z5650 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z6914,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4114 u79 79),(R Z7542 u110 110),(R (R Z544 u79 79) u107 107)⟩,⟨Z1367,(R Z5064 u107 107),Z1367,Z1367⟩,⟨Z2405,(R Z5864 u120 120),Z2405,Z2405⟩,⟨Z3103,(R Z7031 u110 110),Z3103,Z3103⟩⟩,⟨⟨(R Z783 u32 32),(R Z4354 u120 120),Z7710,(R Z783 u32 32)⟩,⟨Z1518,(R Z5329 u103 103),Z1518,Z1518⟩,⟨Z2601,Z6358,Z2601,Z2601⟩,⟨Z3373,(R Z7143 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R Z7264 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4548 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R (R Z5592 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),Z6813,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z303,Z3833,(R Z7433 u64 64),Z303⟩,⟨(R Z1231 u120 120),(R (R Z4968 u79 79) u103 103),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2207,Z5699,Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z6939,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4175 u120 120),(R (R Z7596 u64 64) u94 94),(R u68 Z589 68)⟩,⟨Z1388,(R (R Z5126 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2421,(R Z6110 u74 74),Z2421,Z2421⟩,⟨Z3183,(R Z7053 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z882,(R (R Z4423 u32 32) u96 96),(R (R Z7747 u64 64) u94 94),Z882⟩,⟨Z1590,Z5358,Z1590,Z1590⟩,⟨Z2658,Z6481,Z2658,Z2658⟩,⟨Z3424,(R (R Z7172 u64 64) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,Z7296,(R u4 Z157 4)⟩,⟨Z1108,(R Z4620 u107 107),Z1108,Z1108⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z5618 u32 32) u96 96) u107 107),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u53 Z2809 53),Z6860,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z3875,(R Z7457 u110 110),(R u40 (R u4 Z352 4) 40)⟩,⟨(R u121 Z1279 121),(R Z4995 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2281 106),(R Z5732 u103 103),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3014 57),Z6974,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4258,(R Z7639 u110 110),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z1422,Z5210,Z1422,Z1422⟩,⟨(R u40 Z2465 40),(R Z6193 u94 94),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3247,(R (R Z7091 u74 74) u110 110),Z3247,Z3247⟩⟩,⟨⟨Z916,(R (R Z4444 u32 32) u96 96),Z7788,Z916⟩,⟨Z1706,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1706,Z1706⟩,⟨Z2681,(R Z6542 u94 94),Z2681,Z2681⟩,⟨Z3500,Z7194,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R Z7228 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z4465 u32 32) u96 96),(R Z7832 u64 64),(R u4 Z976 4)⟩,⟨(R Z1814 u103 103),(R Z5505 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2723 53),Z6719,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3775,(R Z7382 u64 64),(R u1 Z181 1)⟩,⟨Z1157,Z4690,Z1157,Z1157⟩,⟨(R u40 Z2046 40),(R (R Z5638 u32 32) u96 96),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z2926 57),(R Z6898 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4070 u32 32) u79 79) u96 96),Z7501,(R Z464 u42 42)⟩,⟨(R Z1338 u74 74),(R Z5036 u79 79),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2346 u110 110),Z5821,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3091,(R Z7005 u110 110),Z3091,Z3091⟩⟩,⟨⟨Z720,Z4308,(R Z7682 u110 110),Z720⟩,⟨Z1473,(R Z5266 u103 103),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6305,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,(R Z7120 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R Z7248 u94 94),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4522 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z5536 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z6755,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3801,Z7415,(R Z254 u14 14)⟩,⟨Z1182,(R Z4914 u79 79),Z1182,Z1182⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5657 u103 103),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2944 121),Z6921,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4126,(R (R Z7563 u64 64) u110 110),(R u4 Z551 4)⟩,⟨Z1372,Z5090,Z1372,Z1372⟩,⟨Z2409,Z5970,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4370 u32 32) u96 96),Z7724,(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,(R (R (R Z5343 u32 32) u96 96) u107 107),Z1553,Z1553⟩,⟨Z2608,(R Z6386 u110 110),Z2608,Z2608⟩,⟨Z3380,(R (R Z7151 u64 64) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,Z7275,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,(R Z4594 u107 107),Z1070,Z1070⟩,⟨(R u40 Z1928 40),(R (R Z5596 u32 32) u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u53 Z2762 53),Z6824,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3840,Z7437,(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),Z1235,Z1235⟩,⟨Z2215,Z5705,Z2215,Z2215⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6945 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z612,(R (R Z4201 u32 32) u96 96),(R Z7604 u64 64),Z612⟩,⟨Z1392,(R (R Z5139 u103 103) u107 107),Z1392,Z1392⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z6126 u74 74),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7069 u74 74),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z890,(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R Z7759 u94 94) u110 110),Z890⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5364 u103 103) u107 107),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2662,(R Z6491 u64 64),Z2662,Z2662⟩,⟨Z3441,Z7181,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R Z7303 u110 110),(R u68 Z162 68)⟩,⟨Z1121,Z4628,Z1121,Z1121⟩,⟨(R u40 Z1981 40),(R (R (R Z5622 u32 32) u96 96) u107 107),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u53 Z2819 53),(R Z6868 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,Z7461,(R u68 Z366 68)⟩,⟨Z1289,(R (R Z5005 u79 79) u103 103),Z1289,Z1289⟩,⟨Z2287,(R Z5741 u103 103),Z2287,Z2287⟩,⟨(R u121 Z3029 121),Z6979,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),Z4266,(R Z7643 u94 94),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨Z1435,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1435,Z1435⟩,⟨(R Z2477 u64 64),Z6221,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3259,(R Z7098 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z940,(R (R Z4448 u32 32) u96 96),(R (R Z7793 u64 64) u110 110),Z940⟩,⟨(R Z1738 u42 42),(R (R Z5437 u32 32) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2690,(R Z6561 u94 94),Z2690,Z2690⟩,⟨Z3527,Z7199,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,(R Z7234 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4472 u103 103),(R Z7847 u64 64),(R u4 Z984 4)⟩,⟨Z1818,(R (R Z5513 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z6730 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3783,(R Z7396 u64 64),(R u65 Z206 65)⟩,⟨Z1163,(R Z4696 u120 120),Z1163,Z1163⟩,⟨(R u40 Z2053 40),(R (R Z5642 u32 32) u96 96),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2930 121),Z6902,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z505,(R (R Z4088 u79 79) u107 107),(R Z7511 u64 64),Z505⟩,⟨Z1346,(R Z5042 u79 79),Z1346,Z1346⟩,⟨Z2356,(R Z5834 u120 120),Z2356,Z2356⟩,⟨Z3095,(R Z7015 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z724,(R Z4326 u103 103),(R Z7687 u64 64),Z724⟩,⟨(R Z1495 u94 94),Z5293,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2576,Z6314,Z2576,Z2576⟩,⟨Z3341,(R (R Z7128 u74 74) u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z7254 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4530 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z5562 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R Z6763 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z264,Z3808,Z7423,Z264⟩,⟨Z1195,(R (R Z4933 u79 79) u120 120),Z1195,Z1195⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z5678 u107 107),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z2948 57),Z6929,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4140 u32 32) u96 96),Z7573,(R u4 Z560 4)⟩,⟨Z1376,(R (R (R Z5118 u32 32) u96 96) u107 107),Z1376,Z1376⟩,⟨Z2413,Z6041,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7042 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4378 u103 103),(R Z7728 u110 110),(R u65 Z843 65)⟩,⟨Z1567,(R (R Z5347 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2613,(R Z6409 u94 94),Z2613,Z2613⟩,⟨Z3386,(R (R Z7157 u64 64) u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3692,Z7285,(R u4 Z146 4)⟩,⟨Z1088,(R Z4604 u107 107),Z1088,Z1088⟩,⟨(R u40 Z1935 40),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u117 Z2786 117),Z6830,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3859,Z7442,(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R (R (R Z5721 u103 103) u107 107) u120 120),Z2252,Z2252⟩,⟨(R u57 Z3000 57),Z6962,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4212 u103 103),Z7625,(R Z624 u14 14)⟩,⟨Z1403,(R Z5143 u103 103),Z1403,Z1403⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R Z6154 u74 74) u110 110),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨(R Z3234 u64 64),(R Z7074 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z901,(R (R (R Z4436 u32 32) u96 96) u107 107),(R (R Z7763 u94 94) u110 110),Z901⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5383 u107 107),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2667,Z6497,Z2667,Z2667⟩,⟨Z3471,Z7186,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R Z7333 u94 94),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),Z4642,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1995,(R (R Z5626 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u117 Z2843 117),(R Z6879 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,Z3883,Z7472,Z387⟩,⟨Z1299,(R (R Z5009 u79 79) u103 103),Z1299,Z1299⟩,⟨Z2308,(R (R Z5749 u103 103) u120 120),Z2308,Z2308⟩,⟨(R Z3050 u107 107),Z6983,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨Z708,Z4282,Z7657,Z708⟩,⟨(R Z1443 u96 96),(R (R Z5242 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2499,Z6234,Z2499,Z2499⟩,⟨Z3291,(R Z7107 u74 74),Z3291,Z3291⟩⟩,⟨⟨Z952,(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7802 u64 64),Z952⟩,⟨(R u106 Z1749 106),(R (R Z5441 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2696,Z6634,Z2696,Z2696⟩,⟨Z3536,Z7204,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7239,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4490,(R (R Z7851 u64 64) u110 110),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2734 53),(R Z6736 u74 74),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3789,Z7400,(R u65 Z213 65)⟩,⟨Z1172,(R Z4719 u120 120),Z1172,Z1172⟩,⟨(R u57 Z2097 57),(R (R Z5646 u32 32) u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),(R Z6907 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z515,(R Z4104 u79 79),(R Z7529 u94 94),Z515⟩,⟨Z1363,(R Z5048 u79 79),Z1363,Z1363⟩,⟨Z2401,(R Z5848 u120 120),Z2401,Z2401⟩,⟨Z3099,Z7020,Z3099,Z3099⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4338,Z7700,(R (R Z779 u14 14) u32 32)⟩,⟨Z1499,(R Z5308 u120 120),Z1499,Z1499⟩,⟨Z2585,Z6338,Z2585,Z2585⟩,⟨Z3355,(R (R Z7135 u74 74) u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,Z7260,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4538 u103 103) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,Z6798,Z2753,Z2753⟩⟩,⟨⟨Z277,Z3827,Z7429,Z277⟩,⟨(R Z1207 u32 32),(R (R Z4948 u79 79) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,Z5691,Z2194,Z2194⟩,⟨(R u57 Z2955 57),Z6934,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4154 u107 107),Z7579,(R u4 Z566 4)⟩,⟨Z1381,(R (R Z5122 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2417,(R Z6098 u64 64),Z2417,Z2417⟩,⟨(R Z3179 u64 64),(R (R Z7049 u74 74) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4408 u120 120),(R Z7732 u64 64),(R u65 Z854 65)⟩,⟨Z1571,(R (R Z5351 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2639,Z6450,Z2639,Z2639⟩,⟨Z3417,(R (R Z7168 u74 74) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,(R (R Z7289 u64 64) u110 110),(R u4 Z153 4)⟩,⟨Z1099,(R Z4612 u107 107),Z1099,Z1099⟩,⟨Z1949,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1949,Z1949⟩,⟨(R Z2805 u120 120),(R Z6846 u94 94),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,(R Z7450 u94 94),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u42 42),(R Z5726 u103 103),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3010 57),(R Z6970 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4232,(R Z7631 u64 64),(R u78 Z634 78)⟩,⟨(R Z1415 u32 32),(R Z5183 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2458,(R (R Z6166 u64 64) u74 74),Z2458,Z2458⟩,⟨Z3243,(R (R Z7081 u64 64) u74 74),Z3243,Z3243⟩⟩,⟨⟨Z911,(R (R Z4440 u32 32) u96 96),(R (R Z7767 u64 64) u94 94),Z911⟩,⟨(R u65 Z1692 65),Z5401,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,Z6526,Z2673,Z2673⟩,⟨Z3489,Z7190,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3743,(R Z7349 u110 110),(R u68 Z170 68)⟩,⟨Z1131,(R Z4658 u120 120),Z1131,Z1131⟩,⟨(R u40 Z2033 40),(R (R Z5630 u32 32) u96 96),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2881 u64 64),(R Z6883 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z3910,Z7481,(R u65 Z424 65)⟩,⟨Z1310,(R (R Z5022 u79 79) u107 107),Z1310,Z1310⟩,⟨Z2319,(R Z5794 u107 107),Z2319,Z2319⟩,⟨(R Z3073 u64 64),Z6990,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z712,Z4288,(R Z7666 u64 64),Z712⟩,⟨Z1447,(R (R Z5246 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6254 u94 94),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R Z3311 u120 120),(R Z7111 u74 74),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z961,(R (R Z4457 u32 32) u96 96),(R Z7816 u64 64),Z961⟩,⟨Z1765,Z5451,Z1765,Z1765⟩,⟨(R Z2713 u120 120),Z6677,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3547,Z7218,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7225,(R u1 Z9 1)⟩,⟨Z969,(R (R Z4462 u32 32) u96 96),(R Z7827 u110 110),Z969⟩,⟨Z1787,Z5488,Z1787,Z1787⟩,⟨(R Z2718 u120 120),(R Z6710 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z175,Z3756,Z7367,Z175⟩,⟨Z1151,(R Z4680 u120 120),Z1151,Z1151⟩,⟨(R u40 Z2040 40),(R (R Z5635 u32 32) u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u57 Z2920 57),(R (R Z6891 u74 74) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4056 u79 79),Z7486,(R Z436 u74 74)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z5032 u79 79) u120 120),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R Z2342 u110 110),(R (R Z5813 u107 107) u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3086,(R (R Z7000 u64 64) u94 94),Z3086,Z3086⟩⟩,⟨⟨Z717,Z4302,Z7679,Z717⟩,⟨Z1470,(R Z5262 u103 103),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6298,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7117 u64 64) u74 74),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7245,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4512,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5525,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2739 117),(R (R Z6747 u64 64) u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3797,(R Z7410 u64 64),(R Z249 u14 14)⟩,⟨Z1179,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2128 121),(R (R Z5651 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),Z6915,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z4116 u79 79),(R Z7545 u64 64),(R (R Z545 u79 79) u107 107)⟩,⟨Z1368,(R (R Z5075 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2406,(R Z5914 u94 94),Z2406,Z2406⟩,⟨Z3104,(R (R Z7033 u64 64) u110 110),Z3104,Z3104⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4362,Z7713,(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5336 u120 120),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2602,(R Z6361 u94 94),Z2602,Z2602⟩,⟨Z3375,(R (R Z7144 u64 64) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z7269,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4550 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),(R (R Z5593 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),Z6816,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,Z3835,(R Z7434 u94 94),Z304⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4972 u79 79),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2210,Z5700,Z2210,Z2210⟩,⟨(R u121 Z2977 121),(R Z6942 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4176 u120 120),Z7598,(R u68 Z590 68)⟩,⟨Z1389,Z5130,Z1389,Z1389⟩,⟨Z2425,(R Z6114 u74 74),Z2425,Z2425⟩,⟨(R Z3205 u110 110),(R Z7066 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z885,(R (R Z4424 u32 32) u96 96),(R Z7749 u94 94),Z885⟩,⟨Z1592,Z5360,Z1592,Z1592⟩,⟨Z2659,Z6486,Z2659,Z2659⟩,⟨Z3425,Z7173,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z7298,(R u4 Z158 4)⟩,⟨Z1114,Z4622,Z1114,Z1114⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z5619 u32 32) u96 96) u107 107),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u53 Z2810 53),(R Z6862 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z3876,Z7458,(R u40 (R u4 Z353 4) 40)⟩,⟨(R u121 Z1280 121),(R Z5000 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),(R (R Z5734 u103 103) u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3015 57),Z6975,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z4261 u32 32) u96 96),Z7640,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1423,(R (R Z5222 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2467,(R Z6194 u94 94),Z2467,Z2467⟩,⟨Z3256,(R Z7093 u74 74),Z3256,Z3256⟩⟩,⟨⟨Z917,(R (R Z4445 u32 32) u96 96),Z7789,Z917⟩,⟨Z1712,(R (R (R Z5434 u32 32) u96 96) u107 107),Z1712,Z1712⟩,⟨Z2683,(R Z6549 u94 94),Z2683,Z2683⟩,⟨Z3501,Z7195,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7229,(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R Z4466 u32 32) u96 96),(R Z7843 u110 110),(R u4 Z978 4)⟩,⟨(R Z1815 u107 107),(R (R Z5509 u32 32) u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2724 53),Z6720,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3776,Z7389,(R u1 Z182 1)⟩,⟨Z1160,Z4692,Z1160,Z1160⟩,⟨(R u40 Z2047 40),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2927 57),(R Z6899 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z7502 u94 94),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5037 u79 79),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2347,Z5822,Z2347,Z2347⟩,⟨Z3092,Z7006,Z3092,Z3092⟩⟩,⟨⟨Z721,(R (R Z4318 u32 32) u96 96),(R Z7683 u110 110),Z721⟩,⟨Z1484,(R (R Z5281 u107 107) u120 120),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R (R Z7124 u74 74) u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7249 u94 94),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4524 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R (R Z5538 u103 103) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6759,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3803,Z7416,(R u78 Z256 78)⟩,⟨Z1186,(R (R Z4917 u79 79) u120 120),Z1186,Z1186⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R Z5659 u103 103) u120 120),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u121 Z2945 121),Z6923,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4137 u32 32) u96 96),(R Z7565 u64 64),(R u4 Z554 4)⟩,⟨Z1373,(R (R Z5102 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2410,(R Z5989 u94 94),Z2410,Z2410⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7038 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z811,(R (R Z4371 u32 32) u96 96),Z7725,Z811⟩,⟨Z1564,(R (R Z5344 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2609,Z6394,Z2609,Z2609⟩,⟨Z3382,(R (R Z7154 u74 74) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,Z7276,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R Z4596 u107 107),Z1076,Z1076⟩,⟨Z1929,(R (R Z5597 u32 32) u96 96),Z1929,Z1929⟩,⟨(R u53 Z2763 53),(R Z6825 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3841,Z7439,(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z5717 u103 103) u107 107),Z2242,Z2242⟩,⟨(R u121 Z2981 121),Z6947,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z614,(R (R Z4202 u32 32) u96 96),Z7615,Z614⟩,⟨Z1393,(R Z5140 u103 103),Z1393,Z1393⟩,⟨(R (R Z2450 u79 79) u107 107),(R (R Z6129 u74 74) u94 94),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3211,(R Z7070 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z895,(R (R (R Z4433 u32 32) u96 96) u107 107),(R Z7760 u94 94),Z895⟩,⟨(R Z1601 u96 96),(R Z5365 u103 103),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2663,(R Z6492 u64 64),Z2663,Z2663⟩,⟨Z3465,Z7183,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,Z7304,(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),(R Z4634 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u40 Z1982 40),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u53 Z2820 53),Z6876,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,Z7466,(R u68 Z371 68)⟩,⟨Z1290,(R (R Z5006 u79 79) u103 103),Z1290,Z1290⟩,⟨(R Z2293 u107 107),(R (R Z5743 u103 103) u120 120),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R u121 Z3036 121),Z6980,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),Z4268,(R Z7649 u94 94),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨Z1436,(R (R Z5239 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2486,Z6222,Z2486,Z2486⟩,⟨Z3260,(R Z7099 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z941,(R (R Z4449 u32 32) u96 96),(R Z7795 u64 64),Z941⟩,⟨(R u106 Z1743 106),(R (R Z5438 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2691,(R (R Z6565 u64 64) u94 94),Z2691,Z2691⟩,⟨Z3530,Z7200,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7235,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z4478 u107 107),(R Z7848 u64 64),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),(R (R Z5514 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6731 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3784,(R Z7397 u64 64),(R u65 Z207 65)⟩,⟨Z1164,Z4704,Z1164,Z1164⟩,⟨(R u40 Z2056 40),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z2931 121),Z6904,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z506,(R Z4092 u79 79),(R Z7512 u94 94),Z506⟩,⟨Z1347,(R (R Z5043 u79 79) u120 120),Z1347,Z1347⟩,⟨Z2362,Z5837,Z2362,Z2362⟩,⟨Z3096,Z7017,Z3096,Z3096⟩⟩,⟨⟨Z725,(R Z4328 u103 103),(R Z7695 u94 94),Z725⟩,⟨(R Z1496 u94 94),(R Z5294 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2581,Z6322,Z2581,Z2581⟩,⟨Z3351,(R (R Z7129 u74 74) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R Z7255 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4532 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5573 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z6781,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3809,(R Z7424 u94 94),(R u78 Z268 78)⟩,⟨Z1198,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1198,Z1198⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z5683 u120 120),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 Z2950 57),(R Z6931 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4142,Z7575,(R u4 Z561 4)⟩,⟨Z1377,(R (R Z5119 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2414,Z6042,Z2414,Z2414⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7043 u74 74) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4380 u103 103),(R (R Z7729 u64 64) u110 110),(R u65 Z845 65)⟩,⟨Z1568,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1568,Z1568⟩,⟨Z2623,(R Z6434 u110 110),Z2623,Z2623⟩,⟨Z3412,(R (R Z7163 u74 74) u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3694,(R Z7286 u64 64),(R u4 Z147 4)⟩,⟨Z1090,(R (R Z4606 u107 107) u120 120),Z1090,Z1090⟩,⟨(R u40 Z1937 40),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u117 Z2787 117),Z6836,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3860,(R Z7443 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2263 u42 42),(R (R Z5723 u103 103) u107 107),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3001 57),Z6964,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4220 u107 107),(R Z7626 u64 64),(R u78 Z631 78)⟩,⟨Z1404,(R Z5146 u103 103),Z1404,Z1404⟩,⟨Z2454,(R Z6157 u74 74),Z2454,Z2454⟩,⟨(R Z3235 u64 64),(R Z7075 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z903,(R (R Z4437 u32 32) u96 96),(R (R Z7764 u94 94) u110 110),Z903⟩,⟨Z1659,(R (R Z5386 u107 107) u120 120),Z1659,Z1659⟩,⟨Z2668,Z6506,Z2668,Z2668⟩,⟨Z3472,(R Z7187 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R Z7339 u110 110),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z4644,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2003,(R (R Z5627 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u117 Z2845 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R Z7473 u64 64),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z5010 u79 79) u103 103),Z1300,Z1300⟩,⟨Z2313,(R Z5750 u103 103),Z2313,Z2313⟩,⟨Z3052,Z6985,Z3052,Z3052⟩⟩,⟨⟨Z709,Z4284,(R Z7659 u64 64),Z709⟩,⟨Z1444,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1444,Z1444⟩,⟨(R (R Z2501 u104 104) u110 110),Z6238,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3293,(R (R Z7108 u74 74) u94 94),Z3293,Z3293⟩⟩,⟨⟨Z954,(R (R (R Z4454 u32 32) u96 96) u120 120),Z7810,Z954⟩,⟨(R u106 Z1752 106),(R (R Z5442 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2701,(R Z6638 u110 110),Z2701,Z2701⟩,⟨Z3540,(R Z7205 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7240,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4498 u120 120),(R Z7852 u64 64),(R u68 Z999 68)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R (R Z5518 u32 32) u96 96),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u53 Z2735 53),(R Z6741 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3791,(R Z7401 u94 94),(R u65 Z214 65)⟩,⟨Z1174,(R Z4720 u120 120),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2936 121),Z6908,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R (R Z4107 u79 79) u120 120),(R (R Z7530 u64 64) u94 94),Z517⟩,⟨Z1364,(R (R Z5052 u79 79) u120 120),Z1364,Z1364⟩,⟨Z2402,(R Z5853 u120 120),Z2402,Z2402⟩,⟨Z3100,(R Z7021 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z780 u14 14),Z4342,(R Z7701 u110 110),(R Z780 u14 14)⟩,⟨Z1505,(R (R Z5314 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2598,Z6342,Z2598,Z2598⟩,⟨Z3357,(R (R (R Z7136 u64 64) u74 74) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R Z7261 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4540 u103 103) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),(R Z6802 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,Z3828,(R Z7430 u110 110),Z281⟩,⟨Z1209,(R (R (R Z4953 u32 32) u79 79) u96 96),Z1209,Z1209⟩,⟨Z2196,Z5693,Z2196,Z2196⟩,⟨(R u121 Z2973 121),Z6935,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4158,Z7586,(R u68 Z577 68)⟩,⟨Z1384,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1384,Z1384⟩,⟨Z2418,(R Z6100 u64 64),Z2418,Z2418⟩,⟨(R Z3180 u64 64),(R Z7050 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z859,Z4416,(R (R Z7737 u94 94) u110 110),Z859⟩,⟨Z1572,(R Z5352 u103 103),Z1572,Z1572⟩,⟨Z2646,(R Z6453 u94 94),Z2646,Z2646⟩,⟨Z3418,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,Z7290,(R u4 Z154 4)⟩,⟨Z1101,(R Z4614 u107 107),Z1101,Z1101⟩,⟨Z1957,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1957,Z1957⟩,⟨Z2806,(R (R Z6847 u64 64) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R Z7451 u94 94),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2268 u42 42),(R (R Z5728 u103 103) u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3011 57),Z6971,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4236,(R Z7632 u64 64),(R u78 Z635 78)⟩,⟨Z1418,(R (R Z5195 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u40 Z2459 40),Z6174,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3244,(R Z7083 u74 74),Z3244,Z3244⟩⟩,⟨⟨Z913,(R (R Z4441 u32 32) u96 96),(R (R Z7768 u64 64) u94 94),Z913⟩,⟨(R u65 Z1694 65),(R Z5414 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,(R Z6533 u94 94),Z2677,Z2677⟩,⟨Z3493,Z7191,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3745,Z7350,(R u68 Z171 68)⟩,⟨Z1134,Z4668,Z1134,Z1134⟩,⟨(R u40 Z2034 40),(R (R Z5631 u32 32) u96 96),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u57 Z2914 57),(R Z6884 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3914,(R Z7482 u64 64),(R u65 Z427 65)⟩,⟨Z1312,(R (R (R Z5025 u79 79) u107 107) u120 120),Z1312,Z1312⟩,⟨Z2320,(R Z5795 u107 107),Z2320,Z2320⟩,⟨(R Z3074 u64 64),(R Z6991 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z713,Z4290,(R Z7669 u110 110),Z713⟩,⟨Z1450,(R Z5247 u103 103),Z1450,Z1450⟩,⟨(R Z2505 u104 104),Z6266,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7113 u74 74),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z964,(R (R Z4458 u32 32) u96 96),(R Z7817 u64 64),Z964⟩,⟨Z1770,Z5452,Z1770,Z1770⟩,⟨(R Z2714 u120 120),(R Z6694 u110 110),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3548,Z7220,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R Z7226 u64 64),(R u1 Z11 1)⟩,⟨Z970,(R (R Z4463 u32 32) u96 96),Z7830,Z970⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u53 Z2721 53),(R Z6713 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3759,(R Z7369 u64 64),(R u1 Z176 1)⟩,⟨Z1153,Z4683,Z1153,Z1153⟩,⟨(R u40 Z2042 40),(R (R Z5636 u32 32) u96 96),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2921 57),(R Z6892 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4064 u79 79),(R Z7487 u64 64),(R Z461 u14 14)⟩,⟨(R Z1336 u94 94),(R Z5034 u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2344 u110 110),(R Z5816 u107 107),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3087,Z7001,Z3087,Z3087⟩⟩,⟨⟨Z718,Z4303,Z7680,Z718⟩,⟨Z1471,(R Z5263 u103 103),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6301,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3317,(R (R Z7118 u74 74) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3599,Z7246,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z4518 u103 103) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z5534 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6752,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3799,Z7411,(R Z250 u14 14)⟩,⟨Z1180,(R (R Z4910 u79 79) u103 103),Z1180,Z1180⟩,⟨(R u106 Z2164 106),(R (R Z5652 u32 32) u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2942 121),(R Z6916 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,(R Z4118 u79 79),(R Z7551 u64 64),Z546⟩,⟨Z1369,(R Z5077 u103 103),Z1369,Z1369⟩,⟨Z2407,Z5962,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7034,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4364,Z7715,(R u78 Z797 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5340 u32 32) u96 96),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2605,(R Z6362 u94 94),Z2605,Z2605⟩,⟨Z3376,(R (R Z7148 u74 74) u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3682,(R Z7271 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4552 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u103 103),(R (R (R Z5594 u32 32) u96 96) u120 120),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2760 53),Z6818,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z306,Z3837,Z7435,Z306⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4975 u79 79) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2212,(R Z5703 u120 120),Z2212,Z2212⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6943,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4178,Z7602,(R u68 Z592 68)⟩,⟨Z1390,Z5131,Z1390,Z1390⟩,⟨Z2430,(R Z6118 u74 74),Z2430,Z2430⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R Z7067 u64 64) u74 74),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z887,(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z7751 u94 94),Z887⟩,⟨Z1594,Z5361,Z1594,Z1594⟩,⟨Z2660,(R Z6489 u64 64),Z2660,Z2660⟩,⟨Z3427,Z7177,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7300,(R u68 Z160 68)⟩,⟨Z1115,Z4624,Z1115,Z1115⟩,⟨(R Z1975 u110 110),(R (R (R Z5620 u32 32) u96 96) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),Z6864,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,Z7459,(R u68 Z361 68)⟩,⟨Z1282,(R (R (R Z5003 u79 79) u103 103) u107 107),Z1282,Z1282⟩,⟨(R u106 Z2284 106),(R Z5737 u103 103),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3026 121),Z6977,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R Z4262 u32 32) u96 96),Z7641,(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨Z1424,(R (R Z5235 u32 32) u96 96),Z1424,Z1424⟩,⟨(R u40 Z2469 40),Z6206,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3257,(R Z7095 u74 74),Z3257,Z3257⟩⟩,⟨⟨Z935,(R (R Z4446 u32 32) u96 96),(R Z7790 u64 64),Z935⟩,⟨(R Z1734 u42 42),(R (R Z5435 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2684,(R (R Z6553 u94 94) u110 110),Z2684,Z2684⟩,⟨Z3505,Z7197,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,Z7230,(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z4468 u32 32) u96 96),(R Z7844 u110 110),(R u4 Z980 4)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R (R Z5510 u32 32) u96 96) u103 103),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u53 Z2725 53),Z6724,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R Z7392 u110 110),(R u1 Z186 1)⟩,⟨Z1161,(R Z4694 u120 120),Z1161,Z1161⟩,⟨(R u40 Z2050 40),(R (R Z5640 u32 32) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u57 Z2928 57),(R (R Z6900 u64 64) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4076 u79 79),Z7503,(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5040 u79 79),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2350,Z5826,Z2350,Z2350⟩,⟨Z3093,Z7007,Z3093,Z3093⟩⟩,⟨⟨Z722,(R (R Z4320 u32 32) u96 96),(R (R Z7684 u64 64) u110 110),Z722⟩,⟨Z1485,(R Z5288 u120 120),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6309 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R Z7126 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7250 u94 94),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z4526 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z5540 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z6761,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3805,Z7421,(R u78 Z262 78)⟩,⟨Z1189,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1189,Z1189⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R Z5660 u103 103),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z2946,Z6925,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4138 u32 32) u96 96),(R Z7566 u64 64),(R u4 Z555 4)⟩,⟨Z1374,(R (R Z5115 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2411,(R Z6030 u74 74),Z2411,Z2411⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7039 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4372 u32 32) u96 96),(R Z7726 u64 64),(R u1 Z814 1)⟩,⟨Z1565,(R (R Z5345 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2610,(R Z6400 u64 64),Z2610,Z2610⟩,⟨Z3384,(R Z7155 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R Z7277 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,(R Z4598 u107 107),Z1077,Z1077⟩,⟨Z1931,(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),Z1931,Z1931⟩,⟨(R u117 Z2784 117),Z6827,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3854,(R Z7440 u110 110),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R (R Z5718 u103 103) u107 107),Z2248,Z2248⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6957,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z615,(R (R Z4203 u32 32) u96 96),Z7616,Z615⟩,⟨Z1394,(R Z5141 u103 103),Z1394,Z1394⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6130 u74 74) u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3232 u64 64),(R Z7071 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z897,(R (R (R Z4434 u32 32) u96 96) u107 107),(R Z7761 u94 94),Z897⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5371 u103 103),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2665,(R Z6493 u94 94),Z2665,Z2665⟩,⟨Z3469,(R Z7184 u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R Z7306 u64 64),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),(R Z4636 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u40 Z1984 40),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u53 Z2821 53),(R Z6877 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,Z7469,(R u68 Z372 68)⟩,⟨Z1293,(R (R Z5007 u79 79) u103 103),Z1293,Z1293⟩,⟨Z2295,(R Z5745 u103 103),Z2295,Z2295⟩,⟨(R u121 Z3038 121),(R Z6981 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z706,(R Z4272 u103 103),(R Z7650 u94 94),Z706⟩,⟨(R Z1441 u96 96),(R (R Z5240 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2487,Z6224,Z2487,Z2487⟩,⟨Z3261,(R Z7105 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z942,(R (R Z4450 u32 32) u96 96),(R Z7796 u64 64),Z942⟩,⟨Z1744,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1744,Z1744⟩,⟨Z2694,(R (R Z6568 u64 64) u94 94),Z2694,Z2694⟩,⟨Z3531,(R Z7201 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R Z7237 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4482,(R Z7849 u110 110),(R u4 Z987 4)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R (R Z5515 u32 32) u96 96),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2731 53),(R Z6733 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3786,Z7398,(R u65 Z208 65)⟩,⟨Z1166,(R Z4714 u120 120),Z1166,Z1166⟩,⟨Z2083,(R (R Z5644 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6905,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,(R Z4096 u79 79),Z7513,Z512⟩,⟨Z1349,(R Z5044 u79 79),Z1349,Z1349⟩,⟨(R (R Z2370 u14 14) u42 42),Z5838,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3097,(R Z7018 u110 110),Z3097,Z3097⟩⟩,⟨⟨Z728,(R Z4334 u107 107),(R (R Z7696 u64 64) u94 94),Z728⟩,⟨(R Z1497 u94 94),Z5296,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2582,Z6330,Z2582,Z2582⟩,⟨Z3352,(R (R (R Z7133 u74 74) u94 94) u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R (R Z7256 u64 64) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4534 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z5582 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6782,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3823,Z7426,(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),(R (R Z4941 u79 79) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,Z5685,Z2191,Z2191⟩,⟨(R u57 Z2951 57),Z6932,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4143,Z7576,(R u4 Z563 4)⟩,⟨Z1378,(R (R Z5120 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2415,(R Z6061 u94 94),Z2415,Z2415⟩,⟨Z3158,(R Z7044 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z849 65),(R Z4386 u107 107),Z7730,(R u65 Z849 65)⟩,⟨Z1569,(R (R Z5349 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2634,Z6442,Z2634,Z2634⟩,⟨Z3413,(R Z7164 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3696,(R Z7287 u110 110),(R u4 Z149 4)⟩,⟨Z1093,(R (R Z4608 u107 107) u120 120),Z1093,Z1093⟩,⟨(R u40 Z1939 40),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u117 Z2788 117),Z6837,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R Z7446 u94 94),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u42 42),(R (R Z5724 u103 103) u107 107),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3002 57),Z6968,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4224,(R Z7628 u110 110),(R u78 Z632 78)⟩,⟨Z1409,(R (R Z5161 u107 107) u120 120),Z1409,Z1409⟩,⟨Z2455,(R Z6162 u74 74),Z2455,Z2455⟩,⟨Z3237,(R Z7079 u74 74),Z3237,Z3237⟩⟩,⟨⟨Z905,(R (R Z4438 u32 32) u96 96),(R (R (R Z7765 u64 64) u94 94) u110 110),Z905⟩,⟨(R u1 Z1663 1),Z5390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z6518 u110 110),Z2670,Z2670⟩,⟨Z3475,Z7188,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,(R Z7342 u64 64),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z4650,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u40 Z2031 40),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u117 Z2847 117),Z6881,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R Z7479 u110 110),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z5011 u79 79) u103 103),Z1302,Z1302⟩,⟨Z2316,(R Z5789 u107 107),Z2316,Z2316⟩,⟨Z3068,(R Z6988 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z710,Z4286,(R Z7663 u110 110),Z710⟩,⟨(R Z1445 u96 96),(R (R Z5244 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6246,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3296,(R Z7109 u74 74),Z3296,Z3296⟩⟩,⟨⟨Z956,(R (R (R Z4455 u32 32) u96 96) u120 120),(R Z7812 u110 110),Z956⟩,⟨(R u106 Z1755 106),(R Z5443 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2706,Z6642,Z2706,Z2706⟩,⟨Z3543,Z7212,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,Z7241,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z4499 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R (R Z5519 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z6743 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3792,Z7403,(R u65 Z218 65)⟩,⟨Z1176,Z4724,Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),Z6910,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4108 u79 79) u120 120),Z7537,(R Z540 u79 79)⟩,⟨Z1365,(R (R Z5053 u79 79) u120 120),Z1365,Z1365⟩,⟨Z2403,Z5854,Z2403,Z2403⟩,⟨Z3101,Z7028,Z3101,Z3101⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4344,Z7703,(R (R Z781 u14 14) u32 32)⟩,⟨Z1507,Z5322,Z1507,Z1507⟩,⟨Z2599,(R Z6346 u64 64),Z2599,Z2599⟩,⟨Z3359,(R Z7138 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7262,Z88⟩,⟨(R u117 Z1059 117),(R Z4542 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R (R Z5590 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2755 53),(R Z6805 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z301,Z3829,Z7431,Z301⟩,⟨(R Z1229 u96 96),(R Z4954 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2198,Z5695,Z2198,Z2198⟩,⟨(R u121 Z2974 121),(R Z6936 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4166,(R Z7587 u64 64),(R u68 Z580 68)⟩,⟨Z1386,(R (R Z5124 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2419,(R Z6102 u74 74),Z2419,Z2419⟩,⟨(R Z3181 u64 64),(R Z7051 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4421 u32 32) u96 96),(R Z7738 u94 94),Z864⟩,⟨Z1573,Z5355,Z1573,Z1573⟩,⟨Z2648,Z6466,Z2648,Z2648⟩,⟨Z3420,(R Z7170 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3722,(R Z7291 u64 64),(R u4 Z155 4)⟩,⟨Z1103,(R Z4616 u107 107),Z1103,Z1103⟩,⟨Z1969,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1969,Z1969⟩,⟨(R u53 Z2807 53),Z6851,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z3873,(R (R Z7452 u64 64) u94 94),(R u40 (R u4 Z347 4) 40)⟩,⟨(R u121 Z1276 121),(R (R Z4991 u79 79) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2279 106),(R Z5730 u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3012 57),(R Z6972 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4240 u120 120),(R Z7633 u94 94),(R Z651 u79 79)⟩,⟨(R Z1419 u32 32),(R Z5197 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2461,Z6178,Z2461,Z2461⟩,⟨Z3245,(R Z7084 u74 74),Z3245,Z3245⟩⟩,⟨⟨Z914,(R (R Z4442 u32 32) u96 96),Z7779,Z914⟩,⟨(R u65 Z1698 65),(R (R Z5418 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,(R Z6537 u94 94),Z2678,Z2678⟩,⟨Z3495,(R Z7192 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3746,Z7351,(R u68 Z172 68)⟩,⟨Z1135,Z4672,Z1135,Z1135⟩,⟨(R u40 Z2036 40),(R (R Z5632 u32 32) u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z2916 57),(R Z6886 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3922 u32 32) u96 96),(R Z7483 u110 110),(R u65 Z428 65)⟩,⟨Z1313,(R (R Z5027 u79 79) u107 107),Z1313,Z1313⟩,⟨Z2321,(R (R Z5798 u107 107) u120 120),Z2321,Z2321⟩,⟨(R Z3075 u64 64),(R Z6992 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z714,Z4291,Z7670,Z714⟩,⟨Z1452,Z5251,Z1452,Z1452⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6278 u110 110),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨(R Z3313 u96 96),(R (R Z7114 u74 74) u110 110),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z966,(R (R Z4459 u32 32) u96 96),Z7824,Z966⟩,⟨Z1771,(R (R Z5455 u103 103) u107 107),Z1771,Z1771⟩,⟨(R Z2715 u120 120),(R (R Z6698 u64 64) u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3550,Z7222,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7227,(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z4464 u32 32) u96 96),(R Z7831 u64 64),(R u4 Z973 4)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5502,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2722 53),Z6714,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3763,Z7380,(R u1 Z180 1)⟩,⟨Z1155,Z4686,Z1155,Z1155⟩,⟨(R u40 Z2044 40),(R (R Z5637 u32 32) u96 96),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2922 57),(R Z6896 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z7488 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5035 u79 79),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2345 u110 110),(R Z5819 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3088,Z7002,Z3088,Z3088⟩⟩,⟨⟨Z719,Z4306,(R Z7681 u64 64),Z719⟩,⟨Z1472,(R (R Z5264 u103 103) u120 120),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6302,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3319,(R Z7119 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R Z7247 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z4520 u103 103) u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z5535 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6753,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3800,Z7412,(R Z253 u14 14)⟩,⟨Z1181,(R (R Z4912 u79 79) u107 107),Z1181,Z1181⟩,⟨(R u106 Z2176 106),(R Z5655 u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2943 121),Z6917,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4120 u79 79),(R Z7560 u64 64),(R u4 Z548 4)⟩,⟨Z1370,(R (R Z5089 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2408,Z5966,Z2408,Z2408⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4369 u32 32) u96 96),Z7716,(R u78 Z799 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5341 u32 32) u96 96) u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2607,Z6374,Z2607,Z2607⟩,⟨Z3378,(R Z7150 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,Z7273,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4590 u107 107),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R (R Z5595 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z6821,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3839,Z7436,(R Z328 u79 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4979 u32 32) u79 79) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2214,(R Z5704 u120 120),Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z6944,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,Z4182,Z7603,Z599⟩,⟨Z1391,Z5136,Z1391,Z1391⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z6122 u74 74),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7068 u74 74),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z888,(R (R (R Z4426 u32 32) u96 96) u103 103),(R (R Z7753 u64 64) u94 94),Z888⟩,⟨Z1597,Z5362,Z1597,Z1597⟩,⟨Z2661,(R Z6490 u64 64),Z2661,Z2661⟩,⟨Z3428,Z7179,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,Z7302,(R u68 Z161 68)⟩,⟨Z1118,Z4626,Z1118,Z1118⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R (R Z5621 u32 32) u96 96) u107 107) u120 120),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2818 53),Z6866,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,(R Z7460 u64 64),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z5004 u79 79) u103 103),Z1288,Z1288⟩,⟨Z2285,(R (R Z5739 u103 103) u120 120),Z2285,Z2285⟩,⟨(R u121 Z3027 121),(R Z6978 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z4264 u32 32) u96 96),(R Z7642 u64 64),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1429,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1429,Z1429⟩,⟨(R u40 Z2472 40),(R Z6218 u110 110),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3258,(R (R Z7097 u74 74) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z938,(R (R Z4447 u32 32) u96 96),(R Z7791 u110 110),Z938⟩,⟨(R Z1736 u42 42),(R (R Z5436 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2689,(R (R Z6554 u94 94) u110 110),Z2689,Z2689⟩,⟨Z3506,(R Z7198 u110 110),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,Z7233,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4470 u103 103),(R (R Z7845 u64 64) u110 110),(R u4 Z982 4)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5512 u32 32) u96 96) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u53 Z2726 53),Z6726,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3780,(R (R Z7394 u64 64) u110 110),(R u65 Z202 65)⟩,⟨Z1162,(R Z4695 u120 120),Z1162,Z1162⟩,⟨(R u40 Z2052 40),(R (R Z5641 u32 32) u96 96),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2929 57),Z6901,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,(R (R Z4080 u79 79) u103 103),Z7510,Z493⟩,⟨Z1341,(R Z5041 u79 79),Z1341,Z1341⟩,⟨Z2351,(R Z5828 u120 120),Z2351,Z2351⟩,⟨Z3094,(R Z7008 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z723,Z4322,(R Z7686 u64 64),Z723⟩,⟨Z1487,Z5292,Z1487,Z1487⟩,⟨Z2560,(R Z6310 u94 94),Z2560,Z2560⟩,⟨Z3339,(R (R Z7127 u64 64) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z7252 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4528 u103 103),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R (R Z5555 u107 107) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z6762,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3806,(R Z7422 u64 64),(R u78 Z263 78)⟩,⟨Z1192,(R Z4925 u79 79),Z1192,Z1192⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5661 u103 103),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2947 57),(R Z6928 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4139 u32 32) u96 96),Z7567,(R u4 Z557 4)⟩,⟨Z1375,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1375,Z1375⟩,⟨Z2412,Z6034,Z2412,Z2412⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7041 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4374,(R Z7727 u110 110),(R u65 Z840 65)⟩,⟨Z1566,(R (R Z5346 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2611,Z6402,Z2611,Z2611⟩,⟨Z3385,(R Z7156 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3691,Z7284,(R u4 Z145 4)⟩,⟨Z1087,(R Z4602 u107 107),Z1087,Z1087⟩,⟨Z1933,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1933,Z1933⟩,⟨(R u117 Z2785 117),(R Z6828 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z334,Z3858,Z7441,Z334⟩,⟨(R u57 Z1244 57),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,(R (R Z5720 u103 103) u107 107),Z2250,Z2250⟩,⟨Z2999,(R Z6958 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4204 u32 32) u96 96),(R Z7617 u64 64),(R Z621 u14 14)⟩,⟨Z1398,(R Z5142 u103 103),Z1398,Z1398⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z6142 u74 74),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨(R Z3233 u64 64),(R (R Z7072 u74 74) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z899,(R (R (R Z4435 u32 32) u96 96) u107 107),(R (R Z7762 u64 64) u94 94),Z899⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5372 u103 103),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2666,(R Z6494 u94 94),Z2666,Z2666⟩,⟨Z3470,Z7185,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,Z7332,(R u68 Z165 68)⟩,⟨Z1125,Z4638,Z1125,Z1125⟩,⟨(R u40 Z1986 40),(R (R Z5625 u32 32) u96 96),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u53 Z2822 53),(R Z6878 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,Z7471,(R u68 Z377 68)⟩,⟨Z1296,(R (R (R Z5008 u79 79) u103 103) u120 120),Z1296,Z1296⟩,⟨Z2299,(R (R Z5748 u103 103) u120 120),Z2299,Z2299⟩,⟨(R u121 Z3040 121),(R Z6982 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z707,(R Z4278 u107 107),(R (R Z7651 u64 64) u94 94),Z707⟩,⟨(R Z1442 u96 96),(R (R Z5241 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2490,Z6226,Z2490,Z2490⟩,⟨Z3263,(R (R Z7106 u64 64) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z945,(R (R Z4452 u32 32) u96 96),Z7801,Z945⟩,⟨(R u106 Z1746 106),(R (R Z5440 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2695,(R Z6600 u64 64),Z2695,Z2695⟩,⟨Z3534,Z7203,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,(R Z7238 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z4486,(R (R Z7850 u64 64) u110 110),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R (R Z5516 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6735 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3787,Z7399,(R u65 Z212 65)⟩,⟨Z1167,(R Z4716 u120 120),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R (R Z5645 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6906,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z514,(R Z4100 u79 79),Z7520,Z514⟩,⟨Z1358,(R (R Z5047 u79 79) u120 120),Z1358,Z1358⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z5839 u120 120),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3098,Z7019,Z3098,Z3098⟩⟩,⟨⟨Z758,(R Z4336 u107 107),Z7698,Z758⟩,⟨(R Z1498 u94 94),(R Z5303 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2583,(R Z6334 u110 110),Z2583,Z2583⟩,⟨Z3353,(R (R Z7134 u74 74) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,Z7258,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4536 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R Z5583 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z6794,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3826,Z7427,(R u78 Z274 78)⟩,⟨Z1205,(R Z4945 u79 79),Z1205,Z1205⟩,⟨Z2193,(R Z5689 u120 120),Z2193,Z2193⟩,⟨(R u57 Z2953 57),Z6933,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4148 u103 103),(R Z7577 u64 64),(R u4 Z564 4)⟩,⟨Z1379,(R (R Z5121 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2416,(R Z6086 u110 110),Z2416,Z2416⟩,⟨Z3177,(R Z7045 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z851 65),Z4394,(R Z7731 u64 64),(R u65 Z851 65)⟩,⟨Z1570,(R (R Z5350 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2635,(R Z6448 u64 64),Z2635,Z2635⟩,⟨Z3415,(R Z7165 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3718,(R Z7288 u110 110),(R u4 Z152 4)⟩,⟨Z1098,(R Z4610 u107 107),Z1098,Z1098⟩,⟨Z1942,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1942,Z1942⟩,⟨(R u117 Z2789 117),(R Z6838 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z3862,(R (R Z7449 u94 94) u110 110),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u121 Z1270 121),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2265 u42 42),(R Z5725 u103 103),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3003 57),Z6969,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4228,(R (R Z7629 u64 64) u110 110),(R u78 Z633 78)⟩,⟨Z1410,(R Z5179 u120 120),Z1410,Z1410⟩,⟨(R u40 Z2456 40),(R Z6164 u74 74),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3242,(R Z7080 u74 74),Z3242,Z3242⟩⟩,⟨⟨Z908,(R (R Z4439 u32 32) u96 96),(R Z7766 u94 94),Z908⟩,⟨(R u65 Z1689 65),Z5398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z6521,Z2671,Z2671⟩,⟨Z3488,Z7189,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3742,Z7344,(R u68 Z169 68)⟩,⟨Z1129,Z4656,Z1129,Z1129⟩,⟨(R u40 Z2032 40),(R (R Z5629 u32 32) u96 96),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2878 40),(R Z6882 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,Z7480,(R u1 Z398 1)⟩,⟨Z1305,(R (R Z5021 u79 79) u107 107),Z1305,Z1305⟩,⟨Z2318,(R (R Z5792 u107 107) u120 120),Z2318,Z2318⟩,⟨Z3072,Z6989,Z3072,Z3072⟩⟩,⟨⟨Z711,Z4287,Z7665,Z711⟩,⟨(R Z1446 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2503 u110 110),(R Z6253 u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3302,(R Z7110 u74 74),Z3302,Z3302⟩⟩,⟨⟨Z958,(R (R (R Z4456 u32 32) u96 96) u120 120),(R (R Z7814 u64 64) u110 110),Z958⟩,⟨Z1761,Z5447,Z1761,Z1761⟩,⟨Z2707,Z6646,Z2707,Z2707⟩,⟨Z3546,Z7213,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,Z7243,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4502,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R (R Z5520 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z6745 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3794,Z7404,(R u65 Z219 65)⟩,⟨Z1177,Z4728,Z1177,Z1177⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2938 121),(R Z6913 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4112 u79 79),(R Z7538 u64 64),(R (R Z541 u79 79) u107 107)⟩,⟨Z1366,(R (R Z5060 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2404,(R Z5859 u120 120),Z2404,Z2404⟩,⟨Z3102,(R Z7030 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4346,(R Z7704 u64 64),(R (R Z782 u14 14) u32 32)⟩,⟨Z1509,(R (R Z5327 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2600,Z6350,Z2600,Z2600⟩,⟨Z3372,(R Z7142 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,Z7263,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4544 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R (R Z5591 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),Z6806,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z302,Z3830,Z7432,Z302⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z4966 u32 32) u79 79) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2204,Z5696,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6937,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4174 u120 120),(R Z7595 u94 94),(R u68 Z581 68)⟩,⟨Z1387,(R (R Z5125 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2420,(R Z6106 u74 74),Z2420,Z2420⟩,⟨(R Z3182 u64 64),(R (R Z7052 u64 64) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z879,(R (R Z4422 u32 32) u96 96),(R (R Z7740 u64 64) u94 94),Z879⟩,⟨(R Z1574 u32 32),Z5356,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2649,(R Z6478 u110 110),Z2649,Z2649⟩,⟨Z3422,(R (R Z7171 u64 64) u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,(R Z7292 u64 64),(R u4 Z156 4)⟩,⟨Z1105,(R Z4618 u107 107),Z1105,Z1105⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z5617 u32 32) u96 96) u107 107),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2808 53),(R Z6855 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,Z7456,(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R Z4994 u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2280 106),(R Z5731 u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3013 57),Z6973,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4244,Z7634,(R u78 Z680 78)⟩,⟨(R Z1420 u32 32),(R (R Z5209 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u40 Z2463 40),Z6186,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3246,(R Z7087 u74 74),Z3246,Z3246⟩⟩,⟨⟨Z915,(R (R Z4443 u32 32) u96 96),(R Z7781 u64 64),Z915⟩,⟨(R u65 Z1700 65),(R (R Z5431 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,(R Z6541 u94 94),Z2679,Z2679⟩,⟨Z3498,Z7193,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3749,(R (R Z7361 u64 64) u94 94),(R u68 Z173 68)⟩,⟨Z1137,(R Z4678 u120 120),Z1137,Z1137⟩,⟨(R u40 Z2038 40),(R (R Z5633 u32 32) u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u57 Z2917 57),(R Z6889 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3958 u120 120),(R Z7484 u110 110),(R u65 Z430 65)⟩,⟨Z1316,(R (R Z5028 u79 79) u107 107),Z1316,Z1316⟩,⟨Z2334,(R Z5801 u107 107),Z2334,Z2334⟩,⟨Z3084,(R Z6998 u94 94),Z3084,Z3084⟩⟩,⟨⟨Z715,(R Z4298 u120 120),(R Z7672 u64 64),Z715⟩,⟨Z1464,(R (R Z5259 u103 103) u107 107),Z1464,Z1464⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7115 u74 74),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z967,(R (R Z4460 u32 32) u96 96),Z7825,Z967⟩,⟨Z1779,Z5485,Z1779,Z1779⟩,⟨Z2716,(R Z6705 u64 64),Z2716,Z2716⟩,⟨Z3566,(R Z7223 u110 110),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36038 ok36038)
