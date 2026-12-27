import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s32143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260709) (lf 8117504237917893689392) (lf 155653)) (node (lf 15503581351) (lf 1080981567239487574) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 9372026947921477763116) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 1022438075651555408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812062219) (lf 3424613) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1080958476085461020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 9298276004821570879540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 8191020979543525720078) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 6040027141) (lf 1812127763) (lf 1812127763)) (node (lf 828761849185206420) (lf 136347495645212) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16443449541) (lf 9150621006130030886998) (lf 16443449541) (lf 16443449541)) (node (lf 2007219) (lf 8191237155624174780436) (lf 2007219) (lf 2007219))) (node (node (lf 102264984453258) (lf 1116987274514333740) (lf 102264984453258) (lf 102264984453258)) (node (lf 1024029) (lf 1117010363385823262) (lf 1024029) (lf 1024029)) (node (lf 1810525) (lf 124805308432410) (lf 1810525) (lf 1810525)) (node (lf 2056379) (lf 7674737332057157451802) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8117504245614475083838) (lf 1204363)) (node (lf 11879653541) (lf 139646433181703) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 9371783754641110941742) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 6493920523659648335884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 837768490630152220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491791) (lf 9298239979323086733370) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927759) (lf 936836692953399310) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 95660598870021) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819161239) (lf 1144050653250650140) (lf 12819161239) (lf 12819161239)) (node (lf 52232775720983) (lf 1135033558256894052) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 882793497961725974) (lf 8389566565) (lf 8389566565))) (node (node (lf 52231030431771) (lf 918833288956182580) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325103) (lf 1117024657037197342) (lf 12819325103) (lf 12819325103)) (node (lf 52232909873183) (lf 1044959918455324698) (lf 52232909873183) (lf 52232909873183)) (node (lf 17114718399) (lf 936845490254381104) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 122887) (lf 3457359) (lf 8191327255104513048646) (lf 122887)) (node (lf 12550774955) (lf 1135039056553410672) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 9298194936729743179822) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579047833768) (lf 8117261023746805940236) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81605370651179753903570950) (lf 3416479) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 132503030833297) (lf 1035930175722176540) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540187664) (lf 1035940071327170636) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 8191327224318187470862) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 8926216222) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 1035923578652311582) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 1022425976460066828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 8117423158830949711894) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476983971) (lf 102260621656069) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 9150395803058917769260) (lf 14161600707) (lf 14161600707)) (node (lf 14967054545) (lf 138003206111320) (lf 14967054545) (lf 14967054545)) (node (lf 3383707) (lf 999903581619077182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 3293529) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 6040043548) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 8855364995867386429492) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056431) (lf 8191147079233580695564) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 9059942428) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 113256409186332) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 1117005965339344974) (lf 6107619411) (lf 6107619411)) (node (lf 16175145169) (lf 891800697082265620) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416458905) (lf 139646432690183) (lf 12416458905) (lf 12416458905)) (node (lf 1126002723126591642) (lf 1144016568389681182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885015) (lf 124805308383252) (lf 16711885015) (lf 16711885015)) (node (lf 16712130777) (lf 990879889287249946) (lf 16712130777) (lf 16712130777))) (node (node (lf 810742502202318980) (lf 1035940073407561804) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98530627489893313900199942) (lf 963864884968865836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 1022431476434206768) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 999917875270238296) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3211559) (lf 8191345257408394657840) (lf 286727)) (node (lf 3288670247) (lf 1135024762163740677) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 810743596478529582) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 1022438076188426328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624254603) (lf 3424615) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 810743593928343580) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 918836584605384762) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 6493929531958414721038) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 8926298140) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 131948912345116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832672917) (lf 9372026971011221946454) (lf 14832672917) (lf 14832672917)) (node (lf 2023603) (lf 8117540251321749930004) (lf 2023603) (lf 2023603))) (node (node (lf 1946378253) (lf 810743599364210734) (lf 1946378253) (lf 1946378253)) (node (lf 8388976669) (lf 126450683035678) (lf 8388976669) (lf 8388976669)) (node (lf 68725718491165) (lf 1130494776270176282) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020088513050675347548) (lf 8117540254620284813338) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3195205) (lf 8191345265104976052286) (lf 1597587)) (node (lf 15637815465) (lf 136348368306276) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 927837186790375470) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 7969660049559096819724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 3359091) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 98962086723612) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 9372080998813587701818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1044923084010487822) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876947) (lf 98964972404766) (lf 10268876947) (lf 10268876947)) (node (lf 855785096216887446) (lf 837764092583575582) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038939215151126) (lf 1144052852273938532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 990879889018814486) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 98965106933812) (lf 52231030431759) (lf 52231030431759)) (node (lf 139650796044462) (lf 1144050653250650142) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364418591) (lf 124806382223408) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089209) (lf 1044931881311469616) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1171591) (lf 3244369) (lf 8560262142076933308496) (lf 1171591)) (node (lf 11745452171) (lf 1144050653720461432) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 9372026949020989390894) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 828750301762093068) (lf 892971) (lf 892971))) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961229026328720) (lf 1144016568389681180) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027448521) (lf 9298276018015710412876) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510992432) (lf 6789077440436839301140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 9060515870) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280873) (lf 837768490630152222) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061472918) (lf 1044959917515800588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089207) (lf 8191246163922941165590) (lf 2089207) (lf 2089207))) (node (node (lf 55528894275619) (lf 1080966174076698682) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 8486340038001930223660) (lf 55530505150531) (lf 55530505150531)) (node (lf 14966988961) (lf 138003608764510) (lf 14966988961) (lf 14966988961)) (node (lf 3260681) (lf 999906880153960516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384581) (lf 3440987) (lf 1384581) (lf 1384581)) (node (lf 792728653582860428) (lf 136347495153692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 1116991671688183860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 8117423153333391573004) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 95666571690012) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 1135020364117164060) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1144027563506303054) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 999887088139354132) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269787) (lf 918828890909671468) (lf 1269787) (lf 1269787)) (node (lf 483357) (lf 1080976068271767582) (lf 483357) (lf 483357)) (node (lf 1777865) (lf 1022431474555158548) (lf 1777865) (lf 1777865)) (node (lf 16712114361) (lf 8560027925209495666714) (lf 16712114361) (lf 16712114361))) (node (node (lf 56628003266595) (lf 1135019265209892940) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023060679) (lf 1035922479141044268) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1022439173552586808) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 8191210142822503530532) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 8191246182614638837816) (lf 548875)) (node (lf 7046766629) (lf 1144031962157006934) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 9371756733043346669614) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1044959922884509788) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 963865983540641820) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945487) (lf 9298086856935755857978) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906480301) (lf 720660612304289806) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 136348368306204) (lf 10403111059) (lf 10403111059)) (node (lf 12819308711) (lf 1080990361923141660) (lf 12819308711) (lf 12819308711)) (node (lf 990910679371776148) (lf 1135033558256894042) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1859795) (lf 6493947550754970746902) (lf 1859795) (lf 1859795))) (node (node (lf 51129237020685) (lf 95663551791109) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 139646433181726) (lf 8523341883) (lf 8523341883)) (node (lf 2072797) (lf 1022425977399590938) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529086) (lf 8560289133987883630618) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3227975) (lf 8191291225207982391364) (lf 106501)) (node (lf 3959791659) (lf 1080990363332509798) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 9371909855430677545006) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404873) (lf 7231799293808627335180) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 1116991671687872540) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 8486430127586663841868) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 8191147080333092323342) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 102263641554974) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 1035922479140667422) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441649815) (lf 9372081023002843512934) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8117315072439892623382) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 1080962874132037639) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 466993) (lf 783720899873718316) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 138001058627640) (lf 14967038159) (lf 14967038159)) (node (lf 2072817) (lf 936849888300892216) (lf 2072817) (lf 2072817)))) (node (node (node (lf 204807) (lf 3408215) (lf 8560289170271767347292) (lf 204807)) (node (lf 1417261) (lf 1144052852877934716) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 7600896326860307644468) (lf 121509793849541) (lf 121509793849541)) (node (lf 614443) (lf 936836692819181580) (lf 614443) (lf 614443))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 112156897542172) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 8486466157483194499150) (lf 14027432137) (lf 14027432137)) (node (lf 16175194289) (lf 6789095454835348815892) (lf 16175194289) (lf 16175194289))) (node (node (lf 5973155865) (lf 131950455947294) (lf 5973155865) (lf 5973155865)) (node (lf 4228341787) (lf 1116991671687872542) (lf 4228341787) (lf 4228341787)) (node (lf 66526426882073) (lf 1130507969604599822) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 8191345243114743496726) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 1135009369739460666) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 7896125292435443646508) (lf 13758931139) (lf 13758931139)) (node (lf 1810641) (lf 1022424878559035428) (lf 1810641) (lf 1810641)) (node (lf 3195149) (lf 990900780410830918) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 3244381) (lf 1646737) (lf 1646737)) (node (lf 1062944631225090188) (lf 810742494416699420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1144013269855141940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 8191246158425383026700) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 102258473926663) (lf 14026940557) (lf 14026940557)) (node (lf 3825639461) (lf 1035945568885194780) (lf 3825639461) (lf 3825639461)) (node (lf 14564352197) (lf 9298239990318203011150) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 8117360107336654782484) (lf 974931) (lf 974931))) (node (node (lf 50031738724379) (lf 963864887317676076) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959791645) (lf 963883575726948382) (lf 3959791645) (lf 3959791645)) (node (lf 52233044189259) (lf 1130488178931875862) (lf 52233044189259) (lf 52233044189259)) (node (lf 136904835801273) (lf 8117360110635189665818) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10847144907794660253702) (lf 113258623877198) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7896134315035445444742) (lf 1035922479141126188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678058756990325784612) (lf 1022425980218163268) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227927) (lf 8191246172719034187814) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 8191327247407931654200) (lf 1204357)) (node (lf 11342766245) (lf 138547391594586) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 837765194913890350) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 8190993956846249820172) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143932939) (lf 3285391) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015105872015) (lf 1080959575597105180) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 9298122885732774887482) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523751535) (lf 8191048001141289992206) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 139646903238684) (lf 14161240211) (lf 14161240211)) (node (lf 16577405079) (lf 1117024657037197340) (lf 16577405079) (lf 16577405079)) (node (lf 1098999269854576788) (lf 1135043453861691482) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007157) (lf 738678309885607958) (lf 2007157) (lf 2007157))) (node (node (lf 34636696870935) (lf 1135002772669693998) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 138546787418142) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909938767) (lf 1130524463084568602) (lf 52232909938767) (lf 52232909938767)) (node (lf 17114783983) (lf 972868789715271718) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1155205) (lf 3457357) (lf 8191345268403510935620) (lf 1155205)) (node (lf 3959775243) (lf 1117024657037197317) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 1135002771931217966) (lf 13893198019) (lf 13893198019)) (node (lf 1117024664621465800) (lf 8117243009348296425484) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 132503030849709) (lf 927843783054671900) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220488) (lf 9371909871923351961676) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 17114718415) (lf 8117423154432903200782) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517438318590189256710) (lf 117653515780101) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639529) (lf 837765192095219742) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 9372081032898448162936) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 8117360108436166410262) (lf 8523800679) (lf 8523800679))) (node (node (lf 2886000675) (lf 1144013270325116980) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 6862999537914772619308) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757518) (lf 124807858618438) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227907) (lf 1044936279357980728) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598041) (lf 3178841) (lf 598041) (lf 598041)) (node (lf 3020201997) (lf 102258473943068) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 7896125296833490157620) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 1044923083876270092) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 8926298119) (lf 1140973581) (lf 1140973581)) (node (lf 1482931) (lf 1135019264605519900) (lf 1482931) (lf 1482931)) (node (lf 16174948553) (lf 9371909873022863589454) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 738678309751390228) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877015) (lf 138547391594526) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 927843783054671902) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495359512) (lf 1022439170734014478) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164312) (lf 855771900465889306) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413499043) (lf 963882479369502796) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 7896134299634698403884) (lf 56630687899719) (lf 56630687899719)) (node (lf 14564335777) (lf 1022431475763118118) (lf 14564335777) (lf 14564335777)) (node (lf 3162383) (lf 990906277968969808) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379454317793767374980) (lf 3342687) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994347) (lf 963864884028997660) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523106831) (lf 9371981916323250487348) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 8191327223218675843084) (lf 7584194637) (lf 7584194637))) (node (node (lf 7674638256168252850316) (lf 113254932381701) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 1144031961552699420) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 1117010363385856086) (lf 14161584277) (lf 14161584277)) (node (lf 2023669) (lf 8191183112428646236180) (lf 2023669) (lf 2023669))) (node (node (lf 102264984453258) (lf 94567060504620) (lf 102264984453258) (lf 102264984453258)) (node (lf 434205) (lf 1144027563506122782) (lf 434205) (lf 434205)) (node (lf 104576584825608357357961242) (lf 1022435872735952918) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 8117423161029972967450) (lf 1007707) (lf 1007707))) (node (node (lf 15503532199) (lf 117656670470230) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1144008871808630828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 1022438074980466758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522847) (lf 8191210149419573297200) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 8191291214212866113584) (lf 548869)) (node (lf 8486285992611741450374) (lf 1080981567373705302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 9372080991117006307372) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 1130524466708447312) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9597722763) (lf 3457381) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1116987273641295900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 9372062981116543303732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 5682272792713718054926) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422740499) (lf 8926216220) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296319140) (lf 138546787336220) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564237461) (lf 9298194958719975735382) (lf 14564237461) (lf 14564237461)) (node (lf 2056439) (lf 8191246162823429537812) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1135001673023848492) (lf 15944730714125) (lf 15944730714125)) (node (lf 3557138461) (lf 1135024762163740702) (lf 3557138461) (lf 3557138461)) (node (lf 68725718605901) (lf 137999447965722) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 8191246166121964421146) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3350935) (lf 8191291221909447508030) (lf 1335435)) (node (lf 12416524453) (lf 139647037456474) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 918829987535618094) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 6789068428839538032652) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 918833285130780700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297862) (lf 9372026955618059157562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 972865489972428814) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182728842672787832836) (lf 95666437472286) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577454247) (lf 1144052852273938460) (lf 16577454247) (lf 16577454247)) (node (lf 48934106488855) (lf 1144040757645852772) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 891800697216483350) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696838159) (lf 963869285229969460) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 1135039055815114782) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451359) (lf 124805576917028) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114587327) (lf 972874287273410608) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 188423) (lf 3490127) (lf 8560262136579375169606) (lf 188423)) (node (lf 11611234443) (lf 1144046255673950320) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 9371981913024715604014) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621220008) (lf 8191048000041778364428) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 1080966172666970140) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226405969936) (lf 1117004865827799116) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722695761) (lf 8191345238716696985614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963853893275631750) (lf 6040043527) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 1080959575597105182) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 1022431474018287628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040055) (lf 8191210135125922136086) (lf 2040055) (lf 2040055))) (node (node (lf 8338730055520019054755) (lf 102263507599418) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 9297969755648862617644) (lf 14161633475) (lf 14161633475)) (node (lf 1827033) (lf 124809335013468) (lf 1827033) (lf 1827033)) (node (lf 3178761) (lf 936856485370658884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646727) (lf 3342681) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 6711132188) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 9298086853637220974644) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 8560081960708442816524) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 94566925828124) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1035941170838618140) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 1135020364117262414) (lf 6107586627) (lf 6107586627)) (node (lf 16175145137) (lf 936836693356052500) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563942553) (lf 139647037456414) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 963882476215304222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885015) (lf 1022407285298987028) (lf 16711885015) (lf 16711885015)) (node (lf 16712130745) (lf 999887088542007322) (lf 16712130745) (lf 16712130745))) (node (node (lf 1368103) (lf 1080976069681348684) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9298122878036193493036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 1022435874480783408) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 999920074293493852) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 8560280138883256778800) (lf 548871)) (node (lf 3825541159) (lf 1135024762768031830) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 8855247898978539700270) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1022439175700070488) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403045515) (lf 3457383) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 837765192095219740) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945543) (lf 9298077849736501100602) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177901) (lf 7010438366023221690382) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 126452897726492) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 136347495727132) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16443482261) (lf 9298276023513268551766) (lf 16443482261) (lf 16443482261)) (node (lf 2056419) (lf 8191327227616722354196) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 837765197128482862) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 131948912263198) (lf 1564735) (lf 1564735)) (node (lf 1567303803656044572) (lf 1022413882771505178) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 1139548161054703836) (lf 8191327230915257237530) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597603) (lf 3227973) (lf 8560289153779092930622) (lf 1597603)) (node (lf 15637881001) (lf 138547391594596) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 9298086850338686091310) (lf 6107537483) (lf 6107537483)) (node (lf 108807751456828358694338600) (lf 8117234002149041668108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688749) (lf 98962757812252) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 7896134317226884448332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 7010555459613533536270) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 98959536406535) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287270054) (lf 963864884028997662) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038389123694614) (lf 9150666050922397696102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072821) (lf 999887088273571862) (lf 2072821) (lf 2072821))) (node (node (lf 10551960982613777399830) (lf 98964972798004) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516153) (lf 1144052852273938462) (lf 516153) (lf 516153)) (node (lf 69825364353055) (lf 101165807984696) (lf 69825364353055) (lf 69825364353055)) (node (lf 2089201) (lf 855785095008075832) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1237127) (lf 3260753) (lf 8191345275000580702288) (lf 1237127)) (node (lf 12550758563) (lf 1144052852273938437) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 9298276001523035996206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 855771899526365196) (lf 909387) (lf 909387))) (node (node (lf 113811198697611) (lf 3383707) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 927853678659469340) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 9372081008709192351820) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 7010438369321756573716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893719) (lf 126452763508766) (lf 5972893719) (lf 5972893719)) (node (lf 136901614280857) (lf 963869282075574302) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798001593970114710) (lf 1130488178395004942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8191291199919214952470) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528357437477) (lf 1116994971095728186) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505183301) (lf 8855274919476792344620) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826977) (lf 127558583844968) (lf 1826977) (lf 1826977)) (node (lf 3293449) (lf 1044942876427747396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646725) (lf 3473755) (lf 1646725) (lf 1646725)) (node (lf 1062946280693907620) (lf 138546786844700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707800064226900869260) (lf 1135006070466101300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 8191210129628363997196) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 98964972404764) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 1144027563506122780) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 9298194954321929224270) (lf 1728659) (lf 1728659)) (node (lf 974965) (lf 1044923084413141012) (lf 974965) (lf 974965))) (node (node (lf 17044376608787) (lf 918828887084204039) (lf 17044376608787) (lf 17044376608787)) (node (lf 1024059) (lf 1117004865827602462) (lf 1024059) (lf 1024059)) (node (lf 2040025) (lf 1022439171136667668) (lf 2040025) (lf 2040025)) (node (lf 16712016089) (lf 7674593216869081333786) (lf 16712016089) (lf 16712016089))) (node (node (lf 10846892702916925472774) (lf 1144026464464650316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 1116987273641672748) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 1044959920468590648) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 8191147093527231856678) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3359023) (lf 8117504242315940200504) (lf 548883)) (node (lf 3825606697) (lf 8926298202) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 7600896323561772761134) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 5460875833932270125068) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624369291) (lf 3359083) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 95663551791132) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 963872581550260282) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399170220) (lf 6493947546356924235790) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 12013723795) (lf 136348502523932) (lf 12013723795) (lf 12013723795)) (node (lf 12819308695) (lf 1117019159478976540) (lf 12819308695) (lf 12819308695)) (node (lf 1098999269854691476) (lf 1117024657037197402) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763))) (node (node (lf 6241361941) (lf 95666437832750) (lf 6241361941) (lf 6241361941)) (node (lf 4228243487) (lf 126450683117598) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1022431474957811738) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 828752502127525924) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 172037) (lf 3260743) (lf 8560226106682844512324) (lf 172037)) (node (lf 3154468899) (lf 1080990361923141639) (lf 3154468899) (lf 3154468899)) (node (lf 13893214411) (lf 1035923578652672046) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 7305586270103599759372) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 3408249) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703085) (lf 1135006070465789980) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434569) (lf 9150512914241415659596) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 8560081961807954444302) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836387863) (lf 112159246352414) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989973884518550) (lf 1116987273641295902) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609976631495) (lf 9298276037806919712880) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 8191102048734865047574) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805772432) (lf 1116991672560844852) (lf 10805772432) (lf 10805772432)) (node (lf 175926021652528) (lf 8855220876281263800364) (lf 175926021652528) (lf 175926021652528)) (node (lf 17114587351) (lf 124807321747518) (lf 17114587351) (lf 17114587351)) (node (lf 2040049) (lf 972878685319921720) (lf 2040049) (lf 2040049)))) (node (node (node (lf 204817) (lf 3424599) (lf 204817) (lf 204817)) (node (lf 3288703013) (lf 94560953024540) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 837768493448773684) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133264657432618) (lf 972865489838211084) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927837190414786694) (lf 3506559) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3557187619) (lf 1035940071326973980) (lf 3557187619) (lf 3557187619)) (node (lf 16174948557) (lf 8855401038958056620110) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 8117261028144852451348) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893333) (lf 136347495153669) (lf 10268893333) (lf 10268893333)) (node (lf 3959840795) (lf 1135006070465789982) (lf 3959840795) (lf 3959840795)) (node (lf 1549304248486510664) (lf 1022431474152505358) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66528440295513) (lf 8560289131788860375062) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88255274378863047984037892) (lf 1144016568860000314) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758963909) (lf 918828888695078956) (lf 13758963909) (lf 13758963909)) (node (lf 14832771233) (lf 1044959919126413348) (lf 14832771233) (lf 14832771233)) (node (lf 3244301) (lf 999907979665588294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384601) (lf 3342685) (lf 1384601) (lf 1384601)) (node (lf 1062946280693858444) (lf 837764092583575580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 8855473082258443518004) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8117504218126684389388) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 102263641554972) (lf 11879587985) (lf 11879587985)) (node (lf 3825639445) (lf 1080981565829988380) (lf 3825639445) (lf 3825639445)) (node (lf 14564352149) (lf 9298276019115222040654) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 8191147083631627206676) (lf 974899) (lf 974899))) (node (node (lf 50029859659787) (lf 94566926204972) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389091373) (lf 113255738097694) (lf 8389091373) (lf 8389091373)) (node (lf 52233044189211) (lf 124805308399638) (lf 52233044189211) (lf 52233044189211)) (node (lf 9187586568371679461560) (lf 8191147086930162090010) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10847144907794593103878) (lf 1144027563976278094) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 1080958476085919788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 1022439174357893188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 7969822198936891752496) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 8191345261806441168952) (lf 1597573)) (node (lf 11879653543) (lf 138547525812314) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 8855274920576303972398) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 5534689831825006821388) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 1116988373152940060) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 1135009369000984634) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584211023) (lf 792721504877281294) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 139647037456412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259559) (lf 1135039055815114780) (lf 12819259559) (lf 12819259559)) (node (lf 1761367) (lf 1144052852273938522) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 792721505414152214) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915351) (lf 1144009971319816197) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705583) (lf 139646433263646) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 999883786316136474) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783967) (lf 999890387479543846) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1220741) (lf 3359055) (lf 7969930297422576746566) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 1135039055815114757) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893197963) (lf 1144009971320176686) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465768) (lf 8191029985643268849676) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 132503030849705) (lf 963872580610506780) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396576851988690042896) (lf 1117004865827717196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718383) (lf 8191210130727875624974) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777027746147745798) (lf 117656670355486) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639513) (lf 918829986595848222) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 1022399588180606988) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 8191147084731138834454) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422871587) (lf 1144013269854748679) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 7896017206044386557996) (lf 13624713411) (lf 13624713411)) (node (lf 14967087321) (lf 124808529707088) (lf 14967087321) (lf 14967087321)) (node (lf 3416479) (lf 936853186835775550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 112155286552604) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 9150503893848021368884) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 7231862344203410636812) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 139646903238663) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 1144026463994478620) (lf 12550840499) (lf 12550840499)) (node (lf 16174948497) (lf 113256409284686) (lf 16174948497) (lf 16174948497)) (node (lf 16175177937) (lf 792721505279934484) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805780629) (lf 138546786844679) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 963872580610506782) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601495359512) (lf 1130525561790906382) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164280) (lf 891800697484918810) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413531813) (lf 112159112249420) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990211) (lf 927836087278747692) (lf 47834057990211) (lf 47834057990211)) (node (lf 1777825) (lf 1044959919260631078) (lf 1777825) (lf 1777825)) (node (lf 3211535) (lf 999913477223727184) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 94564040146972) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 9150666023434607001652) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 8191345237617185357836) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 113258757996572) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 6711623708) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836805) (lf 1135024762163773526) (lf 14832836805) (lf 14832836805)) (node (lf 2056437) (lf 8117423157731438084116) (lf 2056437) (lf 2056437))) (node (node (lf 10403070090) (lf 1035922481221517356) (lf 10403070090) (lf 10403070090)) (node (lf 1024053) (lf 117653784674334) (lf 1024053) (lf 1024053)) (node (lf 104576584825608357357895706) (lf 1022438071759241238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 8191210137324945391642) (lf 1007675) (lf 1007675))) (node (node (lf 11745419427) (lf 117656804687958) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 8855473077860397006892) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1022439174492110918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 8560145030894435418160) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 8117540266714912718896) (lf 90119)) (node (lf 1384489) (lf 1117010364258517078) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 6862999539014284247086) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022439175163199568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403029131) (lf 3359079) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 1135001672419213340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 9372080995515052818484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 720658413281001486) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570224147) (lf 6040027143) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319124) (lf 139646433181724) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443449493) (lf 9150666042126304673878) (lf 16443449493) (lf 16443449493)) (node (lf 2023651) (lf 8117504222524730900500) (lf 2023651) (lf 2023651))) (node (node (lf 1946378261) (lf 1135001673158066220) (lf 1946378261) (lf 1946378261)) (node (lf 8389042221) (lf 1144031961552699422) (lf 8389042221) (lf 8389042221)) (node (lf 51133398229021) (lf 1022407285701640218) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389566557) (lf 8117504225823265783834) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1597579) (lf 3522881) (lf 8117540274411494113342) (lf 1597579)) (node (lf 15637749925) (lf 131950321729636) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 9298077843139431333934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 7231790286609372577804) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017453136196747268) (lf 3506545) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959233624260750) (lf 927840484519739420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191291231262545068174) (lf 9298276008120105762874) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 990879888481943566) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836929063844724740) (lf 95666571690014) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577454231) (lf 783720896249823262) (lf 16577454231) (lf 16577454231)) (node (lf 52232641372183) (lf 1135039055815114852) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 936836693490270230) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 963869285364187188) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551866543) (lf 1144046255204073502) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 124805711134758) (lf 69825364418639) (lf 69825364418639)) (node (lf 9408965512754617893054) (lf 990888685782925360) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3178833) (lf 8191345269503022563398) (lf 319495)) (node (lf 11745452195) (lf 1144046255808168048) (lf 11745452195) (lf 11745452195)) (node (lf 59929625501773) (lf 9150666020136072118318) (lf 59929625501773) (lf 59929625501773)) (node (lf 909421) (lf 8559982881516640485388) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044590043142) (lf 3473789) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1080961229026328744) (lf 1116994970222805020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448525) (lf 9150621000632472748108) (lf 14027448525) (lf 14027448525)) (node (lf 62129454063665) (lf 8560289127390813863950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 9060433950) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 1135002771930857502) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 1022435872064864268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 8191237156723686408214) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351717) (lf 102260621656071) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9371756731943835041836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967054497) (lf 138003474546780) (lf 14967054497) (lf 14967054497)) (node (lf 3211529) (lf 972885282389688388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187973) (lf 3359067) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 126450682544156) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 963869282344288308) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 8117396131735627300876) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 94567060045852) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 1080977167783411740) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 1144027563506221134) (lf 6107586579) (lf 6107586579)) (node (lf 132506789224625) (lf 972865490375082004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14564139161) (lf 783720902088310828) (lf 14564139161) (lf 14564139161)) (node (lf 483381) (lf 112156226453534) (lf 483381) (lf 483381)) (node (lf 14564384921) (lf 1022418280415428628) (lf 14564384921) (lf 14564384921)) (node (lf 16712114409) (lf 1044923084815794202) (lf 16712114409) (lf 16712114409))) (node (node (lf 25841275035683) (lf 1080976068271767559) (lf 25841275035683) (lf 25841275035683)) (node (lf 98531217821735768226848774) (lf 9371909854331165917228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 1022439173015715888) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 1044956070567280732) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 8117423177522647384120) (lf 155659)) (node (lf 7046766631) (lf 1135024762902249558) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 9150395804158429397038) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 1022439175968505948) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476787339) (lf 3506535) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 918829986595848220) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 7896134307331279798330) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484301) (lf 8117243010447808053262) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 131950321729564) (lf 12013707411) (lf 12013707411)) (node (lf 12819308723) (lf 138546787418140) (lf 12819308723) (lf 12819308723)) (node (lf 16443285653) (lf 9372081014206750490710) (lf 16443285653) (lf 16443285653)) (node (lf 2056403) (lf 8191345242015231868948) (lf 2056403) (lf 2056403))) (node (node (lf 6241361947) (lf 963865986695086126) (lf 6241361947) (lf 6241361947)) (node (lf 4228341807) (lf 136347495645214) (lf 4228341807) (lf 4228341807)) (node (lf 1567320846287601692) (lf 1022418280818081818) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 2089087) (lf 8560262112390119358490) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 1400875) (lf 139646903238756) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 9371873826633658515502) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487591464) (lf 8191020978444014092300) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 774698310208405636) (lf 3424627) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719401) (lf 1035926877187244060) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 927853679464792140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 7305703364793423233038) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147957909) (lf 102263507337246) (lf 12147957909) (lf 12147957909)) (node (lf 1107989974287270038) (lf 94564040146974) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441748119) (lf 9298240003512342544486) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 1044923084547358742) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777399822) (lf 1080962874132037637) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516145) (lf 6862972516317008347180) (lf 516145) (lf 516145)) (node (lf 12913148743045081579550) (lf 124806919094328) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 16980582641) (lf 882806692772347960) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1368199) (lf 3342673) (lf 8191345279398627213400) (lf 1368199)) (node (lf 12550758539) (lf 1144052852743716988) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 9372062977818008420398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 882793497290637324) (lf 909355) (lf 909355))) (node (node (lf 783705509597364358) (lf 3408255) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961228892078224) (lf 963882476215304220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948559) (lf 963883575995449422) (lf 16174948559) (lf 16174948559)) (node (lf 16175194345) (lf 8191029990041315360788) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410069) (lf 126450682544135) (lf 3825410069) (lf 3825410069)) (node (lf 1116994424494424216) (lf 98962086723614) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 124805308334094) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 8117540252421261557782) (lf 2023655) (lf 2023655))) (node (node (lf 55528894308389) (lf 1135009369605242938) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953832472922519257092) (lf 9297996777246626889772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14832836817) (lf 1022408385884373028) (lf 14832836817) (lf 14832836817)) (node (lf 3326217) (lf 936857584882286662) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253521) (lf 3490139) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 139646432690204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 1144013269855060020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 8117450174931155845132) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 98965106622492) (lf 10805715085) (lf 10805715085)) (node (lf 3557187621) (lf 117653784674332) (lf 3557187621) (lf 3557187621)) (node (lf 14430134467) (lf 9371981930616901648462) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 8191093040436098662420) (lf 958547) (lf 958547))) (node (node (lf 32437673631771) (lf 963864884028997637) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857181) (lf 1135019264605519902) (lf 3959857181) (lf 3959857181)) (node (lf 1777817) (lf 1044959918052671508) (lf 1777817) (lf 1777817)) (node (lf 16712016057) (lf 8191102050933888303130) (lf 16712016057) (lf 16712016057))) (node (node (lf 88859811084653856798556166) (lf 963883578881130574) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 1135001672419590188) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 1130525565012131902) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 8560081975002093977638) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 8191291218610912624696) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 131950321729626) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 7896044228741662457902) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 720654015100207116) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 95664222879772) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 8855401027962940342330) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 7010456380421731205134) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 138547391594524) (lf 14161207443) (lf 14161207443)) (node (lf 16577454265) (lf 1135033558256893980) (lf 16577454265) (lf 16577454265)) (node (lf 1098997070428668052) (lf 1135039055815114842) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1728691) (lf 8117261029244364079126) (lf 1728691) (lf 1728691))) (node (node (lf 6241361933) (lf 1080959577006932014) (lf 6241361933) (lf 6241361933)) (node (lf 8523341871) (lf 131948912345118) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1022435873004388378) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 999889287967916068) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 303109) (lf 3342663) (lf 8191327254005001420868) (lf 303109)) (node (lf 3959808043) (lf 1135033558861054054) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1080959575597465646) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 7674521151578461880332) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526761) (lf 1144013269854748700) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434513) (lf 9298086866831360507980) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 8117396132835138928654) (lf 16040911055) (lf 16040911055))) (node (node (lf 47830836371475) (lf 113258623778846) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 1135001672419213342) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 9372063014101892137072) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 6789194535126662774806) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 1135006071070359604) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 138001461280830) (lf 17114587343) (lf 17114587343)) (node (lf 139654890193136) (lf 990893083829436472) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 335889) (lf 3473751) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 95660598870044) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 9150422829054728552500) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 990879888347725836) (lf 1958125) (lf 1958125))) (node (node (lf 927837190347636870) (lf 3539327) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959840803) (lf 1080976068271767580) (lf 3959840803) (lf 3959840803)) (node (lf 14027432081) (lf 9150548944137946316878) (lf 14027432081) (lf 14027432081)) (node (lf 16175177961) (lf 8191048004439824875540) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805780631) (lf 136348368306206) (lf 10805780631) (lf 10805780631)) (node (lf 3959775259) (lf 1144013269854748702) (lf 3959775259) (lf 3959775259)) (node (lf 1549287205854838808) (lf 1022435872199081998) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 66528306077785) (lf 792721505682587674) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88255274414891845003001860) (lf 1144016568389681159) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 9150503889449974857772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1810593) (lf 1022418281623388198) (lf 1810593) (lf 1810593)) (node (lf 3260685) (lf 1044943975939375174) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646745) (lf 3277151) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 918828887084204060) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 9150620987438333214772) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 8191291194421656813580) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 112159112134684) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 1117010363385823260) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832787653) (lf 9372081009808703979598) (lf 14832787653) (lf 14832787653)) (node (lf 679987) (lf 8560081965106489327636) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 94566926286892) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389091357) (lf 113256409186334) (lf 8389091357) (lf 8389091357)) (node (lf 51133398278171) (lf 1130507970141470742) (lf 51133398278171) (lf 51133398278171)) (node (lf 1024123) (lf 8117396139432208695322) (lf 1024123) (lf 1024123))) (node (node (lf 11745435815) (lf 117656670388310) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 1116987273641754668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1022431477910601798) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 8117396151526836600880) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 8191237178713918963774) (lf 1138823)) (node (lf 12416524455) (lf 139646433181701) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 9150422825756193669166) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 5682263784414951669772) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217805837) (lf 3408241) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 1135002771930857500) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 9298194943326812946490) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584210991) (lf 828750301896310798) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 94566925828126) (lf 1220629) (lf 1220629)) (node (lf 12819259543) (lf 1144046255204073500) (lf 12819259543) (lf 12819259543)) (node (lf 48934106587207) (lf 1080990361923141732) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131109) (lf 828750302433181718) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696870927) (lf 1144009971790233646) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705567) (lf 1117019159478976542) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938719) (lf 1022439171539320858) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114783935) (lf 828759099197292592) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1351813) (lf 3408207) (lf 8560226107782356140102) (lf 1351813)) (node (lf 11745468587) (lf 1135039056419192944) (lf 11745468587) (lf 11745468587)) (node (lf 927853687049044106) (lf 1080959575597547566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080992019110232232) (lf 720660612170072076) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849681) (lf 102260621656092) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901283135817486237712) (lf 1135019264605634636) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 8191246159524894654478) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777031044749778950) (lf 117653515780103) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11511308765289616048152) (lf 963865983540641822) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 124805308317708) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 8117396137233185439766) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 963872580610506759) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 810742497637990444) (lf 14161584323) (lf 14161584323)) (node (lf 1827037) (lf 138002669240400) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 972881983854805054) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187975) (lf 3227993) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 113254932398108) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 9298077846437966217268) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 8560027917512914272268) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 2013495301) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 963883575726948380) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1035941170838716494) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177905) (lf 828750302298963988) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393365) (lf 138547525812254) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078634) (lf 102260621656094) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1549304248486395928) (lf 1044959917650018318) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 13872496543863466033208) (lf 936836693758705690) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 774711505958748292) (lf 112159112331340) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687883331) (lf 9298086849239174463532) (lf 56630687883331) (lf 56630687883331)) (node (lf 1712289) (lf 1022418282294476848) (lf 1712289) (lf 1712289)) (node (lf 3244303) (lf 1044949473497514064) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 94564711235612) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534031) (lf 9298239976024551850036) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389501029) (lf 720657313769357326) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 117653515763717) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 126450683035676) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482329) (lf 1144031961552732246) (lf 16443482329) (lf 16443482329)) (node (lf 2007267) (lf 8191210134026410508308) (lf 2007267) (lf 2007267))) (node (node (lf 12483518610) (lf 1080958477495304236) (lf 12483518610) (lf 12483518610)) (node (lf 368669) (lf 1035945568885194782) (lf 368669) (lf 368669)) (node (lf 104576584816600607743361050) (lf 1022439171270885398) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 8117450182627737239578) (lf 2072827) (lf 2072827))) (node (node (lf 127005338427555) (lf 1035945570965700694) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 9150666019036560490540) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 1044959921408114758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 8191327243009885143088) (lf 155655)) (node (lf 2751782949) (lf 1117010364392734806) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 7600869301964008489006) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1044959922079203408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476770955) (lf 3408231) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 1144008871808172060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 7896125300132025040954) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 6124994650483552600078) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422773267) (lf 9060433948) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 126450683117596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482309) (lf 9298239994716249522262) (lf 16443482309) (lf 16443482309)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069845) (lf 1144008872278605868) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389042205) (lf 6711623710) (lf 8389042205) (lf 8389042205)) (node (lf 68725718605853) (lf 1022408385213284378) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389501021) (lf 8191291202118238208026) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8191327250706466537534) (lf 1335443)) (node (lf 12416589993) (lf 131948912345095) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 9371864819434403758126) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 7674512144379207122956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017453136398098436) (lf 3539313) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 963869282075574300) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 9372062984415078187066) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735087) (lf 999887087736700942) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836931263069331460) (lf 98959536406533) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16577257623) (lf 810742494416699422) (lf 16577257623) (lf 16577257623)) (node (lf 103367511432038939215151174) (lf 1135043453861691492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 972865490509299734) (lf 2040053) (lf 2040053))) (node (node (lf 52231030431767) (lf 98962086723591) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325167) (lf 1135043453861691422) (lf 17114325167) (lf 17114325167)) (node (lf 52232641437727) (lf 137999850668070) (lf 52232641437727) (lf 52232641437727)) (node (lf 2089213) (lf 999895885037682736) (lf 2089213) (lf 2089213)))) (node (node (node (lf 581639) (lf 3211601) (lf 8191327260602071187536) (lf 581639)) (node (lf 12550791339) (lf 1135043454465704056) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 9298239972726016966702) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 792721504743063564) (lf 893003) (lf 893003))) (node (node (lf 113809185431691) (lf 3506557) (lf 113809185431691) (lf 113809185431691)) (node (lf 8855234388183685070992) (lf 1135009369000722460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178595533) (lf 9298239989218691383372) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 720658413683654676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 8926298142) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 1144009971319816222) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 1022439170599796748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 8117459187627968741398) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528357404707) (lf 102263507681338) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 837764095402262572) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 124809469231198) (lf 1827025) (lf 1827025)) (node (lf 3227913) (lf 990899680899203140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253509) (lf 3391835) (lf 1253509) (lf 1253509)) (node (lf 130303739076749) (lf 131948911771676) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 9298122882434240004148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 8191183108030599725068) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 95666437472284) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 1117005965339246620) (lf 12550824099) (lf 12550824099)) (node (lf 1761491) (lf 1035941170838798414) (lf 1761491) (lf 1761491)) (node (lf 16174948529) (lf 990879888884596756) (lf 16174948529) (lf 16174948529))) (node (node (lf 7969822190145161576596) (lf 810742499852582956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 483373) (lf 112156897542174) (lf 483373) (lf 483373)) (node (lf 136903762043081) (lf 1022425976996937748) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114393) (lf 8191093043734633545754) (lf 16712114393) (lf 16712114393))) (node (node (lf 56628003282983) (lf 1117004866700378188) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393167559) (lf 94564711612460) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859779) (lf 1044959919931719728) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 1044957170078908510) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 8191210153817619808312) (lf 286731)) (node (lf 3825541157) (lf 1144031962022789206) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 9297969756748374245422) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 1130525567025397852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 927837185984806940) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 927843783860142138) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 8191029986742780477454) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 131950455947292) (lf 14161191059) (lf 14161191059)) (node (lf 12416606359) (lf 139646433263644) (lf 12416606359) (lf 12416606359)) (node (lf 1098999269854691524) (lf 1117019159478976602) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056371) (lf 720660612841160726) (lf 2056371) (lf 2056371))) (node (node (lf 1946329101) (lf 963865983540641799) (lf 1946329101) (lf 1946329101)) (node (lf 4228341791) (lf 138546787336222) (lf 4228341791) (lf 4228341791)) (node (lf 1810637) (lf 1130507970409906202) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 8191345245313766752282) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3342661) (lf 7969930296323065118788) (lf 1089541)) (node (lf 3154485291) (lf 139647037456484) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 9298122879135705120814) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803303) (lf 720658413146783756) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719377) (lf 1080962874132037660) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 927853680135880780) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 7674638246268285353998) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 102258473943047) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675349635222) (lf 94564711235614) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110881991) (lf 9298276032309361573990) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 8191093041535610290198) (lf 2007221) (lf 2007221))) (node (node (lf 10551960982613777367054) (lf 1080962875541815348) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228325425) (lf 783720899202629676) (lf 4228325425) (lf 4228325425)) (node (lf 12913288357382577569822) (lf 101165808181304) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2072825) (lf 891813892027105336) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1630343) (lf 3359063) (lf 8560289168072744091736) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1144052852273938439) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 9372080992216517935150) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 891800696545394700) (lf 811083) (lf 811083))) (node (node (lf 927820697673220230) (lf 3441023) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 112156226453532) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 963883576666538062) (lf 14027448465) (lf 14027448465)) (node (lf 16175194321) (lf 720660612706942996) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972893717) (lf 126452897726494) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 1080962874132037662) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 1022413881966198798) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023639) (lf 8191327228716233981974) (lf 2023639) (lf 2023639))) (node (node (lf 55528894341157) (lf 1135009369000722439) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 9371783753541599313964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1810649) (lf 1022418281489170468) (lf 1810649) (lf 1810649)) (node (lf 3178765) (lf 972886381901316166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384593) (lf 3539291) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907596) (lf 783720896249823260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1080962874132430900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 8191237151226128269324) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 102258473926661) (lf 11879456909) (lf 11879456909)) (node (lf 3557187605) (lf 117654455762972) (lf 3557187605) (lf 3557187605)) (node (lf 14430134419) (lf 9150666037728258162766) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 7674638249566820237332) (lf 974947) (lf 974947))) (node (node (lf 50029859676187) (lf 963864887183458348) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389091381) (lf 1144026463994478622) (lf 8389091381) (lf 8389091381)) (node (lf 16711884953) (lf 1022401787874983958) (lf 16711884953) (lf 16711884953)) (node (lf 16711884985) (lf 7010555466210603302938) (lf 16711884985) (lf 16711884985))) (node (node (lf 10847144904496058220550) (lf 963883579015348302) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 1144008871808548908) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 1044959920871243838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 8191210143922015158310) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 8117540271112959230008) (lf 1138821)) (node (lf 7046897705) (lf 136348368306266) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 837765194242801710) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 8117206980551277395980) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 1035923578652311580) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 9150548933142830039098) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 8117261024846317568014) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 138547525812252) (lf 12013756563) (lf 12013756563)) (node (lf 12416508055) (lf 1144040757645852700) (lf 12416508055) (lf 12416508055)) (node (lf 1098999269451923604) (lf 1144046255204073562) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9224480056518695862450) (lf 8191048005539336503318) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 17044242358287) (lf 1135002772535476270) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 136347495727134) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1022438072027676698) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1044925284241702948) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 565253) (lf 3375437) (lf 8560262135479863541828) (lf 565253)) (node (lf 3154468875) (lf 1144040758115811430) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 1116988373153300526) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 7969669056758351577100) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 918836583665713180) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843418129) (lf 9298122895628379537484) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 8191183109130111352846) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256524826167014998022) (lf 113258757996574) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8120639541) (lf 1144008871808172062) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 9372081028500401651824) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 7010555464011580047382) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 1135006071204577332) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9371729710346070769708) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 124807724400708) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162371) (lf 999900283084193848) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3490135) (lf 598033) (lf 598033)) (node (lf 3288702989) (lf 98959536406556) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301381) (lf 9297996781644673400884) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 999887087602483212) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 9059942405) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 1117004865827602460) (lf 3959840787) (lf 3959840787)) (node (lf 132505178579089) (lf 9298122896727891165262) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 8559982885914686996500) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393367) (lf 138546786844677) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 918836583665713182) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1549304248486510616) (lf 1130524462279262222) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66527500640313) (lf 828750302701617178) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414894044227608580) (lf 927853682350473292) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 1022425978204897318) (lf 1777873) (lf 1777873)) (node (lf 3326221) (lf 972891879459455056) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646761) (lf 3318163) (lf 1646761) (lf 1646761)) (node (lf 26941189349415) (lf 927836086473162780) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784583) (lf 9298194940028278063156) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 8117540246923703418892) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027202705) (lf 112159246352412) (lf 14027202705) (lf 14027202705)) (node (lf 3557072917) (lf 1135024762163740700) (lf 3557072917) (lf 3557072917)) (node (lf 14832787605) (lf 1080981565830021206) (lf 14832787605) (lf 14832787605)) (node (lf 111830139851395718072385586) (lf 8117396136133673811988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707979) (lf 94564711235591) (lf 50031738707979) (lf 50031738707979)) (node (lf 434221) (lf 1135020364117164062) (lf 434221) (lf 434221)) (node (lf 104576584825608357357961290) (lf 1022425977131155478) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040507) (lf 8191183115727181119514) (lf 1040507) (lf 1040507))) (node (node (lf 127005338443943) (lf 117656804606038) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489772093574) (lf 1135001672419672108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490079) (lf 8117423173124600873008) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 8191246185913173721150) (lf 1204359)) (node (lf 15637749927) (lf 139646903238746) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 9297996778346138517550) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 720657313635139596) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1144009971319816220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 9150666026733141884986) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 855771899660582926) (lf 8523735143) (lf 8523735143))) (node (node (lf 29139004465171) (lf 94567060045854) (lf 29139004465171) (lf 29139004465171)) (node (lf 12013854871) (lf 1135043453861691420) (lf 12013854871) (lf 12013854871)) (node (lf 52232775721031) (lf 1117019159478976612) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 855771900197453846) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915343) (lf 837768495663366196) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216607263) (lf 1135033558256893982) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364451407) (lf 1130525562596212762) (lf 69825364451407) (lf 69825364451407)) (node (lf 17114718431) (lf 855780696961564720) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1613957) (lf 3440975) (lf 8117540278809540624454) (lf 1613957)) (node (lf 11611234467) (lf 1135039055815114759) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1135002771931299886) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 6789095450437302304780) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 132503030833321) (lf 102261292744732) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226540220432) (lf 1144026463994593356) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372026984762097385646) (lf 8191291195521168441358) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429659287) (lf 117656804573214) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 95663551791134) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 1022413881831981068) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 8191183113528157863958) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013838499) (lf 963872583899070522) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 8855247897879028072492) (lf 13624729795) (lf 13624729795)) (node (lf 14967087265) (lf 124809066578008) (lf 14967087265) (lf 14967087265)) (node (lf 3547567) (lf 990896382364319806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3277145) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 117653515780124) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 927840485325258804) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 8117360102938608271372) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 2013495303) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 113255738097692) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1080977167783510094) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 855771900063236116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563877013) (lf 139646903238686) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078618) (lf 1135009369000722462) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777879) (lf 1022401787740766228) (lf 1777879) (lf 1777879)) (node (lf 16712130793) (lf 972865490777735194) (lf 16712130793) (lf 16712130793))) (node (node (lf 810740302977712260) (lf 112156897542151) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687948871) (lf 963864884297777196) (lf 56630687948871) (lf 56630687948871)) (node (lf 999920078052524192) (lf 1022425978875985968) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3260687) (lf 990910676015480920) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1812045835) (lf 3391845) (lf 1812045835) (lf 1812045835)) (node (lf 91276186993368266130636814) (lf 1035922479140667420) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104501263) (lf 9372026952319524274228) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 8117234003248553295886) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 117656804573212) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 131948912263196) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836757) (lf 1144031961552814166) (lf 14832836757) (lf 14832836757)) (node (lf 2007251) (lf 8117450179329202356244) (lf 2007251) (lf 2007251))) (node (node (lf 12483518602) (lf 1080958476085460999) (lf 12483518602) (lf 12483518602)) (node (lf 1024045) (lf 1080981565829988382) (lf 1024045) (lf 1024045)) (node (lf 104576584825607806998102042) (lf 1130525562327777302) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 8560172040397571784730) (lf 2089211) (lf 2089211))) (node (node (lf 15503515811) (lf 1035945571099918422) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 9298239971626505338924) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 1022435876628267088) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 8191246178216592326704) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p32143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a62cd878ea34f02f46a651a586ee260a4e6c3671399468e01c803d057208f413651a18cde09c28cec7292339464e1549192a33f00e401e8270a33b00ec01e82d92339204e4658812a33b0d0c183519b840e376a8bad17500b5466602d9175014d465e355860aa32b27341b289b4a32708bc1404889911222dc41f519185c20caa8c7c5610a81220e4518882a31b15ac28a47d9808222e43ec80c0a3171dfc3c082910751462602080c1073e030a8c3c69f0bf11f1e45787c700b546162609157a2ae016a8afc05b22be07428c1c30b065d460644088b7118545fe0ab8078a2fb0a2c101517b90b21fbe45c87eea2cb05848b248ab918222ac37b517988f2148c4f7517790b61f9645d87e4a2eb1f443e2517387ea12b28b8c04b009a0cca8b7c37906fa2f0a8b6c725115b22dc45686f6a2d7136c03c485d915e21728b4c8b90fb145468b4915119f545a62cd85a519c5459e42387d191761f428b2c0f300f1458e025804d065d458607a807898a70dec1b58c52a2bf1ff43e2515d8e1a1bec28950b980b642e442f515b8b1e11b28abd1570f8d456642e9157915e21228aac2c100f11f2602d87c91132217c2ae47ff915e1ffa517ca2d145e01e28a9c16500f105fe2b0854482fb05fc010817ca2a3167c66b514f8572225635882a28a330ccc195811102ae050a288c5110dfe1462429c8b710a5194e34d84b10ca62254240484390f6210a7e5c6990b361cec7e5514d904e2082445c8a31115452e1548282a2930fbc30451478d920a9c14f483b919620ea865c5e3219543e6123878105c243e28a2c7390d3e1e3a8a1c2010541450607480cea27f0f7c2fc50eb919243aa89ec70105ce143c1e8802ca277184c36451398c7644de113834ca26b14ec1995133898e129a898c43308cd44be20e8078a25b42e402d512b844a190244ac895118220f240dc877103544a62708528a24f157c88d51258c0a18fa3e0c6990f81448e34c878e912f225c32948bf8eea1cec3c947bb8f7622fa890c4b10d95435e3bc842b0d02435a88fc2470ce11f063bc88c90f8243aa88ec2c51ee5446e273854490cb1c0438a85128f8321943c787c10dd622f43c4435d8f02091c1d286bb0f4a1c241ae511991962192875c7790af615e432590ea8f2b1ddc3ca511787de415a88ac6a50f2923263ba88c9119a1f043dd88bd10ce15ec2bc86470dda1e22889c11102f544463958512a0c71e0483142c989d213ac01642c5859201bc162510f8f020e8c829510d8f020e8c3d245498abe150e2a487070a85442e3578670a21310ec21c802ca20f1ddc3c488170f231ddc39c869f0f2117f62f185fca20b179435a83ef0e96183a881c43321b144062f285e904053f2e830878e91271f04449865290db1a2c7e5826b0572080a3dec7bd10d943fe340858321fb167c3bb90fd0f1222f43e08865119241ba87ec59f085a1a943bb86eb0dda1e3c83b8576a1f723044334435886e10d401650f987420d7283bd07710cd43de014817a8787024c1e18119005943d6347826aa1e70a2c16550f185661b22877c37d156143b686788cea1d71bc43c750e98bce17a401650e78f020b841b150e58e7616943c74839914620e2871c6c921c322fc460889ca1bf416c44d50dd89ce151a86dc67b219a1b2440988cb11354366348909ca1af23343dd886711921f0445e85830f121bb42bb50d58d32434e3bb8790a1a31e041ae50bf848e0a8a40bd0bf11911efe3df8816a18f1ddc86350cf916e2222866c22f05560a0282fd05f0ca5432e1ef85fca19303bc16550c7845e0e5415490c58f2e42f414050c38ca621ac45188968f1f1ddc3c7483790ca232c41b50c190ca42fe46588bc902b228c40a50bd902a228c46850bb81aa034c010806d028542e644c87c8a16f0b9438b8115065942d61dc83f2a1670134300828f04050c2e01e8219037a077a180c3010e020c2a858c10f021a1c5a857c2db06b942b63a78142815b1ac405a80ad0d1202241248670a1570b6419650a980760b64172812ea0af1d3482b50a78826123426e4fcfa14e3f3c1ff8fd69f3b42a47ce82171f5142a610982151f71429e200840b1f99429601d815d00f1181e2f286070ce1428e0de81dca1431cbc182509f809e0efc21983f09f97086c10c826a892b12547e584051fb9125620684091f85122e24a905507ee0fd424583b908cd4156208841308cd125624a9054a13b1e041208670a1371ad42198670a133013410e8078a12f042c09750958216057409750938a7214cc38b509182c206ca847c04f082e01e2846c11902f5422e2f2877f0e8a1c5a844c10b05fe04ba843d081015e1a44135508581da06ca841c4210eda1b843205081807202b23fec8bb0ff913462688078a0ff0e6483ec0bd035941ee120827104d60d8404280ef015d41e621080788acf1d042b38540a0ef1eec466507585b60c22839c7f1115e1f72838c74f0e2d41be3bb86a5085a1e3c3788576904b1efc412506d82ea0d5a835c2e10e2d41a63c082e106b92076460881ca0cf1ddc43288670f821eec45e88cd0f1219143c750658fb222e4422506385c20d7a830c653119a417e4608894a0bb1c7c19b875ca0b7232c46450598e561e2a82bc5e50d6e08043075055877e0fe2829c7490f49339e34b869b19cd18ee0368073059918e631c80770c75) (ReplayFast.packedGroup 6 0xd8293bc4c5086648d635a9234a4eb1cfc30752738e96182a8abc40d22ad49c616d835ea4df23243c9513f8d5244fa936c6110c1549ae05e86a9050549a63e387dca4cf19bc1375265885a02f43548482a4c706b4930c7f910dd497e03883d4a4bb10441ea525b87aa144292cc4e70a2541162919044a4af0f44287525585b60c12929c5dd0bae3f82928c6bd0ce1493e12090d0a49b0b6c38b5157a2ae12f2925c3970f2549263de88d30f25491e399871b2465491633e87210f11490e04680d4a4830904857523f849648f612682c8a477021c840523983b209aa91bc5850af548d61f784a2a467419c2bb86470c961e2440b878ea463209c424522fa0b615dc325878ea45b18441eb8608a4571adc304522987720fc2913c6b30e8a10542118608a44b1acc3a2860f0c12087c321522389ce143a910d0fb0aed487e1e6882f00b5487638e85eca437163c2335219909e22c290bc3350605485604580cca4271eec45952118e3a18543ad520f84820d82906c22b0c81223643b886890af10b42708887111a43ec42188570afe12140cb852aa4171644289520982ba04ba903c24721a1481678792039eb6148c7af5201811603528ffd0b1025d47f63948304a3f71fbc3dc51f98116033a8fbc4c50866128a8fac6810f1147ce38d91ef8d02160c8e690c10f11477607580d2a39b13842c191c5885615da8d5c2290c7946662168576a30f08d41ab517d845219028b9c8530a4d459607480d2a27f08bc44044a58cc6129289ec3b907e9436e30a8758a19b04cc09a90c78f6e1ee2862c2e9227942ee01891989f971ddc7e546538852194a844c777218941ee3c0907aa10f01248f7506f803a45ca836c2e5238914668b8851891970aac86d486d809a21b2056c0390159230601c908691771cf489f48b98d4e431a245c04f091522de2cf906e916b1dec83648af8bc64772454c7412399228e2f19186914301348be4899844e459244bc7772355224634e90cc911f012c85d488582ba422243fc085211917b62f085ec824300cc09045f98bc617e20e9c03503a5075601a81d483a300d40e843cd806e0f321e7c037079d028e01880a2814b00c4052409f8062027a050c0310141029e01880a68277010c09d4139808604e209ec043027904de0218136824b00cc09240bf808202fa061c0410185030602080c0818b010406241ed808a07b20f7c04503dd07ae02281ea83e701140f941278066049a0ebc03503ad07c602281f0824700cc09143e3808e0f8a1f0c04707c10f9602383e48f271ddc3c945fb8bc617ea43dc8c110fd1bde46586f6909f232c442484b9196213a416c8991059200644c88008fab22643ea47df91321f7a419c899109520c644c8832802b22bc00a482b915e20aa405c8af10151fc645787f08fcf22bc3f34827915e20c23fcc8270ff1215e43d88568fef21ec3fb48819146225a43cc8a3114121de45b88b490e722dc4404823904621e2431c82310e520be411882e909b208c44848359046218a414c823109920464118834901b21dc447480790ee2032401c87710051f3645d8828847722e411d47b791721eda3e5c8b9100d1bde45486f68477204411d405b8f9a016a3e2c7cb00b51f0e3e2805a8f731f0c02d40158f720052410c821104e47c646a879690cf233446088670afd44563bb911486af1dec1ab47898eea1e223cbc7770f2d15ee3bc857a8aff1de42bf45778ef215da2bcc7790af115f63bc857c8bdf17842f745f18bc217c22f9c5e10be5476602791d8a3af01248eb5141809245028cbc5e5232d472626391c8a29f08f48a750ad809642b2859c21b216541663be9058a16b013c85a50f5848243d2872c6a521c942be3c090aea147086485150958076425284bc03b212d420e11590828407013410143f5809e0fd21fcc04f07f10fce02783f287e3013c1f843f7809e0fda3d2c77f0f49414e3bf905283bb00f40ee43638f020d8a059c039016502be01c80ae838717a40e143c58bce0f12097c03b025d034602480d081ab012406a460f8bca183a0a1c04b0285034e02480d2819b012406640cf8092033a058c039016102d601c80b48c1b1794306460b8bca182a304c5e50c11078601e81e083bf00f40ef43d5807e0f521afc78106bd0d863c083608f171df43c551db8092476a8e9c77523a5468e34591a2a203013488047b78f6e00528f7c0cd011a47b60478670a3d747ac15882b3176947ae62382a917fd47a61fa85e707821c5a8f3ce2f1d8e060c78751e58cd20934125871723c713b4277802ca3c319a4333809521d1477e01480210879477634f85faa3b703ac24491d6a3b3121c1df83f2a3af023c06751d5848e0e8415151af8bca08048d751d38ef21dec64d51d18b52335a8a4c7410d5e17943179148a39f013c2a151c3868e470a8e6c347027e0cba8b9c025087645ca8e5c4e70a294636393918ca3931abc8e3c433095147168b880270222080c19951c3868a01e28e0cf951dd20bd47db51bf9dc639f423c8ee09e073c1c74084791e053df67b08f29032e3a9277fc01d003e05ea736ceff1efa060c73651bda0b621f28dbc03b007e46da8ddc5e5235d46e68ce89b8a36f15ac28851b5830636028d9c38111d546c67aa8edb0306391a8d7c62f0e7e465a8d6c1e3054e0a028d5c4e10b3615e2420c8a31081)) (q (ReplayFast.packedGroup 6 0x4e5e2cf8a92a72b4d9c9c78a9ca72718843ac539185e217ba9c7c37b0e5e2a229c6c7330e4e2a6a9c5c68d0b2a41629c4c3a3266d4e1e393938589ce41c284dc5e521354e0e1e385eca0d71e048355381919e21dc3ac537fa6fe19f454a537f866a1ce434f936306d60eac1bd8a8b21a62a2416d88d111061cbc1818a95038a17bc309861515324df63d98a9aa6f71cbc18153558cfe0cdc0e79354a6f3184c34b90f0a6ef08841615375a6ce2a729b9c74f06594dc61c88a8b26d709049b5536fa6a21d629b3c72b26cd4db63ad936990ee227a9b3c7b115321e9c54f87af15364d9c545936926c14dae1c59068a1e319ec87853698d321ccc9b1865d0ce61a3c5378a9505661884364889f113621cc82d85ef21a6073c1c590af15114d9e3d88a990f4e2a7c34c87af15361ccc1c890d311a221e49b086730d1e29bc54a82b30c421b229b2d2e521a54d8e54a87210e3a2a743d78a9aa6c316443c5535f87be43942d288d1108212029aec5a314a94d6e3bf874926350d4e46690fb119e1dd447388e909be139c5488a930e761694216857f02d248f45458353115a178454a523d8e2a4d0491e8360a6b31314898521791a2233c44188770bde1d6c0e29216a6af4d34468487b90f62272245c48b119d4d562f793510eb54d4e31085eca6a321ec459529f91064a7a9a7c6130bd94d3643c86c8a6971c1c3b950ab8e860d0c85552cd85ea074284fc3f507e2427c9664113822a044c38b53498106039484080af260203349a3c4330d7a4cba9a2c153025e1cbc85690a90e2d4d0e01180e703f6033299ec0e7036549d699e87b888e318f493a864288cb11c432d846888ab119422a8670a6830b9c1258360a67f17dc0f643e58bee07b41f28811101d4cf63e581eb04ea033299dc65d0cde11b2255c76d0699129625284aaa673011c0218f48a66f1acc3d2482f879a20bc3eb53358a422e0295ec0732579471e35c91c6a6671be43838512a6631954331846ca65f1a44942532d8f9607aa995c7710c811f6604087d8a1c719dc87153298e9a1adc100860aa64f196c337826aa64b1a3c22fc72d0f150cc6227845f0ce10ca6198870906514c8e11584230ee2190a990c4f10a021c5a08bc1170e2d4c7e35a874d0c154c7607e8122a6370b6438b5319837e077a17ec2fd025d4c5e24783f6a62b0484006809e861f0c641878716a6274afc09153118e9e1512987c0ff0306048a43ac7df10e94c3604280aea61702440bd530983de1f2c3fd530785ca00b2982c07d018512fe25f87dca607201c0f853018106039406752ff8e261c1419752d78442077a871d0e30f11486e88492cca2b71d0c195512f807e44ba88dd12d00b61fcc408813b00260f82245c8770eb502b635784c7086602b425486890946122c374822b25ae456c072908f02c2446c90d52fd8b36491a97ac72f0592145288dc4610bbd122e35784c7086602b4254868922364bda056d11b0d12131c35780ad0dd24bdc26386af0866129c34480ad09164bb618a8311232d02b62198689098e1abc97684a70916131c21986af25da129c371911b07da180c30280ac8fe3020406044bf8fe204da056c4c708661abc253804f06261e8c34492d7015a0ea43c0830d0ce20d6c126824b25fe00b416487170a1a046a056c4c708661abc253804f0d124b5c1508249048a19b401682e5015a13ac38b40ad898e1a2421986af054208f433685bd08da1cbc97a80ac897312e402b84bea5db1abc24e92ed06224be63a6860ea5db08ac3b684c70d1210cc97e511b88661a2426386af0bca446c3b6822b0c7e105c98084a2a237131c34486af0dd2179421992f925da1c142f28433093a03a488d52f98866129c25180e90522033404192f8a6031db411592fca5ff16f423352fd8b7a119c97dc41d0c7d4be62de846ca5ef03a4148918b210d4bd6037806d01de0d343b686e8a5e7478c2a252f18e721e4487688a2a5df1c542a252ed891612a288dc29122364ba423592eb81060332974c4112279446e113804f08664b5c1f3807902ae446a973c7390f224844972c877119d122e2de85b109154b8e0db81d0a5c309840ee4d6d9ada0bdc6e952df86ca0ddc1bc8a72a5bb0a4407482c2a5b7009484052d986fe0dac1bd8bb8a5af00fc01c846aa0e31e041709070a5ab090487352d38e020d8295dc2e125754b4607380d2a59f1ad40ff860ea59b1ad433852cb810a05ea964c08b02f54b1e07280b4a58b065c74f52c385c20cb2960c2e107460d7a95fc7d50fd14af603682caa5770e8495cc24706c54ade8bd813aa56344b495852b58e661e4a959c16906c14ac642f8558a55f479486852ad8e761e4a955c20106654aa61cb92a4a54f04440a1506da0da080c011817aa4d70e4c117926aa3fb0d0c8fe52a591a6231c3ca87930c8a1bac3c452a38e66205a950c72f0e2d1bce43787bd229a234c37950898d4e422294fc1c50bdd4a7635a874b07de182294dc4230c854a660e787250bdd4a5e3288356a52b0e7c3c946f3873a1e543c9864d0de60d5a949c39f251d4a4633e8788a51f1a9c3ca51fd85b247f2946c73511590e661cc823511694a2e16c834306054a2611e826ea50f08f41515285847a19c2941c6bb074a1e92940c42d0d52121293fc2ad076549f683b857aa4f7442433848178f12205c3c95279a3ca) (ReplayFast.packedGroup 6 0x4ff624e83f0a7f7080c01180cc83ab081c0db81d49063139c2b087270a29000e418912d00060f8283cc0f720f14fe61468203004603429fbc26b04e203bc0574dcf811643a26b2c0e905960a44146915a9ac7358c6e782f71ac94fd63628dbaa3370d0c9e64dd38e221bf41e38514998b184c6624dcd9b9a466c6e953f38dc618e29f8d12d0fd2048a975c0e525d54fae33487130bd21bf4137826b26a64faa9f7c5e925ad4fb62ca83d4a7d70c140ef4d6385e60bc46b14dcd842208346e64dd1806e00d46e8515f836e457a98ac7e526294fa6074829105954f9e1889286a7cb007402e80aea7c70bfc9e653e18d1e4f7e37e9360a7bb1c4437e8514a7b7020c068452f882a14ba9ecc06f00da0d329ebc07500ee0d329ccc5e527314f560aa81b2a7a7197c33384af094635f46bb84770a3e33346b785731af54f0e09c917ba2f61552886c51f22194e669cc93c327a318643108b06952f054c54b53cf84360cba9e6c5e926f94f2e38886fd0a1d4f2601080aea78f17ac6db53c5804204ba9e1c5e527832c4430a8b08a77f17a49dec22503bd4ed6270857891d720343e2452f8bca179c29783f491d323ac476807891cf239c474807888af115c9cdc41907a9458e382871322c54d4e01d9352a73317949cbcb0b1632184c589538f8bca2abc556861315554e362f2806300c218f2544cdc31a7a062c0c88d81151235829bfc16500f2089c111826ca6fb088c0ef53719b5a368c17a8d60a6cf37ec70585231af94d8e38886fd0a254d4e085808521d14a462f2923180ea01cc31e5149810602ba892c6990e66434a416c417105942e685c8554a21b102c23b83e1246212ea54cc83110bd2a5e084812e905b087c892453f905a217a29bc5370a7e1c5a549c0ef21012a460ef830b044a182a546c69104e12a260af909694df1c749a94a558ec61da438b44d78d12135c356c0ed08d91a5607392148c8b1c9c9d24353a6ea2a4c1a98a9926c61a5454f8a55072e1ab4548873b0b521e4c466837f14de1a2c12090fb0c8a13848f79233151a1604269837b15120b6c1b081690afe109c216846d151e02a405580cd23912a56270857e8d5b1ab4546914915251ab61a98a990c8a4a44547910d152e1ab454f9367153a2a5486788cf06fe1e449b88a6e952b4a44547864506a62a6435784cd0866128c1eb86ad153e443454b87b315361ccc4518615152945263568a9f06a62a649488a8f26ce2a7432293630d02160c3c488c310ee452454b937f220d45262739148a5231ab454f9367153a4a4454b873909ce4e5c9c688cf10ee4df2255c22b02c212aa948c4e70e9617943568a9f26ce2a7432293970abe15149c688cd0f764a442c0938f0f021c5c28982db05d24e62948d36325222a529c6c6a527364e343c75149a6c6452494e93a7153618442a687330eb1443621984c724691ab6322835315321ab43a3910ca7670b6c3c092a0a6ff0e5c52a4645a6ea4ecc54f85970f02191454893b505b64ee454b9145119e21dc39c937d86a62a649bf8a9524224df29ddc67d0c2a485a9dcc5e50e964a829dbc51508c2144a9daca8926ce0dec54e53b38c8a16cc54852a189ce4a82322c64514a94ec63a1832ca73f15fc3de88d321c9205e1b082cf1159191632293b08d2b0d4c3d58a988c8b1a549b38a9d0b2e0d4c54c9363152647bc54684d30f564d8c2cb8a9323de2a3434486450c22146c54f85b90e760e5c40b84330f26160423388d1078e220c9cf4695a7621a549b38a9d0a36165c1a98a9926c61e0454991ef151a1a2426986e90b7a1eac54f85b90d3e10cc54b846d0bca426c07790d9049a42029d8d367153a165c1a98a9926c61e049d88a8f0b6a2a4c54f84e123de1cec8d48a8d24662344344858111064d641bf83c70f662a545378a9b0cfa09042f6909b0c2a2a5a9d8c51b06a62a6423987ab0b7122ee2f188baa75f05540a153ada18215f21a9d367153a0d4c54f837f06f629bc54493ab84820e8c85753a98f1243048cc53898e8a4e22909c78924261d629d1c6b90b6a44329d0c74920d54e762fc875907ae15342a0539587ae12bc251535d8d72414a957c84f117911a646288790d8d0d4e549835326ce2a7433b9363255e1e242c18a8d086611a454b85e50d6a43641bf8a6e88d31a649b38a9d272a0d4c9b18677255e1e249ae8a912352233c43b88d111061cec2c18a8d098a10cc2c088e711d24e8c9d0850f08d213ac965923ca6bb4d9c54e8583151a131421985b1273a48d443e8a9720b64d72957d3950d32239c4748781117a416c8d48a9127521c5438393ab152e1e441c592aea7571a649b38a9d117a416c8d48a9127521c1c47488e709de0d4c46285b110f219dc1f7929d0c221b1c2579235259e44229d4c3530d3222f482d91a9152216c42af93a726ba2a5a9d3c3ef0e9615029aed35d22894e762d89367153a19dc9b185810b062a3421984c509ce157c91a850f152e0f1c9a78a94a3531cec8d44353a6ce2a74547939d09ce2a44872936306a54e6e8a290e5152e4e6c54853a58e8641aa9ced367153a19dc9ca8a8f272e4d8c9ce8a970e72451446888cf119a220c43b87bb0f1216049d193a10a1d4e8e9b1854d0ad62a6c30c8758a7434e843098a94a7430f1c9b1939f8bda2a529cec74d272a1794835539b8bca41c29ccc153025d))) (q (q (ReplayFast.packedGroup 6 0x450614f9141054953ee834866520a54da69b48758a9f303a416654f7911617f245fc3970b5222faa7ac3970b461e4aa79c4330d124724a03846ca9e30e5c2d18794a44346a4270859b24422332a77c0850165224e878889311352a662c98a98a53f188438e867526ae449415388d1253e09aaa76c22b082e190a8d6c6ab0dd246b48cb5239847e48e2a75c88310f217bc12986c8848b0b640ec8244a9d30804a658333065600a40ab8142a9cf08043a693290656184419a875aa9cb091c85754e385624d5aa70c08d06c1537e3109480848b09140fd81c2a9bb1ccc9ab83b129a1536e33e87210bdd520634e948089ab07640e144d189aa1342a6cc5a302ea160c93754d78b46161c0b790eaa9ab1a2c120826aa9a7506c9a054d18c42533e2459124a6af1a6433a91250c424d5a8a3c6b7265208043089146a99b090483454cba0ae4ca4a64c41707e144ee158913aa8e31a9c2d580bd28e21e5aa63c2e106c14b5e3488a8d25ae09baa0dc023004e05ea9b6d36d0d9145ae26c916aa19b010c86648878bc6221a90dc5e52435000e0218002a4f31e0493c50c58e2a4312830c77720c14976273925c8a7f101c29f4803841e200a423c0e1108d0ff61fe941a8f8b08343e253eb8cae4faa9aac72526a9215e2d08856a3cb1e048f251e9809e47a2329c6790ca5528620594a0a93f103ca4f54818cee520225fc197097d20be106882e8b5f02042d7534582124d129afc6a526bd232e34e88ca9057103c4155495829a52528b0c04b22c1504606e9410a82b1044a0a53f981d24fe299fc20d267d4b3610792cca65708ac99552538b8e494a908c735242152de07794b6a98b089497d449189224772a45c41929150066095801885f3088c17c542f82a650ba403c225100d4b8e10392e294df19d453748bb8d4222ea967c74d259d4c1606c9304a987088497048af8e7222ba451c7391145228610d88a0910b00ec4424a8b86a62a2a1f0c0e507c1501e0419406a7b703949ed53378e8a4cda914c4112451476620991d8a16b104485a50a3807a428a830c5e320c21e42a60c3a320d1523616f948ca97f0ae494452658b424992a5ec59f0af552ee83b8796a97302f4354839f0b561e5c468881510820a1c3288484a26b415c1009134a2a7089c8a954b78442098416645578452190a2a9c55300b2155aa5ac40b01c61ee288dc0f101692a66346878a87c3020c98086bd019904ee28f813b1532155209dc51f08ee0f82001d11b0006000409d54b380ee01c416554b18086052c3e341d3841a17ac0db81d2a95f01dc03886bd295b1abc16551ed84920a6c8f654ab8d5e1ba4a54c65b0951529e2b18542a94b1af425354a381fe053c0c38122a94311ec25d549f842e52760a887c6a9371a2c374482b82a251321e6c03710561f1c00583cca93303bca355497a0ca12eaa4ac2f5024d524e9128638a92303ac0685079845241e2048c093012219c2a47c09308794bd607892f4a91b0b74016548b88b20f52a44c6af08661a24338525da666144492e854688971a042158583089545860aa9160a90f1014220853f8a7e0f32926c7812499521616e82df2211520e0749086a9030ac4364547f8bce179438887050a82339620983f299b333645c28b790b322e4266ccce519b2168467e4ce58b4e1674672547d82b606ca25fd40f020212faa3dc69d050551e62f1869711251cb6857872d28ef19743c55467a8ce119aa3ac74f0a8d51c6a3881aca69f19d49a7547381ce47e2a38c7f711a551be380832ca8db03b4a35c085210151a6760904708f24102a33c69121021192a32c6ab0c114c760a3931ca8c74ee409750ada15a045438b54618a76050a423d42308ee211aa2fc6f90a290f9606780cd08e609d41f2545d85ca046aa2dc3f128260fd208bc119022d5166223819128af01f4a2b482f84fa20baa2bc0d90141515612f8670a87b11dca1e45ad8ae616b209dc7f30275514e0db81eaa8a311cc1f8544f882a01e2a08c081282151363ab855ca897104c24783f0a5eb116c057482f8bee07c23b3c7670ec2044a139c443105e50fa134c2690cba09ca00cc021003e006401392f48a7f14fc2aa517ba2f604eaa24c183284d511e20b83f4a88b1184057544381da02baa20c0ed210121d637c8319060916be06e847b0ae6030443a85aea87f038422180a0a84f01fc05045b78e8e16dca0148479092211c41387d1284e50f61ff83e0a87701f406c80c0a873044c0a15437863a0c9438b5435882a0fc2a19c441079950c604180e5015d50be0848142a85b0c541868716a8570894847496392c6257c03c542984560d32a13c0110141230604288c0a84b006400f8078802f005c00e8078a8470ffc23b84baa62b1f4498a401380260034224882f014150861dd83d4910f22ac44385fca83f04bc39390b0a83b1d0439f83f4a837011c1db921ea83318ec11e92bc85f30be40ef5417845618faa0ac3b925d20fc4a09c6b50c15021e04380890ce1504623c80c0a81f065c3f853f180664fc2a06c033029e102c9f8540b82b24a9aa04ca5d14c2167c536540781ca4202a02c03901da01e2244c489092619c2a01c6b90f49500624b849f0ce10a2614482930ce1201e20e8642900706dc403880303a20aa40f547c5808a100c2fb87c5100e07ba08ac535022a050a9ffc02501a1) (ReplayFast.packedGroup 6 0x4482b31c7410ee559761e3850ea1c31bc43ad4c9da57e4c725e4d0e12b552b06b2e8c9d0b222b041be9059179159861cb965f8b564452b2ec3811581596e0b78f8eacb316149105657866e1c7c3ad56558d4a4882b29c6992441594639d9122ac9f1d0c3b9564d8f764912b25c59b23dd5926399878e83830704197417f89ce05fab23c3971591457e103915ea95b03a4a4194ad01a5591620d803f009203a48a9564382b6425ab20c68909a61ba2b1fce4903223b72b1ec433098e119ab1dc0b329de09341b056398da2021a09dc401027558de34d90e2ac6b16748f75251848e4942ae1c7bd2b8558ce270859923314606a6d9181248957be358823d057257bc13756318a42148c2bf864b0bf158be1b48367150d58b628884e907a958ae07e93f0ac5310ac440511f8f02447aaa7c36b2a9d538e1ca94e2a9430374a5045af833e16baae7c5b12bf54cae39c95ce85f3108c99541bf837e0be2847d08f00f201242525275808a49d29ddc7212775485e38e921687cb08341f250598d1e41629a8d3512421589e7f18ee90322395aad7c7452b5d588e03a9622ac4b186430a8c6eac4701b426e5621973e18645d1559f8b62567a890c6792241587e1b4836b164558768c08788ac371844aa3561986d20d94559561787720f5294bc81d21f64a5ab0ac7e72639584e35784a6ac231a64363560f8d0219f456853838dd2119c3089382a4f71abc93d53c382964f0a25ac4b509015816397850f0a260f4cb02560d8a26145c2b483d4a52f4a5c2bf560b8ef61a9c11a8880900b20d4402560994de4e4c1e3854d0a1d581e7df81951c954e4e38e9392a50b1df494254eb8e3a53aab02c12d00f145362d48cfa903f453446a881f0f7a13842cd87970c9615fab01c5450e9642d2b00d0b50a2957fe33782a0abfb186445d55fb89ce57e62af93a6abef05c4a8dc5852a3557d6352859f0f2d57ce11e82a0abe30db460755efa8620a8212dc25b04c619c293bc5b124ed57b630c88a2abd702f494052858d7a4a1243dc62110f553ae31094eaabd319dc3c455e7844e4292a7bc03f007211ba916c4290d8e48b42404855a9ee21529b7c62126de29baaf2c6190bf1578e3999122abc3225caefd0772351577634c91a8abb7428c1975443810a510aaecc39f21a55636216958ca2e745cc46755d78cca09baaeac6a50b561e3aae9c615115d5746345826eab9f1a7c2fe55cd8cea22029fcc21b27f1572e10d82c6a60f0b8c98355c98e665712ae3c03d00760c22ae2c3952b75570e46391f4a4d70aa493555c185ae0b543db87fb03a156fe35784c70dd156f62cd9249112d56ee35390d2ab43131cad095b4ab7305b47ac511f8d62447aadbc21b058553ce26394f2ab6b1a24263954aa3f747ec09c55b3831e38f25fdcbf30c2a2feaad8d1a108dd56be3598608a50b1a3c9f09284ab5b0ac4a8653698d2e186439a9368ab570ac434e86caab531d1c2a055a781ce421aad2c38d168d568e2f186a1085a2202946c5e3251947963a791e4ab43501c253559f898a177aacec6110e531d0c39483430ee54d2e37f934aab3710343e3559983063952acbc40d0975565639f8608ab271c043848772ab23065c761558f901607baac6c6a91101562e026804f0c1d4cb60dd932d296954ae34b952aab1301dc10155878e8e16cc941558582d24aeaac1d16709755606aa98a9aaaff06f4101557d8d2e186439a85fa86bb0d741a9557baaf617542e88fdaaaf7412c2ee8fe2836305a40d85579875e3efaabbc0ff024155d630c87350eb555ce0b48ef185c23bc2ab8c619290153ee1d194faaadf0904a60556d9176213c364528b8e524a2aab5c67f0bd9059e2b28166a6d34da487855698d3649b2ab3c74d04020cbaab2d32929da415aab1c07500e6190a936c4b10d8d21ee537887b0d8d0a0640a887905021b240f1926caac3078c19a832a89ab0b7426a555f8d661d14305555d8d7254a242bc3df10ae22eaaadc5b5280555667f38ea9034a3cb226ac23f09a9468632d91a0aa5310cca945557aa2a0f1c2325555807a00e413455538d760e9c829555182da05d4581554f86d20d9c5425549804a5522aa6c4c52a9710cc236554980520602aa3c74b232d55169ec9090aa8702f42d081acaa833e9c7aa819b1e3554fe11382c2aa7b3c9c0d28ea2887b111c26143bb877610f2a9dcba305622d12a9ccea51e5206947f155379f6e3c740d28e9caa6b3b1c77481a51cf954ce72b8e15034a38baa98c37916a554be12082db06c154b6216857ea2431a6c890552b8c321b22a94c4c50951549e1be8b34aa4b091c873552386fa2fb2a90c6b9221d547e6998d250c2a34b27b8c6211a5d3bc61d183630cca443a72fcef11ee2060c72f446388a6118c33852b9874a4ae2a8ed2bd2a01546e215857caa3345a4a5a55178482531a9fbd3f7010a09c2a8ac6750c4229bc43d86c8aa2703bc05a55118caa198c233550fa1f22edaa3bd47706c131266248fa4aa1b1a74364550b8e7e182a87bc02521ed54267aa81891c8d541e02d88290975541603880750365312676d81871ea92ede6248bb718013dd677b8f7503063992a7cc22129f14a6633a861326f221ec94c484f909e226aa81c1590285540607981b298930acc1548c48a5571d3495554ff8126021423654fd81ee0b325dbc2b1176d)) (q (ReplayFast.packedGroup 6 0x17541d88dac9a47087c880481ba7be206c2f287af0c7133fe2f2807100de18f240dd3df19ce29142f48cff2d6a348c2f286390ed61c4437e850f0bca18e43b5875122c61c1433387110e26195c2f386fd007e10741ea85130c7a081410f832f021243a440d8bb71a9e020c065942f08da171ca3f481b9bc637740a8956d0aba218440d837b067955b62f2840b080237846ef9299898a42d2691c7130bca1bf46948d3118064a641818c8499ff4f7c67385e50c721dac38886690cae1bf4287841d0c7a08941354ce98bca179cb504ce78bca4f7c31c8611148a197c33387110dfa0a9c11491ab2d9201c42108417083a108c16684a727c2143c38885e50b0216f42b38ced1a4634a46748ce719fe19dcab64cedad9634c467687212c6d5b2e33a86970d92227c44e90cf0f76491467a88bb1a194f7eb65865727bd5b2e63f87b4ad9303a416596c78e0a1c4c148828d0655561608491e0a7eb36b41d88da8a7d71c1438885cb0bb615029b0c22103b9328e6e593f51b5131fe38286fd2d8d0a8e19082a29803195c37e9360948b1c1432b86fd2b0a328c6008c7f2d9629149f5877326c14fae32b86fd2d92495427f878a948b5b34b658c0118fe56146518a450bca17a4b5a82252a5e18f487c94b327d55b36b658c0118fe1c4c37e8302ad97300463f86570dfa0d0c9b0d3610f693006b65837718015b2e9f0837b1a6d5b262b587b4ad8f15ac3b9567da1464bfab24c7110dfa565620d8512ab0b0d9c1b58c0127c234da6e7c1111b9d353e32f866903ea0a82265c65f0cce01d4265814307ce129a54fc5e50cbe199c54f863f0c7201c42108417242a129c5758d4f017a29b26a7c6e31a9d53de21096b6a417139c2af872b2415533e5908b0f0c2a2c5aa54cb171642186458e54718d624752079c0f32a7d513eb6588cca8574514876932aa7671d3c9d9535f8caa52a29a6c385071223a297ec4e125f911a6340871b0c3211a48fa52138e36484a899c6af009e01242199132a5a710a49af50db8e6a436a960c6a52c914a0e35987452b1549967e884791fb148de7f385f71fa5452e38d86770d321ccc8a583ab075a4db28a5c71b0cee1a643999125299e23441d8934c8c5f18bcaca5135807a50aa726ce4f216a393283fc22f229534d6025804f0a9534ce26284649a571a449ac4d13885e15fa682c39f28e133be05780b50d16021a243c413214e13742438670993f013ca274c7b8cde1974a7b4bfd8866116c1dc84a697431a3c3c54b1985c2080495d92ab226a0cac119c157254d06c65d08c7b036234cc2c88232836306c458c4ba196322ff469981b183622e8468994d70f7a327a5fec591163241641c18bfc993f344c5d081b10b46234c1cb96c8988b10ac91b42858866131425341b19a6a5b1c64f83a3036109fe142864d04fd28e60ec96ae90df0e3c2d0907e903f1cec40f46a9844e0b1a143c68f04824b4c3c542378b0647d2119cb19264a0df45fe41b18e921e3451c955b250659f4677886b10de341440a884111161fe4ac28c9f05c24b040f190cb1a56080499b8c450b2e1aa45d08d13017a0e4c932828525020a1c15782ad07fe0f6c1168237046643340d88362a58359f43a482e10a324b02b3ec7492ab61e342d995532d8e327c5d0967d1de15b2e87d94bcad931e543c98791222a1a9c39d8d2b19de311488b8d04a52f088416343578b36138440f929706ae23343268796a5074a0c64f96c79a6a56163d3836b1a654a0e69a955b250656140b496c7174259f66228cef072602f49008ebb0b42344aac2cef12d8e2e84b3e8d12a5074a0cac296c78b2e16ccaad8d051a2633bca96c4e12a595b163c890ed115d5b0e39d85a90f2d432e39e90caad831ce43cb56bf83fe4be2b5ec8cf2b895aee2d0857aab9b1784ae656b981d20b2a449c67b11255ade2f2863ead6b08940ee53858e564e12865c6a1219552f621694bca49302140165187a49215ea410c6a7072a1e5a1cdc6f50de20e6c4109186ad670e742d58796ac3f587c564838119515ac6397803d00760c1ab57d0a30c1e59c43055309836e4c2497156ad86d229aab55c615117556c634895b0ad5313840ba857ead4f16ccaa94399ad460e62b52c5b52aa55a8e37a857ea0ff05d4216907f0fea43ec40e857f0dea461a936c69b24d95a8620b83f2ad3f1a8c2fc513f8bc244faa5fc68b297d5a760719506a73b1cd49ce569b8cde119ab4ccfe125a23b02b4bc3d72d2b185445155d98d4e5762936c62124d95a4e2eb85db1fb548be88c922ea27f19fc89f43eb87d6128a8d6c4cd23595a463488466a5cb1cccaf192e527255a3e1eb94b8ad1b0e54947568b8e762bd2b44c36b15895a1e0be930d048209bab42c0ef26194a963de92a4ad0708d4ac656818e764222b3fc59f22292066400881890ab21542954b9d8c262e72b3ec16f163159ee34c8794acf3184c45d48578e7a215ab3bc1690afd2f265e491f4aceb52cc07b84dcace716748e65561918621dc462888b0e6a1c6438086f90bf655843ad5671882e0894321566f8d12447a909c7350cee186490952af8cee55f49578788acdb039c06656558d4a167c3c754bb8b3652ec44b5543885a5952693c3932a85122e399848b2bc523ae30c86131a4d18b6475862cacd71ae425156698d3216a439d878eaccf10541fa56658562) (q (ReplayFast.packedGroup 6 0x358469e81910b7a370a265c8590a06142443d8c7f0996370c66a9353032a34f266acdbb1b7e02dc32f86670096013c9f78d73094e45e46dc44cb8a12199c32b85e702b6132c1ea908508d9132e0ad84ca98ff14242f3841907aa116c2e38e0d032a351a43dc8590a1221ec6e185dd0b2e199c28480b70cbe179425490b51956140c38885970e0a179485a8541021600fc32b85e71b8638246fc815b0a3e425c6678cd113de43a4a7f83d5083a384430a8cd5068631fa43dc87b1dfe4d4a43dc5970b02216428186570bca179c66d84af08320f54aa684d3216a51fc2ee8dbf1b7211fc28f8ccd199e334466985870cea1a5c66b887b0f5e335266dc5970cce160442c8503016e197c32b85e5095211b485a8cab17b71c442cb87050bca216485a854117b532ae23d847f1be92f6e2f28cab195a337466d858919c64f843d387af0f622f6c0798ce119be0acc34f9514995716142c38cab196a166c3d380f290b321642ed8db6a7bb10546ee4859a7ba4f2a09ec55510b21fbc09e53ef8e0a1c44025804f0a8d4fae08490e8a7bf0bac54b4de38092378a9eec5d51b6d49262f485e7007249229e4c21b22030a34880536180fe037c04f53518522485297fc22701ee1b9c16652fb81da424296cc0e721211dc6115877129ed49e607087c29033011410687c2867b0cf440c81d0860b1c4c37e830527dd46d611486e30c79469e10581ea8547197c33482a31a45466e30a86130361458eb5889b89be701cc0d94def81ce51f26f3cd73032e35326f1c03b0bd2179c045810b00590c0e38985e90dfa5ac41818305298656122fbc5f71b71115e2f384568bef36942fb8dca9adb089ca7e4d2998e2372a676d209153f163c9e4481b884608a4b5b438d8bd24d820a9c6670cae179c9f6846d07a903ce07987b1103503ce334871301e60e345288a9f1a520e3452880f30072054c676881b0cbe1c4c32b85e90dfa35b419f8341061245aca6186e89adb4f346b68c849a53378c1c680f302a61c442f286fd045618fc6a084230a2a29446944de382a61db41c68153068632148cd8ced1ada0e340a98343190a294407993530cd21c4c1b0836519510e36079838d0702246c694c6690e262a7e9a983612c3d0e360a9838d1a522a7c6a0c5e504564bea694c38d01e6054c38885e70dfa2a7c20e8771194f4edc1ea438d871a2a7e0798ced1036197c38986570bd21bf41bd8381156a0c24a6186e90bba372a1c6c153071a1dc49ee438d82a608ac69440f3871a054c0798df3153e071419a8ced0bca0dac6a08ac11bce329a694c7110bca1bf49ef863e871b17a40a980f31be634a419f8a9f03ba206ca5f8ced0bca32a4627838d1bde53146f14def875237ba6f1c0f30bd2054c694833f153e077440d86570cd209bc1a08a511bc60bfc38886fd27bd2a7e0798e0b153e0dac1bf8bce9c1719a432b82709a53054c3348657279a09c46944df381e637cc07981530cae19a48cd827102a60d0c96c8c029be709441bf8a9e9bcf4d44a6d43fda346261a079d0f902a633b440d85e507fa09446f3807101e61db4a0b40f38cbe195c6e580f301ea1ba26f3c2512a7e379a6f4cd3d1b5209546d14de7a12234f46f2c2571b510ff66f281530cd2195c6f38a8707fa09ba6f3cced1b96206c3348657150e1b8c1374de582a619a432b838106f2300c642827104de0bfc1fe8d611ba3063c69e43fd82c254020a9c3fd02a64fd26b1c21f0405054e0a98c790dfa1c4c1818a971ac62ad41c08c849a9f46d46b04d29a5b22a7e601836719510ff61fe8c7902aa5402416c2a10751132e03881b287fb054c40d865f0cce179426592ff0bb617742e585d50f66087c416863f27d6128c20e8cd91ba2382c6f28e051c1a37a46f98dfb02a2084c22080e307f9132e40d87b30e261c14197815510364bfc0d9807100de5ada0a9cced1036054c9f793bf2ad9054e694803d22c633b440d87050e2617a437e83051bce0a9c63c822102a604240ee8de321d20ae416091010656353c1d4927928fa022c2658a9f234d4f1e21696ba953f372c1c08a9ea34f313c5d591a719e9379e6948ced1036379c11293c727e9379e6f583b11bcd55b697f8dcaa7bf108c28a53c7a5fe5414b5b52ff8cbe195c2ee86e8a2ab116c1ea4df18e221bf428b4de38bd200f4110915503b937762f285e70a620fd26a7cc790e261bf49f7942f060934c651b8615149133b66948d3119d935061c08b0e9a6317941c094ce9a531ecc40d4ced903634a42f28d310c2a1ecc69c4c798e0a1c4c2f285e9065a228497f4c71a78e368a2fdc73d0bf53006b0e85ec948b37d46f884431a81206e40d8c01068629142f28c710f5e33b43098c7899db1ebc1a185e519da31e663c837b1a6133b68cd8c710ede1ebc33a83430cd2195c34b8ced1bba4de436482a71a9d37763d787050e221bf444f8de310e6433c64285f90e4a1cf42f68d0d078e20c428785bd152e1512676c6970dfa1c14638876f0f5e19d41a1865f0cce1c442f283d71bba1b2444f88731bc6321439285ed078e143c2c085d10b7a15042518cec9bc722743dd889f10e61c4437e8721248a17b42c0965c9bbb466c3d783430cd2195c15382b31a9f353c1bd826b1789353e8cd86690cae09ac6014ce781ca01e2638c34318e21ebc1bd8d289037339c40d85d51b52) (ReplayFast.packedGroup 6 0x377c6eb82a104f62a3a2b8c0b70cbe199c2b884a71bfa17943ec45718cbe199c2f285c484a7000c05b88590cbe199c2f283d704a615c42e485d9094e381c3eccae30fb22b822ecc7110dfa115c2ec8bd982b6226607a81b28bb3176428947db828e58aa2e4c3d7083a1f6c06c80db0b92132c4178d3e8b93179c20e83d5016e197c33384a71a86118443d88fb280a08a410f85c91bc209ec6ec47db87ae02dc44c8bd90fb601f466747db816e0f5c5ec88990bce10741ea843f01861f6c3e880a1199f17742e4c5e7083a0f5432f86670cd2129c6a1846111f621ec54785c928092f6620e8cda9133107413a8d230bba376413d8cdb1bc120be2f2882e8f9f1004a4e45718bca179c6dd841908ae132c1ea8d3d087e00c403e80d901421f4c3e79169018609d42b88d231b4a09ec6d4882f8dca46aa2b8c7e70082372c20184bd1b7e140c6b0931d1ae615c46d6814d042e1f1a2b8c3171b4a09f41898db2897b100c40580410e221bf42a6949f0a2636b49f18da3042252c46b98313062e36cc4178da484a70f5c00180b70cbe199c25784a704a612f442c8dc309f60f5c2f38ae1113215c4308841d27da23e66008ae8913336fc1eb87050e2235cc2a3852315b915c62f28ae315c21c1437e8dcb0bee185457383170ee512f6129866707ae197c05b84af094e000c2ea85cb097a15c42af8adc8ae32b7c706859d14b912f670683d70e0a1c4470485410a3e2b72129c3d707fe000c42c857104a612f2419c7110bce1bf4aca83d484a7160433383d70cbe02dc25784a710b2195c2f285e715c22b8c129846d07aa2b2c20e84471a921f66309861515ca1ecc573425390b2160433383d70cbe02dc25784a707fe037402080ed0fb22b7c419887b11f60f4ca028205087e23e42f28ae315c21c4437e84bb10921f1c1298d5f0a2605342b58d8d15ce350430a8da084a7140c1298d9490672b2c05a858327c22ba2129c0ed007e10fc1e984bb280a212410287ff0f8e52c40a88d6f1b1a2a5c9f1889921320bac6c28d8b1b0e094c97147d98cce0f5c32f80b7094e23ec2c087110dfa4d4c30bc5db0a2512f6333865f016e12bc25380dd008217942f38d810fb233746b98ae115c623ec9a992491ac203ec0a38bd908360f5421f931d27e21fa410286171066372c25e86c10c792f662c093628fb3037469e807d088e560c05045c9843e0a822b8c66707ae197c05b84af094e15c4223843f0b92179c1ea807500e22ba49f080b5036634f22e4c58315bd15c6333816907ae197c05b84af094e0ffc06e86690e2612ec422916928220d8455c817515bd0fee076947c8007216400183fb1b0215c40c68dc28b5b037405b865f0cce179485a92e908e612a425d853b108a379c3ec45718a1206146b043fb800616b442c85d5016e00fc2f285c9216a2f6403183fb0832106cb2491e101f604242e58d77199e36446c98d9d08f215c2667ccd1031638246678d7a99a334ec6a28ccf832e4f0a5edc14b0a4642e25ecc6570cce179c1ea85dd08d921ee01f87110bce01d4039805f00da058c43d83d48b93199c32f80b717b2129c2e484ac97b3199c32b85e708220f54262846c8b5b02dc42c865f0cce179426585ad0b8b42d497485b1095116b600185ad0b7e17145ec487bac0a21ea5ecc0ed0e221bf4a3e851290f71c4437e83d30a26056ca12812e9047208c65a85871959208e2c2858919c516b633388590996197c05b84a710f61c143888cdf1ace140c28485410ae22f6421f8d6919a621642f383d5083a067ca0887dd0fc2217441185ad17b638222d6c5e50a3e16b46678cd10aa618547084d6997b637e25ecc7110e0a1504333865f016e129c5ec8df51bee35ac83294a097b32f64669cdff1c02147c2b98ccc97b3067c6b445718e221c142a086670cbe02dc25385e51b2a36446c98d970a3e03746678cd1199a16142c38571221a528466b8011108a4f843d387b122d22f640798cd3018619fc1178699231241826b3c85919be132c43d85e70baa4d8c20d83d5087e359c6af81931b2d359e0cf8d671bf238046b4c0dd28221f8441494229acf067c0c38d691ace03741ff94972821337e66f8d9c9ad70374a07942f27a5337e0c2818d1ad61424706487b8996152e2f28473216a172c65544cb8bce10648aa4003816e216432f86670bca132c001887b1af2021497a84a9216a32ac3828d7919ba1c442f288590cbe199c05b808525ea12a485a854b19be03b4a3693e11b6e35dc0b181b29b6f197c33380b70952333466b85871c1a35ec0d28b709af3216433387110cae179c37e85d52c920f5428985d908d932ae6558e0508f237ea600c7210cfa30026bbd3671af2147c2908d769af337dc2928d7899c30554953487b899621646b0887b1ba2337e2f3808508c2497ca22487b90f6358266ec04b0222492266ac5e70832115c1ea8dc308b63352001c4cb10b21c4437e800308ae17062e0851299ab064469e40038996000c38886fd0b8a335266dc5e5236933562df85128007132c42c8d61000613ec43dc1931b85000e2658d61016e216432f86670e22179c37e8003094e10441ea93b71ba1000e6dd8dbf0816132c6b0814f19aa037442c87050e22179485a8db908f221ec92481110a8e35cc2918ccf19a231fc6e58617000531fe38885e70dfa1074653487b8996))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c8af40a78bce003c20e83d5009200fc33386570bd2140c2848dbf014e36ec236840b01ca020c0168109025204ac6b9912f277e052c102821f0452368c6d28da9006a06dc0719274814f179c00785091b86378c6c085031b7e10741ea843f0bca132c3708153210620bc69e863d1b7236b46d482a303160814023840102a2135a007c04902421064075800f014e579c2658d3d08ae370c6f18d810316140c6df85e502a6003c9e485f71b961c1437e8dad0ee61d5c58940a782ca048400786e71b96115c38887130dfa35842898cd52c8a4dc4183938e801f106407584cb08ae05946d187110dfa37a40538d610a26335400740a7899634f46d480df0cd2195c0b2826d1bd2372c2f281530bce10641ea843f08ae370c0758da3042200fc2818de3014e36046d6818b00fe057405090990fa636942fb880b036e07b45f482750ae612446e341219b9605946d18211006a012401f8dbb081a04842818dbf024636a465185ad01c607443ff94b11ae6042487480831bd20c5c6d293df25c5074607188490a12370c261843f088e50c469e4123824236ec024803f0bd2179c09180e11a7a020c016810918f2048402485e70bd200fc6dd812301c234f4041802d021235cc2818dbf02ca368c9e48da5036e03a46e5840d044e42942088db90a460f92091c1651b464f246d281b701d204842818dbf1bc6372c6dd840d042200d4024803f0bd2179c0918d3d010600b40848d73029649d2091cda5008a140c6df8dcb1b7610346d18211006a048c896885f03a220ac6d641d19b96368c6d28035024606dc11390a508221f146dc41238a0636fc0a88dad044e429420885f707a636042f285091b86111c0c58ad28243372c6dd840d1ac2048469e80e1024607440a6814f1b5a59146df41d182ca368c9e48da5036e01146e58211006a1f0c3f281d1261e36020e8d3c91b4a03a40459274824736ec0908d3d01c235846e5840d02ca368c1088049007e197c334865719461ba46f4826d12fe048c6e78d73031e1f6a091cd3d1a9e2a02090cd61009200fc32f86570bd2179c0728083005a03ec090814d028e053c6d68d731b7e373c20d96451b020f546d48ca30dd214bc09141218092179c2f4803f010600b407d80e51ac236ec6e581651b46084438886fd060a038c6d493c91b4a06dc9758275052211846e78d810a5e152c09087e30fd21f2c400933f03a236e412884111bba4edc963454b9ac20bdc6d1452f830e51146e14461a7921c143898332860b50c46e581651b46084401a8dbb081a0c143e388490f861f9402485e70bd200fc041802d01f6358421f846126c604949b896451946130a182c7110bce1bf402380431b7235cc2088ddd194d05966e58049007e197c33386570bca17a42f3852f1b7610340b28dad042e15646e185711ac20c144198033029a36a465186e908da038c0728083005a03ec2d68dbf0a961d440c993f11466466c513454b883636ec6d480e31946372c206803f0bca152c2b0856f25d201e46dc8219008e17dc31645ad9b5a372c38286fd0a9a1d5c3b9854a8ae315646e181651b5a372c2978dbb0e0a199c32b85e90dfa140c6df87730eae152ca618d3d08da06542238ad68ab3372c0b28dad0a5e1c1437e84fb1b7e1dcc3ab854b0a120c122a5c65f0cae328c37481b082cb372c2978dbb0bd2088c9e693e303ba0bac6b081651b7e053c9b1854b08c250c22a5c03304a2103433486571a7a09bc070818f262a20648808da482cb012401f86670cae179c20d84fb02ca0f54673846c8a5f012401f87110bce106422b80eb07aa14bc11193cd00f20594b02452f899634f42978251071a3792297cdad042e17940a98db90806011c2f3841907aa10fc2658d3d014e140c6b0830519aa05346d484d781be42ea053c5e708320f5421f84cb1a7a115c6e187110dfa36fc2898de31b02062c03f80a50fa62174415400f8a0635842f383d5087e34f401f84d70fd21f5440080a7014a037c0078da9259a59146d644d79ac2012433486570bca4c74a4a8d731b5a37740ac937f213217dc53f44bd8996106441782a31a7a36a406f85e707aa10fc28187711ac236b466a814d014e1f4c3f3812705d64efc9b842a38bd20944b5a8de8824710fc6dd8dcb081a179407184c310921f9c091931d028a05346b980791b5a377410e85f71621094e1ea86670cae03d43564153891e42d2001c8590006054c12988590bba152a150ce0708f237f2129c5e508e642d438287110bce36e423c847f1b76371c20c845709960f5469e843f00620364a2b87d310ba094c2818dbf08020a846b985470a4652c40a58af1040a156430f87512d6e372a150c80b1a7a03640188041016e12f46e5882f054636a46d2827b041207ac3e781b71b5a4f8c6d142538e221bf42e041538006216412981531b720a842f3841107aa10fc2f292e9216a013c05b865f0cce1c4437e8dbb095214bc29d8dbf1ae6102c26b93b726a616b46c044d7887e199c32b8d3d08da515c28487d32c2a3582150c5e7054236e20a9c5dd02a50a8620c83d50bca4a620a9c0b710b2197c33385e50b8a02dc32f8667094e2b84333865f016e129c2f388590ae210741ea82a102a6163c43d415390b210742f2863d11f6179c1ea86110cce44bca0284d702a6160447c42a1816e197c3348229043e) (ReplayFast.packedGroup 6 0x171638e85e1005e1ccc3e7854d0abe1bdc45888bd27261d744f1833523461ec44b489e90cfe1e241c285810b8a268237bc9d9005e1ddc82d884b13b6026c27091290f26451437b81310716278416792aa8f9f1c7401d803f0a2216042c889db13d24bf433e878913b243f446284e713ae222c28a95cf0b621be44f096970a811eb6397872b13691b6695d82e1222e08043a685188a9328543108a12805f152401789eb07fb00ec01c803f039f163c28881818bae1192017c5490db22924516806900d60ff43218a430f5a00e401e81810f9e261c0e7802f1cb91f3e2a483fd148601a436c806b0f9e190c52487ad03024ca451b86970fb228b438e8679007200f411e868f04da0a9c19b936c830301a436c806b07fa190c3ec8549149228b438e8a430f5a1f4445990fb0a92287c21581810b0a24623ecc5490db2292439a9329146d1f3e2a48a1f0f9e15241fe8a430db22924526871b0f5a019c032806900d610ac2c18237118622f443b91190fa21bc400b85768fa326e4397803b007e1d643ad854d066a145438a91628f9f15243e2c37b14991eb6033806500d201ac3108a2e87fb15241fe87b114990606034806700ca01ac00b85490af605a495d818113a50ff62a483fd0b8226e21fec549070a0ff23b8c5e122d91b662a491b70b222464526838723711b5e7728e5303063d7a356c19f032e3caa316cea703363a122a4c5490b7a554a2ecc2f71f2515262a495528b8b00ec01f872f2d6216b638a85168a9300ec01f85c30a210f2e1b5961886df1be43838516839b3d649628f1e83933b9cacc8f60830305c448c411f93f2166c509409b93b2166c4ed4099813227d42d289f0813302642cd859913e50266507859f13d900be04e8918802f152403c803b007200bc01e803f0b2e554c00b94250b5a060430b836f0b46168446d89f3222e20c42af84e70c3e14542c7872f13d605ec48c89b90c7e28b40b78d311efe391476b8f691f1a0f241e5809b0132053c08f81cd0392431a1b7c5c50b2e554c2a48079284a005c2d681810c2e0dbc2ec892c8c3f00ec01f855f0a210dbe4ac803b007e157c27385150e5e0dbc49445c58b2e554c2a48079284a005c2d681810b8a185e2a585a30b3a283a2e2c5490b8a01e20c0c5972aa6287c30b8941069e0e740c08941120606ccadc4617938617660bd92ba8b5b152403c85972aa60e842d689c3143e25042d489f50b8a0dac50c45c58076482a2e0c72f05b2571a2d6c3a10a9201e42cb95530b5a168c496854b0076482c1b589588b5b0e8401d85972aa6257c4e9859d141e482c1b58a4c8a93165caa9804b009e16b451189630b3a152450845ad809e012c2cb85490b5a16a42d189f68b5b24fc2cd89448a97258c4a0859b127513ee371876d2aca4fca22cd45708f2560a14ac04500824ce47998e8f052a17142e08e3b09f616b434490a30bee3cbc7a985c91e7609544bf89770a9617ac7a584591e89172607495ca8b5b4ce42d685d91e96011479984fb052a17248518f2f0b8238ec221896b13be09542f58f3b0db23d4a2ecc0451e6613ec14a85c921463cbc2e08e3b2672104c36f86d72c2e3cec7a98f4504aa17ac4bb45c980823a3c99c85c91e9614be075852e8b9313ec2e08e3b008a3ccc99c90a30bee3cbc7a9854b144e27942f585c92c2e3d1227dc5c11c760a540228f3326721a4434585f71ea613ec20985c91e96152c4f244fb852a1a2c34880411d1e4ce4b0b8f450bb23d2c07584fa8bb34ce40228f33052a1a2c2fb8f530d22170471d854b088627922e0c5c5052a010474780451e664ce49ed848f1e96176434882670d163cbc2fb8f530a96170451345f7843e105c302863c8bb30104a038e8e8b93104c2088f4b08863d122e2c0451e66010474782991e860a341d68f3a8b8317ac2d6cf450ae31044b0b429580823a3c14a80e71e550a560208e8f008a3ccc99c8d7f1afa0a542b8849f210d152e2a586c51e7515c606880250046023404786072b120fca14ac0411d1e011479993391afe35f414a91ed2802033a2acc28d0595152e36080451e660104747828d04365ae2297c41309f7123c26e44d781d6104c24793ff07e5132e0378073278a420225ec397071e3082248c4f30a0a1c5a230c25d2475115e310867d0e66448c468848b11064e4220dc72f15421cac1f2c37b158d0c1600183c71be10a8e00183c72795094e290810103364f0a0f6cdd300050746074935082cb1d5c10b87c882a711cc2dc412980964faa091c40b097645642aa4121836e563a084c44728ad028e6ca8da10eae3632001c8590006175405187110dfa185a053c10103324f0a051c50928fa179c0388252801f04049e140038006216438886fd1a9a003c20e80a719b604240518457097a144a084c76d1a81028e42c80031a9a029c6b08dad029a36ec01985e7001e10741ea843f0c221c442f286fd1b52038c10981092d6e18f43b587ad1b7e31fc289840b1a7a0a8c2c081211b464efc17581231b4a01143e187d10fca028c0068124824736b46d48d2305320ebc6d941218cd21c4c32b86fd038a0bd4183826d178630045de41099b5a36a46dd8d61029a179c20e83d5009200fc33386570bd2087c1128da51b464dc40848dbf09f611b4041802d01f6049440187ea821301146d480e31ac200cc2a6840b18fe)) (q (ReplayFast.packedGroup 6 0x16248fa4801809e012c2b087410a8d1ffe7a484791e95128626291f7094a0f8499844998942126433843078e5e0c1a08ac157022a0c3a3f5c84311491f6e16c87da8fc7095c0c493608fb71d3c95047d9961a2c8c58d94e31539026e04d85890b062c023e8c37b06fe29c23e7c03101b21ee23e2c48f019d1eb688d80af04ca021a37bc4e70e82463a317c78105b64ee2313c7370d360f7c30c85f91112120230fc01720f21b9431d45c18b4a16ac5bd454b8ec61da408b45498e4e144a294c0330062387a27ec5a525c911fe34d8879108212c491643fd88521a6c2404385811641ba09cc14b0271092612480cb012909c6123829e83030cb4450832e823f005c025917e81372b5c2c38cba80d700dc2218405243d019632a866504e100e62da83f0802f1704035803906f6005c8d2403d9d663fec13e8fec805f11fc7fe401780ca005c01e802e81331d249d1403d807a01ae01c91b3136900f601c803d0f561f12034c74907464642033c3f1244900fe17083328073189c01c403b8e5e4d6a01cc03d002e019401d803900d201ac3d387b1133a28b4524891914860b2c32182b10c42398c77a85910322402a01ec03d0c4e00fa01ec099007a170408f403d8132005c032806900ce0b2c01f803d21ea25f41bb85c1135d02660c0801700ca01a403382cb007e026401e94e3070a271c87a897506ee026a1c2c0990302538c1b2809a830300fc00b806500d2019c165803d070a272c87a898106ee06021c2c365030109e633a83950d4e44ec86f8790823f019c4e489af06da243201fc03f023e24520e7c72f20e9047e01f8067002e019403482cb007200f4134837d1305026e2e089aa80cf047c04d806700ca01a4035837d0b8223a20c0c5c11365047e1bb809b807e1ec44c1868b233e170412091948133170404c402f80d200ba04cc0170132265401f80170f62265a04cc0171312005c360806500d20b2c00b803f132e019c032803d00d201ac1bb896521ea239c1b4898a807f00ec01c803f04f214440c0803b007e09e4288854d039e026c2a48099236e047c4f392e513b909e60e7858f070223d204dc1cf0e4e026c2c784fd13ce1f3c4ee409b8e4e1cbc0e7811f007600e401e803f0a22187c2a680990136279c4d98c7b070a2a344c0409ba5ca0ff204cc039007e026c6998098839f047c0e782790e3257a411b854a84f3073c08f869904f2171429495e90a97162448145298e42284a13cc549007600fc4fa82370e361c8c50289a30a96571a0e7c1cf0a52073c215862f117a416c4628879023e19dc34c8777002e019c032806900d6239c48489112b9a188489282790d9118be45e9119002e535c491811f117a4464a6b86990b8a43fc31786ff0df2073c462887911161bdc2af89352b9e16c42a083d712aa251cb4a894a8def2814a6f89f88c5f073c45e905b023e1a6400b85490a5217144c695c9140914a645e905b002e264cae48a16839f22f482d8017007600fc418918d236e137c2c081cf132627d439d95c4839f22f488c842b0a5215da08fc1cf023d152e38a918c839f152c2e0862f039e259a317c5c100ce0194034806b2699152e2e0836b0d16467c120837b133d0dce355862e823f0dfc00b806500d225f4017c2cb2aa9006e34c86c8802f047c017803b007e1bdc418801b14161cec00b88cd0f76152c00d8a2a802f01a4033806500d6005c08f802f228a1e3c51a8699235e28f200dc01b023e467487c8c5280370dcc08f803f007620c433e854b00d2019c032806b002e00bc46288bd10f2416c8a287ad00361a64b28967b12de0e2c11e91468037006ca65811f235e01a4033806500d6005c0178a010e761e4c1c583910db227223d6c02f12f627f48d1965114610dce08f919d21f20dca37bc11f0c4f16448db461780861f6a2a5c11f005e00ec01f8831236e16042c78591248a286450589e90856488434c87b3147914a63c6806700ca01a4035854b0c2e16a44fa41cf870e238a08fc529039e189c3d6811f070624521b9c38506e6267a0e7c1cf0c4f0dfc29441cf8a52047c4e6811f143215240e7842b0dee282c270802f0b361ccc95d81690afe1ef446994f512b1152601d803f09ce157c28a4529823e1bdc0e7802f0f1a14a42a491a30f69152639989830e3608dc45e905b29ea2472294c11f0dee00bc4b991a30a9228548a58a18823f047c2c8852920b225ca294c03b007e1644288854d00d201ac3d8864324161bdc0e7802f08561f6451289f90d321f4208fc03b007e1644288854d0e56145c26f806900d61ec4321920b005e1bdc39981cf00ca00e41288685059a1f8c21587d911b228944fc811f0d32578c159922111a2233c2c2887910a643c436585290c4e18a422384b70fb638823ecc02f0e661c743ec8a010b364ca45188615270245123ecc02f00ce0194034806b0fb11f8e017806700ca01a40358a13142a1f6600b92e48fa3596448446f7839e00bc01d803f0dee16042c88a17148e24443e88a0509ce157c28a8719046e22f488c94d712a91f4639d84e10b3648cc3908a288def28a430f8a05039e00bc37b8a470f6206c450b8699085648842c289108def073c30f8a05005e1c84b258a168b8b10ac2c19220839f00ec01c803f0b8a073c4f345c58b8a0ff61fe89dc8b8b00ec01c803f039e171204cc78d0131) (q (ReplayFast.packedGroup 6 0x29e2516cf771daa0bd47b34a2b83063b7a514c40b0ab9289e0748078944b289471380df1ddd289607080e31c41287e50f8e7b1c5a061c7214a1f943e3e3c0c88ed4943f060c0c58f0c943310cc35a84a6942f012c0268328942b013410f80789427063c7744a0fa1a20ba40bd4a0b899e132403c4a05a812168c2d58ade9403166c2cf8adc84b309642f585f882ff1d040bf49f58d32272201ac037006a00c472d49f3829a054478549978aee10ac2bc8ab702de2d5a4bcc29723b619c22fccbe713e62fdc4bc85f917a525e64f98bf712f22ef41c38a7c92f327d45f0899709ce163c2af897914022f1c1ac87810e5e1d3c4fc49f597ce27cc5fb8979132e05a41c58a0b17f21cec2cd89f524dd27ce5f38a7d12f20e2c5058bf914022f1c4f98bbd0f622fcc4cb872f0b221ebc5fa9125119a43ec0b48a9917a61e2c32b8585112e4e145f049f386f229f24f8c72f05b651da4cbc99717ee2f9c5008bc712f2282c5fc83a117622cbc2d18a7d02de1ec45f982c505623d542e58f72932f2f9c5008bc712f2282c5fc89f10b2e0e845d88b2f132e4a4a4f8ca0b17f22f9c4f88bd30b1e2cbc2d18a7d0b0e596a4f8cbe70bf32cbc5008bc714162fe42d190d70bf1265e46690fb13e125e65028a0b17f225e44f98bf692f3282c5fc82e112f243e4834835f176205a43538a0f0e5e1cb44cb8be117ce1604af04a0f94fa0de45de42dd85ba0772505c7a717ee0e0453e4a05978e28061b48a7c93eb161c53e49f3965e27d446690fb13e527f610a90b893f31c5c28783c7000527d62fc85a317cd27ce5f389f1a9ae29f22fcd293228a2ec41778bf08a3b1cdc8678877251a17e428e875893db042c0bd49eb8e3a21cc43b85ef0eb6071419a937a85df1adc12383a104024aec36c914101160a92176c2ed05de3bb24f4c2d10ee1279e3a7874d25d12796113822304d1278e07094488ca7178c1ef865293c3437c49449dd8e72299439d873916fa0e041be8b9f16624f849c249db85b24dea062c47b018927665898ae715ea445c54d49d78d3e5b02051c9d713b2028c2d089da814727644eb80a313b71e9c5cf40a393b627644eb85970b3a2784051910f0d721e9c67540a3958205d456080a306ca27724f0c7a71a0527763d38c7681471d24893855f0f561d443bf87db0cbe05f431c87a50626028a4edc7a913b2275c3d38d2e93b3275c2cb89d90cca0daca608ac093b3443c1b58ac093af165c4eb89d913b61674359910f06d60e0452c49dba5064cdc4ee89da93bf10ac11b85832759277688283ef2bf213bc0ff83210a8625bc2eb923493b71eac359910f2aa6276c1b58c1505621acc88787a9192e1c6caa98c150d3a2774643858321c6188464949dd982a1a742c784c52a52324c975955693b70dac64a49d993ae165c4ec859d0f4e1acc88789db2bf632641b28c6693b71e9c359910f0bca1dfc4ed83692b9e2bda4edc7db193127662cb86b3221e1e9cb568b5e93af165c359910f0bca1dfc4eb89d90f4e2ddc5af859906ca2e0c3ed8b5293b3165c35989d7221e17942ce85a10efe1e9c66b8c9106ca1f6c63149d78b2e1acc88785e50efe275c2ce85a106d632343ed837b18a1275e2cb86b3221e27644eb859906d62d624ecc5970d66443c2f2877f06d61f6c1bd8b4893af0dac5ad49d3843255fa058c0870161273697484a685570aaca8649cb8ef258a24b6c2c9078923f647e838912d92726215922082531a0409449c78d3e46a24e1c41909b924d625889349373164482c49b5917643b487249b381de0b1a226d5ff294904a601880370856160c22640c18b224c92000c00d0002037493480c0802f005c09449af802e373a4d5c017193d268e00b96049343005c847499f802e49ea4cec017260d265e00b91e489a3005c2684995802e45aa4c9c01722c1263600b94849317005ca464989802e454a4c3c01720f1260e00b923e9303005c91e497f802e486a4bec01725e525ee00b91e292ef005c8f043c3802e0f0a4bac017238525ce00b90c492df005c8844435802e10d2164c017059125ae00b90e892d3005c84c4967802e41ea016c017005901e600b807892cb1e040be495f8d4e248a4aac9550b1216141548c3892b329dc53f8a7b10ae294a4aac5890b0a2fb2173c0170e1e0ba4173824124f5080e35d86b30405252e0a48136928f052c291847902452506670893b89ce4d1249ac681179124b633f94ea91b300d446c43578e760d5a494c67524d9248e39d94ba923b1de4b4149198d1657ba459c6af1165229633a88a487fb12c41fe49158f0249421cdc6a70735244635296b2840f081c98448578d42215a486c71b255d004638e80108f8b03ac3e2490985b64dea124c43b0491172614685c88db30e8436c4903840e514a47dc4e31a2523e6397925491eb1cbc92643098e5e0c22400c4e710010a56021829491d31cbc9de48e78d124e0a471c72f2775236e397921691b30b44ae048b388665682458c39d29b1229634b913a91431d34a7444b58d3612d2444c71d26dd21ee3bc958c879b05bc69340a1aaf23e92035c71d29b9004639994d0800b110c1e687d301420014008806a90bf0984a4c47d187021f4242cc3a70d764a1a425d0a90921210eaf191bd14dd20ce27385610a9120c632a865b094d20be37c86ff0a8d20662218fc69007) (ReplayFast.packedGroup 6 0x176c2b485d70ada0c14360807d04460eec9128bc924520fc437f872f004a00a41df81430a5201bc06b86230c86114c65d4529a8ce02ba229cc492abe34a43628ca727b225a21ddc07d2602088c03287a70bb6175c3c686c10c72097c69385ae84bf1b0431c8d311a51088e03e80650bb615a42eb878d0d82097413285570c0e088c69393010b5d088e03e825d0d8215a42ab82650c0e1e9c2ed8d310ed501f62ed85690bae15b4360826300fa1d143599225179248a41f8872f005200ac548814304d2155c89b955f0436289c294407d8bb6098c2eb856d0d82105431c8d2704be09a4111826700fa01bc067c1430042033a133c263108d01f6182807c84bf15a42eb856d011e088e2ed82631a4e1b0431c80650bae1e342d7407d8286009c275803b03bd01962b680650f32502c03e8569060a097c0558267264e114c2d6836f1a82088c10c832e84cf43640be425f80ca1e6403e80850ad21dfc36093e5261a506c03782c904be34ec18286230ad21b04037864301ae502c3d385db0bae10541338d270775188e01d93d887773ea43118bbc84cf34c4507425f810a0c1412f826703be19c439783ba941f1b0403786430ed51e6604286650f42283c0be407d80ca15a42b683050efe1b0407794b704ba09942ec8be7261a181c03e940b08c616b41b78309038644dc0c0476b9dd6064c7f2407d81de4c3404285d70efe198c3cc86bb28ce432499083d1193d01962b486c100ca55bc69140658bae0194a0585db04d21b043b58d431a26098c693807c9a87196c933407d84d2506c03e90f701160124164960d0e5e077c03791f8908f3f9c72c8fdd1fca211c7ea407d84c601f26a0ceff00f101f664e807d1f5134fe32a95d680cb15a436080651a77489487b83f084c7098c70f81951dcd34ceb448b1e84c7064c0c78e5480cb175c182806504c61194278803b0442506c0ef426380ca088413183050efe34cc12d877f0122477c0bd4d338f4205f4a0d924103bd01962b486c122fa1e9c2ed85d70ada01948d08d13281634cc69d85ad06de0c243d2913703a214a269dd0f707a934ce6988eeb031e3962698c38111d5330631086191981349e3608d269a5332747b281871fc9349e9e89396882b10541fb4d23aa92019a690c1831ca12e4e3168b930b5f3d947ee8fe51d5216bc7f34d1f82be47fa64bc46306dd181e3bf955f2b5e325c3034d138d2211b2681c1911c8d33767d383af1f810eeea4783bb19b933ae4b784a699cf0e8c9614ce184ce515266ec4e90a2d25b64b6802c8ed71dac66e42f385e63b641788edc99bf05349f848eb91d63dc469048479e5a111c4234cdd884644aa5f9c033006e00c4712449596b612545f98c9c811f03a451382b5019a034c012808f19270fd4b354bf992de128a423c525108d2d6e5fc80e301be3942294cbf50a522d6c7ee8fb1042e324a294c5291dc5336e0cd8f2499ab129420a8ca299a734a46f485f8973b022c2544b93973a2e5c30c8b92973b18845ce45ad8e0216b25f8cbf11d41300632e969a8c471b0431c8c010c463ee2668d55325d515ce31696931fb23ec47ae8573169a0cdc5c64cbb9976327263bc04318ed333e7aa8e9b1f4a16bc7d34cbb892a3e745f9cbf31925329e7d083b11f61328e35c86ad8952129421c83f4839b07343568e9103463c3a64ecc9d1dc5327e030899c97a70a241624bbd977a3f347928ee317a63f725dec6c517792f9e1148be6977b2ef41ff8fd4993b3b6c3628eea97e712bc5de86c517e5325e1df83f086530e9c1944c93892a185c7924c878ae20ee484f4c77808a01047434c01841e085c7cb4bed808631da2ecc04d043601e2179c2f30bb114a66008ee70a5239f47638e1f1dba2fb47754c0181ba39f25adc4af17ea2d6c98e87e90faa321c6008fb51c92042474e4c879fca3aa40848e5896b712bc5fa8b5b1d0931fe0208e8c98f731ec7b781a31e2131ee0ce81971e6d107620e857108e1314e6298ece98ef010474246298fd21f54a2446238c52188c30e8d1e944f01245134c539d8e065c73e4c51836e469a600c40d042e185a5fcce4701c23e825facbf517ef038406e8e1497eb394406c8ea08b1715cc2c54bf39f423ea478d840d0c2d2fc679281a51fb52d6e02080331c5e3cb47948f1d28b205345ad4bed821210340218149042e45d2183c221044e0c1a5f4ce9b1e3606947d34baf85660ac45d74a398e0e4a0c51c82c897cf1904941807897c30ffc8214411809e104403c4bdb83860b225e9c4030c2d2f2691483f1178f0f0428b409f80862f6a03ecf2d1d52396406d825700fa027a5e1c14f028e3c9a3b3c7670285278e22389e2977b3bac30b8f2c97631a24b1e4b5b96b61f4a5bec70d0e0605540b1854484e70edc139446b8cae199c2354b5b842e566a5abc74b0a8d2d2696f8aa106ce29c2598c1850312387a356c1cd033a0664742462d96621ab43164b319d223c3c0d28f62813f327404f4005880a0012597c6112b5d2a6e1e8802c8d5303bc3544a8f8e5e17943a6931a94fb10d486c457989c216742bc4a4d8b0e160c5684a4982164b2a523c14b0a46156a092c14901fa0bcc0924a438e021c542874a3d876e50ca51bc14f02a23b7251ac6670cbe129a519c021019924ee49d942e89bb03dc372842109b928c608993ae945f1ccc925495992b2)))) (q (q (ReplayFast.packedGroup 6 0x289e73f8e1703063a5a4e6c4332662273423249c39ec23ca40cd8fe2935738f4717819b1cad26866628cc292ff116c4e148478cee19e456c48079eba3484771476b91ea05f2184c98b06111a4e3288a948c6b0e8c0be45adaa9e29cc1bf8ac68a2f10cca5245059bce3602280ca5706f629aa278c70508aa325a21dc69104dd10e65a483cb25be0df45dc43ed95b212c457443bf994e16246538585171d0c6e1489164861b065472842e39fb2289c77142679eaa3a6c0cb8f1a84bf3c9475081971eb907e631a8078818f3c1473981831f0901962eb825f00ca13cc282815f0b6a15a4133879d2152031a032c065108e097c35c910f02f9031e3bf871721160fb203ec17b12de2e72032c7a7108e01943608bbd0bb6211c12f80650b9e175c18283bf018e01f43978ef106de2d22063c06504be211c2eb83bf0ad6173c2ed86b90d8210ec1b780c723ee119428084f125d24cdc84581f92646201c5a441f9a5d21d1418d9414818f176c032825f108e175c1df843b06de031c3978b488383181419740c780ca10ec12f88470bae0efc2e783050ad615b42b485db0d721dfc36081f90872099c3ce9553018e50a4115920d285a0c344d0876b0611031e024851703821c541978a1503fe031c16441c180920c1438b945d0d260b8c843897f018e070228bc6410a2e087c38a832e84cf097c423935c83f3176c032825f108e175c1df856b0ad2173c9ae879d03f21dfc188830d2abe47a413341f984be211c2ed85d7087601941df836f26ba1e742b685690b9e1ae43bf85ad009226acaaf831b03fe07e484582c9018e01e24d5c5170e2a42845a44517860a145c38b945d25d20b8c5fc45ad81f2129466a89ab03f2557a21dc25f108e548221cc3050ada15a435c877f01f212942548a15226a013c32d866f087210ec643960d0b5a2f6a544cf2903463a92423c5b504bd190e72381951f491256723818f1db50efea0386b90952471c21d80b285f3184c53f426786de1b04a49922504cd093e219868d08d9070612782e30381097e17c825f1492097c0af850509e60efc12f85c3285e019417c94070ad6176c27f86c10bae1e3431c8b9284bf170c651856905f21b042b5806504be125494d922500de4b6ca1a44958d8215ac2e1825f266e173c5e483050bb6019417c94070bae1e34ad79435004a00a427490811526540c311849484bf1e9c2ed85cf0b86019417c94070d8215ac2eb878d0c72097c54980212a062e4a12fc25f1a4e25641598fa885f70b6cb1d42f9993e50bc54484ff09e61b042b585d70bb61cbc2e18cbb05f6422c20a82f900761b04a7d817d0c864e644234ccf831a065471e4cbb8b8601943608bbd193e13cc2ed8a8927ea00ea653cb6d0b0e2d9264fcc9f0d8215ac54485c3266e173c5e4c6b30e8a489c3978bc92b5e183c1888806993f15ac2eb85db15121cbc20a85cf060a01f459886c105f2173c13185c304cf349c1334bcd86d20e041be8bcc900f0c0485088070b592a26032877f193e13fc0af9097025e04342ed8a890e921242544c66915120d845a44ca3a9f605f264fc5db0b9e019413185c329f62d22017c02f1d5d324e32b866708cd0b7616e90a097cf1f44542837715652ef6aa982c4953710d454d896c85bb0b741804b3185b24282548c77f022e05ea51cc1851ec1289e0c38f5c931b262c8504607a47225ba2d7cf2d1fce066c7b245739c8e0ec472444979f4a0ec47da44958ae6181c2d740658b9e019203ec15900f90a861508d5c86df2cc4ad98ece85fb0da41c08b5e80cb1dfc03286b90bae15a42e1836f0a0a13cc28182fd1a564f94a188ca3095217943a2908b131a347a17ec36f09e614143bf84950bca1d1484582fd1a3e0bec4ed449580ca0dbc2b685c309e615a42eb8ca307da125cb3583f5005200ec09743ed8bce199c649436f80ca170c1b783ed19a255721f6c36f00ca170c2b585690bae1ae436093e52862328c25284a90e8a0fb421d80af01de4c9cb389413037a0b24548872f2c190dbe032836f0d2255321b7c5c30ad2175c2b680650bb62ef424b966b092a1d14974836e892b1b042b685690ad6125cb358a272ab612540a180290642516a513ca272ce209a2513c229144d125624b966b00921ae43bf86c10ae216b424a872f0612076c28b91e900f21dae0638a38892b125cb35857104c612545139137279d1256134830b28b600ac0ef82050929125e24b876b1a852ef603285c30ad615a42eb86b90d82328c25284a90e8a4a0c99b843b234259c4a0981bd062225bc164832119ce05f4a2e4a0f9caa06247b047999ca206447ec476bacd612948d08221144d190e6e1818d1b0101962b580648a533e946818eda88a702a40559466877747f498c918280cb170c032408f84ba09943384065811e019428284f302be140c3bf878d0d82175c2b485db077617943a2922521160bf485883f104d24c9c097802526020bec294845300de190c2d78ca70c0f1b1466743bb811e0194282877f07764c0413485570e920bf22abc6570cd209ba17ec15f21620bf424843bb8d8218e41dd4453a12e042c965826901f2076c6a0408f80ca057c2798505011e0efe854908a811f15a42eb806502be023c36085690aae0eee2eb85db00ca50bc3c68b932ade05f2111ce59032a3f9203ec77f02861d24089406580ca) (ReplayFast.packedGroup 6 0x3ab623d84771d593b960a68ee49f27101420690369f1b1004203902c83f307e4a854f85880e103c8194f01806600dc78041f98c6607e27bfc7d122dd11869f0846098af0de462b4f7989ce5804ad444ff952e13fc2a24f71881642e2230c2410d1e34fc6a1867088ab03bc230845488a3144c22885149b0b0ebc6c24f6f82b6507a231c4630a21315e1b4838118ad3da60c18f089ecf394c0c88ee49ecb1acc3a2847e9db71acc3a28eda9b9f17ac3154be3871249142fc43759b9e0e1c1ba8c0497772eec5f14db789c236da7aacef91cce064480d4e0d9c1a3bca433c4e110cd3d2643c801a9c8f3d547d2818b1c8d3d1e7ab8fb5030e3b727a2d63f1f693cde199832d27ae25a2799c06b0bf13cbe1ca95bb217a464a6c5c6af280e47246c54c678702319a015c02b07e93c9e2b587270ee52fe65058bf89e470de463e4f0586f2320277ad57503c60cd40344eef86f6317a5eec38117b92eee1c3838917753ace95294bc96331d3458c4ea189a61a242364c0386fa300a633c3791909318e3938ea097bb318c1c18bdc97c7319c1c18be29a8320a4260491d81c2541a2ccc2350b3123ae3de88d325811b0e90c95748c37186c76446a1a57a261a30ec8eb2a3d166615886790501156e38d8758896b21742ad44b38e6656ea11cc3df0d421cf42f184e10b3210b4759886b10d221044458853090a120425a88bb0a4e14ac36184b30c3a52c448e8d410fba08e405f4475872221e440a8235056256acb05847528f53ace2cc8eb29ddb07149bd4eeb909e54aa76dc47f10d53b66290851f1e8d046e095811a9daf1ad4a854ecb89d2495a764c0dd292e1fc275ed59d2b5911fe33c847e9d770b441ab4eb382e254b2757c4e12bed1bf638286fc811302d484080f108aa118c344808908cd392e06e95068b2b16144e4424f8b2a093a4afc39512bd28ae7ac8a2b1c953aae76e8e4903063d5a509ca131cad3a6e74d86691d361c4c1b14ea985c24ec2750c2c927493836730819120112f1eb3392e9178d37c66f88fc0942f38347ac81a71e1d267650b899c8d0f4bdc343868f05893a7e5e18ee499bf084c06d8cde9d371c9c9d28e8985c23a22235c003078e11aa744c98306c53a1eb1691108dfb1bf4389871113f13a1647c9549131939a67348e5b03323a3a73fc6fd0e0a1dca737c4bd1cb51d8e3b18e9c9cd3067472d465b8cb6198c3744e6381064bac0fd802c9cbb011c0208ebc9cb73aec7bd81971e8534a67c78f51033234a272cd0271e9e06647c54a9ba682439c1268a9a9c8b1d0c6ec4e258296053c0a88ec89c3f052c0a78eca9c2f1f14012944a9c23197433286e89c1b066c0d08f1e8ec73d5c0ce8faa81631d8c3b481572871023e077808f0161382616492570059380631088da95132a247df4dfda4be4c326fcc1931dc9078613081e09bef052c6fb4df5877a4e6a078c0f11bea446a6fbc1511e3937d691d83309be33d8c0cc8f2a9bd31384216939e9bcf1c1c2874de58df251ba6f0c6770cf62a126efc7650ebe1c5a6eec6191581100e201903a9bb31cbc98d41c3838611c26ebc1491e4d358687c8352952758e454943c58832104c1e246838d0635826e9c71b2545374638e875a9b9f2a74af88c1e9b6f1a64aef857e9b433ca47e885231fbd27a63bd89e8979b0b641a1928b0e86576a1a4c34b069116b65e685ac9b3b33147d3423f847e00b26cbd5930e861ca48c14d958e4e495a6c9c42d10ce57d26c8c5e10cea3f2a6b7ca6314d2185453242f59dfa403c17a8fe88d9f1b3c6b74d8d8d16442a6c5d4070166446c04484a89b0f02a454d4d859df63de40c18e689afb3ba472b81831ec502860508fb49af711b436786709af33d44ac88f8e9adf1b6c33842bd8092013c25242bb85760af403c4d6b857e0b0403c4d6987220e5459c4d678d1256fa1a4c34900f1358633e85f89abf475c14447c18cee1f02195c7010655348e0cf8e9e98f731ec6914d5d9e46065c7ad4d4fac422e9a66dcdc91b0606846da4c9f82224b2a4cec99d0659325e64b8c9f0d8a336a173c71305cd0016070800488af0ffc22b4d45843643ca6a0c7792b45291e2008a469a771684af540c581ba0312155c67b05551f3e02087ce8b83167c2e04b1987422c62698c5b52ab9339e3a48ce6935f01244d742818d3a0a02471c4e12c61116639a88e288af038422c433d8e3e115a107c20f06790c0e025830288d31a5c2344d299e823de40cd90289a473aac74481991d2512f61c984bc9a430e3cb2341c3844a070a68fc0c708f6289a681c6670cbe12a266ace15032239f2314c0e10c5133467f181931dd11126224904b1cf6110c81c4cc587623eda660ccdd1f6d28066608a0115be16945764cc195f22c142cc8aea934333044d04cc3a6024baca18940708664a1265dd0d521be006a653cdc7179237249a44ca3a86234aca034449889239bc2208e748893111c2249030993f3f9c7d386c51fb5325e7aa8f650d8a3d725edcfa701c63f6a5e4cfe31ec6062c72b4bbd9fc63f6c2238e5697730adc15a8078973b3d8c0c68fe2947328e4773818d1d9d28e60c98a3897273f8c7b181871dd12d2618686430d8a088a186c30d1fb1078611081e0903352641314799903239520e4c1c90f3238f40c88ece8f33062c0c38e1e85f31e6477142dd85f217e20f0c2dd03c1)) (q (ReplayFast.packedGroup 6 0x75e39e885481e703744a3409f8802027a04ac819147100de38184f0800b110c070943f22ce130a001c0950bb602542eb80950bca179c15080370546001400183c7192602540eb865f0cce17946e58dbb1b7211042e184a31b8e11dc6588caf0c2a32ca01bc2a3000a000c1e38c93012a075c01b865f0cce179440d8639084609cc36087ab282e5adc2e180f3040a087c6dd8dc71b4a101422081ed008a212441387c71fca4f742518db9076e11dca1e859b19590a8e0028dc28543157cb3341ed8882130a0b2c8cf10ee374204ac2a3000b174432f80050092199c02785bd095a1c443828d3503ae40bc02585e50b9e35dc50389fb13fe27bc30a82a0802f03dc20f8988800b17442e785910baa33a4181833303da001469e89af17ea26bc54b80950e2617a49bd96b5002d02563348713062643442d6400599d2075c2f285571c164fcc9f18c71000a26bc5fa801798e2000c01b8dbf1b5a35346e5804102c9001670593e30bca075c2ab93f3002e199c33487131b020d8404a93c912d600149cc87ab297e0ea440240058006381c0028d4886670c0c2358003078e1c1438885e50bce35cc2de854503da0ccc69e8de31a060fe46bb8389159a2b745778a4519560f246aa8d53027635621c4c5bd0bce179438887050a8a07b418183331a7a378c68183f91aee0e24282838d0df514162f385e50e221c142a28de31a060fe46bb85052cfa1c4c9bd8bba8a0b000c1e393e319a50e266f185bd03ae179431c87ab0aa603ca199c5571c164f8c63c43038e0a197c334871303da4d4c1b085bd0666005c54b858f01060e24181831706261e94152870b084b0bf451a4389802e020c68193f50e0a1c4433486570bca179c9f1826b016a01c41f98541285d0cce2de81ed26a60e242828c7901de17a4a6185e503ae4fcc38887050a8a000c1e386690e26179c11395e7084a1bf41fc886d1a060ccc05694308a0b07b49a985bd071219a432b826b27c64fd21c4c7110e0a1514389866906c217942f394070a0a340c1fc8d7716560e2452f4a3594d625de1b58a588e1712f46d946fd83ae1c1432f87b521920e9c3d241d78ad61c2c37e85d503ad25ae4b58217041a37524b5cdeb0416376a402cdb3075636b20ebc56b03ad1bee70588050005159e586836b157d09ce6dd80e31b51075e0eb870b0ba21bf20ebc7130bca1bec73f87b3252233fc9c689772076042c9a9896b00f6425c9bd8225226a18f46f18a350f5233a40eb80030e221c2c37e85bd0ace09ca4bbc6fb1cfe1c4c54f937b044a1ecc2f496b50cd2195c9c6903b19da09bc821812b2d8e25da676c71326f617a4a6193f4953f40ec37d8e7f0f664a443d793bf19da1bec73f903b0f6633fc94882a3153e04ba37dd03b27c61bec0ae87af068633b670586690e26425c6764d3d8cd21c4c676c3610b591bee151876d20761ca49f18003078e197c38886690cae33b407786fb0b1e09ac0594273940238146fd82731a8d31c66388dbe99d3000c20284071bfd2d8e112937a900b368c69e82591b95075e2b5870b0dfa174438586fd0baa40ec81c87050e222d8c2a08fc303ae378c4024c7182a236b25b1d0390f5203cc81d85e50bce50bc0eb8de31a060fe46bb85538bce179468183f90aa62dc466685a31b8d075e0eb8d80900b340c674872883af15ac0eb4553995617046ac41d78e16075c81d935327ca163c37e41d78e16075c2ea86fc83af1c2c37e903b0f521ebc81c85d103ae39fc2c794311a0633a45b141d78ba240ec3d487af20721d4400183c70bca179c3b693e30b1e50c46818b6307f20fcc28d817f1f8601c418b82eb016a37341288dbf1b9631c46d18553100a075a5b1c0f30e221c142a0942f0c5a35dc5c18b7116f643fc5b14d739b7e052c6b9504399fe0b2a81dc003078e1c448c650398e1616f481c4d819a7a06246c050398b861bf2226c6bd08993a7e74f878a99df09849bb445581de115467750379b8a06346c1503389ee50b2818c17d261642ba1c4c37107122d7a817c06300c25ada7f2cdad029235ca29ed6131fca511c70845358a7a14d447a502d8856461a7c6c40b1f193e2616485129ed339dc7b48f8887070e0c5a9500b8d9a1b5404350018a363dc27fec1df04d13fee7ab8e9d032e3c7232dc65b11d209b27f6c09302f52c9e1c38389164d3b8603692a719cd335666a8ea49c9f008c00e80210486267a6fbcfd11dc206447274be1881a102c5f04dd79bee375c7d94fe59c22180cb0944638e9e0cba182c30508c52d5e1f78b568df7008490486fa8ebb1ccc9b2875c9fc715c437b45938b261a34aa64fdd848248ea7ebc4e70dfe4eda35fc48d0d7d13fe27384fe9fab151c7e6c5710a1d3f2e393964e9f8f18146b14f0d9e1a063c73d4fc58dfe49627e1ca9702fd3ea63448781086e09346bd4f9388f612fa7bace4903123d5a768c74121b91bee0f685150df6021a0e0c1c12c9d38fe80083af202525f62a1804f12f9328e2329511194654a237fc6f90dfe1512229c465086a114a667cf75199e062c0c38e22999f38fc0c88ed0941f333c5074ec79eb2061c76f4e9f8d1e1a34a774bc397863a7c0a58ec69f0b3e4c7c29049081240ba7d2c4e728be449a7d0c6c509853e5e7cb8fd7080e3f0a7cbc40b080a3f127c9c40b1f253b967d187571f5128de51b8ee51f65) (q (ReplayFast.packedGroup 6 0x22f488c9673118a20e4094842b100a04ec2be817302ea08ec05148058af60dac0b48ef115751cf6001877f15ae29a42de870b15ea1d1c893893b23961cbc1bd8ab08e1716748f787211615195e0018b010e3657a445e905b14c21a6439995e3224a5764388838b073a2a2c2738abd05de41c457e8d272ac118d62cb85b323e6297a282cacb2c662b32278c00301620e042788cbd1a321ed43bf85bd0a0a139c3a395a9224e0f5c49d91cb0e321cbc63583370d8634449d3933719c60c4c2588fb08a0b2e3c67d87492aa630e41c9836919360e8ca018fc10b4e338a278c0030702160431a8ba716da1ed43bf84f10a0a1c2c5c14505974e1384282951b1d5e05a47788b5e8a0b19e443588792aa62d14ad68621173113c65b6842b0b2e16d42d98b7709e214145c1463580060e040b787b50efe16f431a865709ce1d1c893893b0a2a1cbc1bc8c5c8caf32dc2ce8f6302fa554c1d18c2507263f0231ac00307021ed439e85bd0efe05bc33c86230cae139c3a395a9224e0f5c49d85150e321cbc40283930562201c0518f630c6a3f02403c7350c323bacb4f4805aaa6303c19b86c3014631047db8313266d1b0e36184e28caf1d24aa98c2f07260da464c83a32806195c7dd473d800605bc1c0858119921bec3bf85bd0c46342c3a391271276472c3978f048c47000c0b7859d1f923f6c7b184431cae21fcb42930d0c46367228ec71b2bd2230c43b88c510f219dc3ba86970c32484c48684692a5655d428e855104164cb2385c747224e24ec8e5872f095908ee38d95e9118621dc4628879117a19dc3ba9213121a11a4ab8952b2aea51e41bf8151008a082c0dc823b2969138e39a86fc82771bc427180a30e3657a44618877118a222c90984690dfa55d40a8813a8e1343042bc46fb9a7233242d1842b0af61ef437988d3194a45149498d2f05de312a1e4c10b02220f2227fc7010e1213fc8e546d782a23dc2322c5a30f811416b19862710d63d945cf449582164b22058c0b10e4e12548e5850515fe2b5458d8a6715e616748e687bd11a622fc3d48b1c8a0b1c9c24a91cb0b0214141c08d151746341c66385e502de1cec2158397230d16be2d194d70f7a4aa2282c7a9070234da24ac4f70f52125457f8ad51636299c58e85a30b7a43fc86b8ae5228a22fc58893a715e5125600184f70e4e4e941c08369194107060b7902c81631ea400180b109ee1d442de81c10dee3f0c3a0912707ae23d43b5893b0cd60d0c3948611092a3724282940914b229b491a839125e22992282c66b19b60e2cb0f85ab0b464bc456f923515f91256001893b084a336c1908d8302da05bc6d88da71f2e37046de8c89138a27040a8820b096e1f220e0c00309ee1c9c2c084950e161c4c38281c10d324e94093449589ee1254212800302fa50bc2de862d0e8650c433383a90522315c2d68dd90cb24a2224ac0030c890846001878111ea47fa102ce2f1e4a110c79041c18e0a1a641b58616824f2af455b89c9157502c68c684eb0e2a1c3439391cb092a16f43d4870b0e263c042d7817d2616506c846887f01162fd4058934b146e049c0a190d102fa1c2c38983a1257a3672093c70b0e261c1442382950df654dc30886990ea207049d884a51f1a0e2c28287c911a2084c7a440b180063c043a8876d01623e14aac8bc3052a1bec3e4855d040a084442d87e51f2a077c17581272a6916be39391cb0e161c4c2d7934b0c22260436b47138e222be42ce8b048e23168c2d48aec8daf211c38286990bce1e544688879198a006a30bcb0315b2272457b45af80061c3439391cb0eda02c47c2862d269216bc36b86668b5f16bc10282272a822d6c3628f250c2e3272385ca6114b629ac52f8a6d0b3609ca382cb2315b62be458291ef0e422c3a334c37f150d13a68b2800301d2357a24ad18d092a1ea42de8727239613a41c08ccb1a3634340b7859d1f923f6c7b1844310fe395a274c381175512568c68727239616f427483810cd21a6438285e509d6050c4c0887f092a0e5c7e04669a3fa315a24ad41b00e60e8495e91fd14263ff424a85a3175d17962d1914c89d31a6439391cb07021c142f2872918ae4d2c1a287150e4e472c4c1870b211a022c5f895590d8a2fa486884e90e0e0c4433483a12966516a2f2c7070e2a1c3439391cb0eda07049d8832f0cd2179414c862c8cd3423443f808b14261294334470b8dae3a222f2c0030c5a4d245f985e48e0b2e3c5c1859516d91bf634b95e48df754f47f046eba86218b41898b308daf16bc31693e9192e5502350c3212be60ea2334c5ab23a1199e50b8df08cbf1cccb454657996e12c466b463996de12c45bc45e98bd218e40d081a91d2118e62f48f63033a3a9a2f4cfc11a463d622f3cd21072229620e0c75f0eda1d940e045e59d561b5c6be8a370ea20cbc316821f1aca179429091e68383105c0e091e88bcb201c2058b5b2362084c95882b1131d155e00194368aa7000c9d245058f2a434c39d8a5f0b562b72278cb7709622db2256c3812a6111de132951288d70dac55c4005880a001220fc40d1f410fe62628ca28793157c7d243bb8b3636da1c6c2111b9d0e263538f2e86670124731430382d239a2173c6e50d410a8e2748d9485431a2c17342738b06435c89186eb08561bc4ae1857683db1d0c1dd40078e7a238a000c0070001) (ReplayFast.packedGroup 6 0xe5c2bc44558e361ccc34091f51ba6230c45e838b072a21dc82d83532582451435892bb29ce0f2457141c195ae2c0453484550d020e5c2d193a721ae07021f3c0b10f6600642c08b2115b61c6c8fa88c5118622f443b91192c3e006405885bd016a160427b8b050f66139c53684ff0b422bac35793a707924aec1f344ff80061e0456d842b0f662c842bb857b0de205a43a787db2576449c55a835f07ce0c84b0d965687cf2c5c4458b2109ce0d4c351874f299e4e7205ac0b10f6600642c080b516462b645818af70cbe185c270842b0b36550c353869f0aee2ba454e8b150f7a234c3c983910db22b1a05ac0b10f6600642c080b507cd04ee0b986811ba604ec25bc391157904ee1b5813a87cf17ec30384fe816b1ecc2fd84b70e3605cc8fa88bd2232416c30392c1016a0f9a303c71114be166c53040b58e361a048fa8dd3117a0e5482d83530db2451405a45fb94da1c4c3824599aaa2513c488457d88aa179c6e9868107f915e6b078dd28a2b0dec55a44ffac3e179c25b8dd30d0205ca25bcad716022bd43858a6882e705cc567445595ae2c0487f8ae687cf2b7c56e91f315950aee36c835285432b5c58091cd15e907064eb8dd3162502d65328af115fa59cc56940198006006405a8425276612b205ac019096e16041c0836906f20aec1cb84550e6602d464d8c8b0b46070205ac003016212dc00c838106f20aec2c087810b7a0a843ed90f918d6168c05a42bb8006587c9d98c848543000c3c086af07920a843ed8f7e853f139c2d893a70d5e0e2c1c884ff1ad22b0434f874f224e15049ce813f07ae0f9c30882bb2656078c708829e89ff0d7c27bc2db09fd115668c816f0df508162d1820487930f2403e40b582de115439980b5278e1ef4469929509e111560b78cf318964f1c93083cc840b1ccc38d906729ad02d66718cb5185605bc215927d252902cea1880b3016a18b4010806d028501de1c09526803311542be80b10b7a01dc22a801905421094b0f83810bc90786686859d1a350066001868b02fa506c4b282410afa11cc3578e4f1b1a267c846810b00320444256851527ee23a49be820503c2526a102c00317861a2c360865b05721b8ca418f852a7a2fd45f884c1109221742aa85a90b3a14841028cbe88ab01dc05885bd08aa13dca8b8c57084a15e4a1885e90c5a50bc37544f780061a2c0be941b21ee523c120909d0da234fc9fb968710fe292403785150e5e077a22ac003016201dc34585bd0d5e13dc1508c57084a00646e485792862115430384a88af335f4a5f942f075237c2150c2a1241d13de357868b02fa506c03e82a109d6042c28a8967142623a4a189685295501de2d680b10b7a13dc03b857d00061abc6c58f7f29a6260400c82db11ea25bc1b0835f062a12a432e8f7525ee0ec4a84450b9706166c5c74077800602c42de84f70f02142c7bf94d31302006416d88f506c20d7c18a8a8f0cde09344ed896d07ee01dc0ee450b800602c42de84f70f021abc6c58d7d0a163dfca69801905b625bc1b0835f095240cc32e92f71b3913de2bc84f70afb33641c091508a3b33342d48b7289ef000ca7781690b0214747bf8a13206213dc3b5838b0e6215f43c988cd21f61eec5f184d52a4515f61c08c028af31abc03e80191efd01f6a0d807c8a3b042c509450585b20cba278ca2f1895138e5c482ef167d13562bd8897085632da25bc7b301610ff61b58ab687db0dac55d417395b64bf4566413b95764bf456441298e3657a44618877118a21e433b9213121a11a4a959575008a082425b86d68163000c0588129036204ec68a8b1b1746331c21581731a6e1dfc2de86231a0e1d1c893893b23961cbc7914173974605bc2c085a30af61ef44698a2f174504ee00180b1025206c42c0871b07022bfc56a8a6702761dfc0b98237117a4464b398af30e8e449c49d91cb0e5e0dec55741738b2e16cc8f98af2827706c458e85a325fa43fc92390d715e62b9426f91450b624e9c5884129800602c42c084f1108e04a45358b03163e2b643da877f027605cc57b84e70e8e56a489383d71276472c38c872f15660cdc3618b15274e4cdc57483ed0626168480a417388561674270857710d621a4420888b10f221dc0b98ae907fa57f4ab483d7165e2c520b9c87911161ae40b98b150e8a4cdc1c59553221e2a742cc8ac682e71cdc34b86190bf6138cb2b90f103c60f5c5598a8509aa59ac00c896e82772b6421585970b6a16cc57483ed15ee189cb198edb162904a62c0812916022b3c32b871b160a57a4462888b10f204ec57684e70b6656a41eb84e315fa4e9c57d892915bd04ee38d95e9118a21e4480890502762bf43598173221e08ee1b58abc82e71acc3a285970b6a11fc56f41298b021ed439e871b2bd2231444588790252296c31a817314be139cad483d709c629949d38a63125229720b9c8df11ba1c6caf488c510f247cc051813baae21472094c0030b021c6caf488bd2232230c43b88c511161dfc4238129027605cc56684e70e8e56a489383d71276138c8e58ad30e5e4e9c5518ad115960cdc31085a121c24ea20b9c59d09c215e41b59573132d04ee2da85b30a0904a600185810e3657a4462888b0efe16f409484e70e8e56a489383d71276138c8e580a30e3657a421588bd223215ec0b481751de2106a094c71b2bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f407684f090fb163c24d85b10abe567c2c984c52a9a4cf49af459382b605547e244f187f606cc0aa8fd68937267c219849b0d5e1ec427889fb183e141c5da44f189361ec44cf84f113de30fa278c37f0b1e126c3d587b308663a843d886af133e131460f8c39185e312c627871d0b36164c43e905b09e22d122c9c7810cfe0944344889711cd126e4cf89c913f6163c24d87a713822ed224dc49b27161ed224dc58f13f6164c4cf84330f5e15ac3d48c1f1872311c4cc8c2f176a313c5a292eb0a0e02a4aee839710322a2c46985cb093605bc3fb8947283622c24fdc99f13df0e0454549c986fa2a2a4e0cd31098a10cc9758d12816b161c05a48198b1e131421984a109524d7c82a86610cca2064a8849af86d64dd22c9c4c50866344c2c98bb4933f0dac1b49374847f090c11f49979dd239f40cf8ece931f16ec4a0497d8d5e12a24b6c59b16950f9e4b683e692f325b45bf85a90b362e2a4b6c5a30b5233da4b5c56b1281147666c851d0b8333642e0859b0b462dc226ac68b09a90fae4b783eb0059259e35a9235274e0fbcb5f84ef12dd251e2ce9203035525062c88018927701bc11096869253022ca48491589ce56a228ec5c10a392446a17862c920b477414e876a8033174400c49018b4614d62cf8b7682e305bc0b88b5e8007000c29a48f58006393a474c0032015238e00195a691bf000c7b748dd80063ea245fc00323fd22c60018c629097000c425408980060222343c0030d0d023e001808e912f000c549486d8006377a078c00301e11b3e00186ce90d3000c6c648558006376241cc00314a9209e0018d7a9037000ca1c48198006321a403c003152120160018bd28fb7000c67047ad800629f23b3c0030ecd1dae00189788e7b000c5184731800624ea08ac00302291c6600187da8a97000c2a5471780061eb2388c0031281126600184988e17000c48a4705800659ba12dc00304b50c3e001830e8923000c24844878006121a37dc00329591bb6001899e8dd7000c88146d78006447a048c00301211a8e00193468ce3000ca44465b800623d2043c003010d122600184888513000c14446578006507a08bc003022d1916001942c8c73000c8564537800614da31ac0032541044e00181128c47000c835461780064d222fdc003265d00ee001803a8bcb000c838433180060cc22ccc003210d15f600190b08a13000c85b45078006436227ac00321251356001909c86a7000c33842fd80061c5a136c6772c21070600193868033163c00c417385de0d4a09dc17116b1049e0a0897c816b05bc32240b18d321a7c6964019800602c43bf80190a1213d428380b50b661d1c17e9437224d02d600c84f5016209b405a8127000604ec563836500762aca09dc3ed047625dc2ce83fd23e65a22093c7a9016102d600c850709ea02c400193a0816309b400c858109ea02c405a81270276587c0b98ad916062c7c563842b0e660e4453585a32aa2461a0b9c5810382179c38d8173159e1a046e99107140a4e9c57e41738bce0dac55b8a590d02168c6e9413b8b02165c2d8961f0afa2c0c58f8ac715d229ac3998598824f02d4058826d0b02587c0938ad916062bdc58f8ac70b3613841c891c520ee4ad2093c65f0af204ec5808ad714d222c456240b5803202d42de8fe2816b02c413685812c3e02d456c8b0315ee166c27091c50f7a234c3d995dd163502d613680b12c3e16043d9836b15861a6409340b18006006428384f504da160405a80b120e213540b9861709ff1a9c1e4417389aa197c303817289ab15e427f43c9a5760d4a0b9c173119a1e4c3c7838b0d4e54941a940b5800605a400c850709ea09b42c083c920e202d2150ca650b462bf205ac0030af213fc15088cd228a41ac3a680b4854313fc87d817309aa2c0a0b9c7bb21f60a840b9871b23e916de205855d22ee4c722bcc7130c0e29b227fcaf916462b6c58291f316410bf699b85b71ef109b6001826d003213d417e803b18ad0bf600180190a0e13d49d0826d84da0bf400c84f50a1209b427f84ad00060b6c92088f5062a42821c1cb2707062cd227fc26d00ed13de31c8ba488ab0c842a1426d88aa16f43d980190a1213d427f817d0af213dc15c86b1293615c413694310c5a17a419095f284db13dc15c823d0d1609b482b94c489ef0ea425e84f68af30dbc059874f0aef15c42a044ff8032141c27a85090b7a13fca8b800320e202cc1b744ff800600642de84f50a0e41c487b85091bfa284c1c081e08163000c058801888ab00641c084550f6a000c27a817d053e360c7228c5688ab000c22a801883c317940f044f78bd250c4515445581621ed21f3cd170b3a34221e4c0030163141c27a93a4803302c43d58018853f05bcaa88c9a816753bc05940b5962628bc5324019803202c42de80b5053e2c8c00187b3163e1ccc56c8b030856139c2c08a6b0b460e5ca7a918711a2233c46681692aa2222c43b90fb158e15dc3c084f70dda1d3c3ed9127161a2acc1af83c92cae0c84b0d8b1487931a7c30a939c853f02d405885bd0f6600641f383c909ce16042f381c107fa16043408dd3053e28121e4c4f709ce16040e08455140a0a7c56785a314b50a7e340871b09ce160435793a707920a7c2d18afd072e441a14fc71b0b0247d44618877118a222c3408a65053e441a22ac45514b6) (ReplayFast.packedGroup 6 0x165c01e804f003e0074024804b0d321cec3c788cd11a643ec3fb817b039a0e2c2828a1b02de251a282c03d29ae0e1c28289a886e3238401e838114810db64e083a50092012c1b68eff11d90db61b6890711fe0db448388e110021ed21b6c581138200f402f805d003e007477f836d050f0a1c4f89081025e07221b6c5810d9200f44df837112e24c941b689a4920f270400e801f02f6012402583a50f46073247fc3a50b2e238401e8a0313ee2844506816f0b0e1f0247bce3b032e38621d2c9c10092012c1d248f383463c5a248c491214123b62de8f7c91cb239401e48e191c20e0401e48e58b0e2512470c7b1007a23841b489d091c33bfc3d8803d06f226dca97837d13091e767a781971d811d2e39d95bc8d031d241d18680857b16d415e468185c245c2320c5231d810b0e5668ffe807b2704320803d11e60e8447086811dfe0b0a340c03d11e60b841208eff06c100f61a7836506ce23b4472803d122e1cbc5d0801f003a012402588e102f216f431642c391ca0174024804b00c213c416182a904cd1416026804b0e860d0c282464191c2012402589c11dfe073201ec74b1dfe00f448788e106f623b402e805f0366012402580612a5e239416682b304cd00f6024803d009623844e083a59dfe18b201ec9c111c23bfc024804b039a0e2c02f804f003e00f447f85c30b7a20bc92c836b06fe04bc479952f11c90dce35592f8807b146c2cb803d1236013c48385b9226623dc34096730b061ef46e988d31226275c1b9890a807b00f43d5890e807b1ea4489871b2506242c39a861900c21b0403186410d2e19dc02e804d0092012c1d284f105960ac41bd936d007a1e7447683350a090e961bf88e5009a012435d823d054a0e943a5c36b11e515de99985770a2115962788a6314ce538c53444ef8b56168468d421fa53a441410f874b0d6a562c96795f909de15945fc4999a53a441410f8999027e282c4b34acd9d6211e480147eb817a1faa558cd3307020da46524a9f86ce2a0254ec2a915012a4e15884f0951710cc5454a918e5e262c17e4a8b8d220d4a53ec2d90c6928f61e58a3c94ab1a9cb614a45a63221b251eca3d18ae2b1a51ecc5706f60dac55047ebacca1fac34d84290962120a4c7c23d057252fc98088948b7f16fc4c7491d98d228f462a8a4515622d442d1816f123a233487d94d7188a32049c58c5a948b320c51e8c5521de55bc5e04a3d86d22ac248ecb512526451460682ef18e9110e221891c8dff150c37f84e72c06488a51ad1170541209e21b8021047e02a441346c98e562a6451a42178426085c3644a3781ba038474893011c7928d63be920b0e621644395807d0e9e28d2124c087049128d62738fd4916f21ac46888b69463139c3a782fc8ecf3f0c419456f8ade1d9a187c645061e199a488cca71221265e3168731132d28be21583ba940b1be46f34417940a502458285a115d500ae20b8fc70c0a00aa515cc650b5231b250bc14f0aa9284e0c8931328b123d634588f4940f101451e47ff8ffe3a3a06cc0d91d4d27fe3c687b48d0f1a1c2ce8b6e93df168c0d549c986fa0ddc3e88ab29383017c02e81b2935f03bc677499f8dce0b122ddc6bd0d6e42d21ccc1750b4210b41cc40398b6600e200cc5bf0b7600624ccc04b239d25e627386f70abe012c4bc87271f9925e62ea8940911b2e842fc48898f021c623aecacd0d0e32dc1be8bd10eba0de49928c588ebb1a1c2c88cb68d0f0e0456645c19c02449227ec9410bbd13de3a0872709ce0bf2278c9af1515093e368835281671cec8d4859b09c245ca03ec7b10b2215ac2af854d0bae170c2ed87a700fa0f9c9c590590af2093c5908b1d14da2b6c58780b311120f1c224424fa0b24e2c1278a6909ee2b5a127d0592716153427888cf10ee41741278a6715aa13de0598bbc849f41649c5854d25ca2bbc57d85f915562b441b3824f085605a41dd44f1abc628bc53344e3885a0eea1f3c65f15f21cdc590424f8a9a27c455d859b25ca2afa04ec365159101f603e87a70b2202741bc8c6d264a0df45f7409d80fa1e9c2ed85c30f6216442b6856b0abe153404e89990b520f9c67c83970e6644941be88cf17be21dc992905d18c902762af87b1049e25e42b5807d171a093c04e87a70bb6170c2eb85910abe153434c851d09e22d341b2871f066e2d743ae9059072a2cb49b484e289e34c9459682b306ce2d744f8845f0e5a43e4a7786430caa1a1c9af424f80fa15ac5c6807d0f622e2c2a692e5170d027603e87a70bb6170c3d885910ada15ac2af854d049e14744cc8b7317222dec5c68b8b09fa2e1a03ec7a70bb6170c2eb85910abe01f45ce851d141e1cac3be861726be1e2a03ec72b0b223a7c2af856b0b221ec42eb85c30bb61e9c4cf816909c202742b4856d0a9a01f4278851d0b36093c5b78ba916aa546c39b888d20b901f677f90f702fa117c39686550d1a0c34131838b07aa042c03e85c109ee11245b48b6b00d62d9a4cfc09d0b22157c82c837d165502763d385db0b8616442b6855f133214742d1859d049e4164059809c93331cac3be89990c2e3a7c488c911172526665e4962709e243dc77f941b254e04ac01688b1811621f6a9c81952a6513c65e490972c4d02765f28cb9013a161472a424f8efa157c262824f0c2e170c40c449b8b1e126c2d8855f2b3e)) (q (ReplayFast.packedGroup 6 0x4c94b1742bb8d361a7415d8aea8d2f2c8458e94a9162e1a5c9b6495d8816148409e495183224c721f6c3ed154e0d9455d494f95ee2be41bd8aa706d64eac55d4949872e05ca303c8d114f213c4ae2865f06fe1ebc57b45c187da49041c585c111a2181cb3d45c18b820fb4577867505b61e0443c83430e8643e42488ebd09e117061f68aef0cea49041c582db0f1a2bd41f385c0928f19d470043ed928e0fb457b4947957603041b38a78928b1ebc591836b03822b224a0c4e70dfe2a5c2bb45d38ba6200249fc68b0ada15a42eb845d0dd1077ea6981de9277227c155442f885e10c43db49378b3a5aa2499cf770316399a40cc59710321472498c4eb05d20bf2492c24127ee534c49d81de923f16f44f8491b85b627aa48bc91714562d3248bc5a312d923b60b78c4490072a8453e8aba8a831e9c3d488030a822ac2401d6a70f521e9c6528c990f4e150456387ab19422d7c4018c910962554c47685c702fa0a7c7ae48038f4e2b1c5af85b502fa326c14f85650b0a16747c74541aaa61c6c3d586bb0b2e1e6c2da85b3122e32544018c8d0a82231248bc59723e60e0455e480390062aea38fc5830251150633c887908fe3774ab4448b891613c41be8bad01820e0460f448b980a122c61087a706f6307a245cc171236307c3d88541182a166c48b8c05066e1c7c60d848b0c4230622a0c9fb183e15043d38c208a8315044fd87b1183d150648b8c1b0e6627ec60f854111a2233c44188770b22139c3959609183115062a089170e66595460b4541982616c42a095fb158115066098c1b13f6307c273807d182e1a6448b87331672168c3c788d1111657b41eb874f0a81246e1bd8c04922f30743d789fb183d244e27387270aae05fa487cca7172604744cb434f869e12f4ad2490d9d8e3efa485d1250f222c4a483c1612122540407393e72be5188e18889da8a8316c42a043c580c60f120dec2e10c460cbc0de806090eb0b64397942f10ea206a47fc74f10a91b0e33b871b2bfa0f7c86786c3113e0ec4a9548ed8b96554a472c61111af4ca4278421f87de087a06fcfa701be395a280c40b081e40f2237c6650cba03ac2cc41738a0229ac472850114d625dc2808a6b08de22f482d88d714da05cc532936b0f2105ce0b987810a0229ac23788bd20b6235c53683952b8a12cc39d82e111d914062808a5713720ddc52948e18716493a280c5010182294a385d1fd0e6242aa280c7b105b2299c159836714b214043d78a688b7b16f42b2c5d10baa173c27e45018ea2299c46b8a6d14c615949ab838b240d11be2378a5b14c61c8411b8a6088df235c536878311c2298c1bf8501084a294c3c08691048211bc52e84330ce21c2c84d8a6709e209e4532446f94c619f4390858111fe1e0416d952f0e5e298c0e781c503b611bc52f84f70c5e35ba237c1690d22235c53690e50b4a2344466888321f617cc1e3890708de109c54a8a60920f02ac43f850f0ad215b402441cf848254bc0e78a49151923fe920838b0f020b6ca97872f0cfa1c842c088d714da23fc53293b914be1cec87288d111b6220c53485ed29b61cfc2b583c7038a27e443f95b091ff1e0416d88d714da1e4422c89b511db29a427b8a5e91cb0dfc52948e1a48a298a46bc7a714d60dfc28084252756294a026c04d0bf5007600e8a908b7f00742df4827803a209a27ec01d09f9006600e8018847f007411f43eb803a0faa461c01d12cd200600e89408f5b00744b54017803a005a3c4c01d19d51bb600e8f8883f300740fc4453803a114a173c01d05cd1a0600e8a9a8c3f007474445e3803a3a6a28bc01d1d09141600e8e0889a300746c34349803a0d2222ec01d1ad5113600e8bb8886b00744c64309803a0c221e1c01d0f590e9600e8a0a86e3007430f436d803a268a166c01d0dd90b2600e84d0857b00744ca4287803a262a11cc01d131106e600e940482f300744c34153803a260a03cc01d1301018e00e897a80c300741e1405f803a25d202ec01d12e5013e00e896e809b007421a404b803a0b22016c01d0059012600e8078807b02440bd401f8e3619dc3c488c310ee231443c888b0bc61a5c30c890d24261cd4a959575003e085c3638151084e52d444087cb04ee06e40f5401f8d2e186437e93950d8d007600f803d003a017c02e81b3009216442ef404980fa007a01ec04b003a0134470803d00be017403080630092254446b893f12c64a0c15e82388093165c025801d009a238401e804f0092254449f86990e76054c49b89450f1e1654468893310f2286428b894f124a22944a4415380961e340a9404b809a2384027804b12a2157c2a186c902f108e64a78937128a08e4340893082f301344ae867700be017403080630b6616c44b18945126e239487e401d9dfe017c02e81b3003a007e026803d0702257200ec01f0b2201344708951007a017400e8061264a4204166891f0566391a00fc05f003e04bc01e836f147211749f2404d874a238402f805d009e013400f801d0092012c03089c1120e0db428d83710b7a171c2e1828702f207347be83a90a0a314c0979325059a11342dc4505807a013c025818724090a1e1d285bd06e2270401e805f00ba007c00e8eff050d0dc61d285c3074a16f41b68907138200f4027804b06e229446d0858714450dc61b8890711c21ed41d2836d1382) (q (ReplayFast.packedGroup 6 0x10a62de847f0b2209dc2148b2308d610fc25b844b0e8225e4893444b878e05cc57c8b05089620dcb3944b788fe15ac2c8827708522c8c393846b2446280458285832af511fe2148277128a16e2214c591096210a4235867908fe1d0427384b721fe0dec554865b047512de25b859f160512de3a0856b0e4e1a6c15088d1108221e4240961107ae184437b90dd2cc6171c2e58dbd022911fe2c884b108d615142a08af721ca4b4c4688b1510f21cfc23f86b7096d151613b8a008a8312c4235874321fe2bb487f90e525a6234457e887904da184434d8429108212041eb922b096f599427842778f5215042c88b1f096e165c258846b04ee13c42d98af50ab620f487d85448ab7165c214869b09020f5c1ef9057162509de13b85b315e909de3ba859708521a6c33c855b1626194c1ef8481107e20ec867889b219609dc365455b8b2e1d14359847f10d615168e68b008a8312dc2c884b108d61514278855b0b2e10a42a08b150c4e16cc57b45418d76165c214874508fe21ac2d98b0302e62bdc49b85408ab711ac258859708521a6c33c85b302e6156c46288bd108221e488c84810d8e0f5c30886192b5e2bc4b398afc8ab71c6c214823715da189c57e836b0a830bbc2a0454582e612dc2cb87eb096112de2c884b1096e151458f87350cbe0f5c1ef8af70abe24522a2c1730962164425b877f087e156c2d38af50e8e157c27385450e6215942bb45a78b4e1facac0455b8f1a19e430c87350cbe55a41eb83df113e21dc2ad854d06fe24544a78a788cbf19e430c86fd109e55a225bc65f27122c4c58a871b096e24d42c18afc8cbf197c25b82b1046a1dec214869b0cf2448444e905f0bc2159a32fcac7158a150438d84f1126a160c55e45918f4e1ebc2c88b211372174e1418a828b2312c42c882bb0e560a0c15089e1111917362e685d2896312c457486c90d1a2bac32f868d09622ba457580c10f222a92346c4b115d21e3415d44b7aaa613c2258c4b115ce0dfc53b84b715d60dacab78ab88c0f21e444944b78db2452a258c4b70ac612c421f837b154a1cbc27386f70b7a3f3225bc7a915d61a6425b8adc8963165c56f827315d612c42d98adc896347bc3908ae088d711ac258860715d61a343d4879488d712c456f84b108d62b7445e91190d1a59cc0b9446b8962181c575868d087e1d1c2d9855f0aca139c23589408c0f11f434684b10c0e1e56573871b046e2b7a303c4b10d1a181c1bd8aa48c0f12c4346860715ba1d04273846b8cb611aa346c4b115d21a34364c7af15cd1a362588ae90d1a2a9436487918e660a8446788772cae1b663108ae08d9312c43d38aea8d1b12c457482bb09622ba4060865f8d1a29da303c4b10d3212de2e28ade88fb22f43dd905b08f90a8630384b705423582303c9490f220a8434c879509e21e3451a84168543181c150968d0f1a105a303d5c50e760e54892828315ea29e42e087af154e0dec57b42a18d321b241ca8791224a5a342cb8813054111f636c86071122197c44e869902e60e5ca7891250f2211f427895ab0cf219dc46b447d82e616a4239827508fa07044ec46d98c0e224432f889d0d321b644498173072e59843c88ae291231a64b46967b0f1e13c41cb82ef13b91b6633b86791186167c46b46078d32224430383910cbe227436c88930cf219dc461967f11af2b3c465d38b1605230e565938b15d1224e36395ab11c9181e3038ab8912312dc34c86c90d32179c3ca85970f22449457e88139602087c1f78999294d12de34c83ed0e7612da2f3c78d0bcd1b663c88ae32cfe2bf2364d4f102e5197e34c8173072e5984a7896c315da2b7c34c8173072e1e542cb8791095e0a8410f88c28adf15ac39444b7abba12dc869428382e61a5c32f828306fe2bda141c3970d325b0c1bf88d1102a197c1cb8697050618443468251163e0d9c3648ac70db215bc39489c88adf1e042b746d985c21d0c1978ea903c60e8444884f08cbf1ebc34686970cbe0a0c57a85a90c22349c46b86d911722b9c0f1931e8d2f0a0c34b85f51a4e0a0c34b861306fe1ebc58646978d1a0a0c308869711260dfc3d7881291272b9c94e8b1290272ba494e8b148d2f1a5c27886ef82e61b66b3090bd24d51a5e34b82830c224ca43d7837f161a184c58a46c984a20d0c4e446978d1a0d9c87c8ac4850719ec159801b1136416c1418607acc205ca141c949050619ec159801b1136416c1b38cbb2cf61e4439d847d146a2ae41778ae288fb0fb456e86d915e10a0e128867b0566006c303868d1136416c27883952b8a232c0f188130d3208bc141968d0eee1bbc449847d0d2e0dfc1b383770d921e443d78b148c0f226c82d84f12b8a1cec43c86068d93441455c8aa523fa1e043988bcc8d2f242c32f910515cd1a3634b86c90c421d442de868c8d931b043c687510f691a5e399867b0566252465d468d8d1a0d9c55f468d8cf60acc346837715551a36399869908be247c396868d02d20e2c5688cbb21a6184469388d110f24484570929d15de28bc57d42bb8f4e16f43d887af163a2c844dc8a87056619ec364869705761c7458746978f5e1e9c3d886c9163a26e4543867b16420cdc55a8697159243e458784f10c42246c49d46978f4e26e4b1742bb85761a5a364c6c907cd0aee5908b1d12c62c3c31082bb26d9258e564809d156a) (ReplayFast.packedGroup 6 0x91c108c78106f611f416d84f70cbe29e2044d38b14ee16b487c805d0b1e17e49c58a850e422a040ed8089119a16b41088a790e7617843bc84e111560b3c468887909e20a044528a7e850313c402e858f042229e43c081db15024e2c04488cd21f623443938de10e7e1ad417e86d900f20e540b4869305010226aee914514f249dc53f405d8bf2163c0ed80890f660172044c5970b3e53cc53b405d80ba29cc1b587b1150901762c7805d14ee2ec41e983d1078e22ccada86af08662a0c39986890f021c141a98087011213c412581530d7601bc353802d0f1e359c17488d10c2218fc301888305fa4874395867d1509017654185e10d12076c3bc858f085a1a9402e84d30f62119c54283c70d064b04468888311024874116861514fe1aac1a987810b59017633784510d4a076c2168a830e3a1ccc2f087790f622a1434192c111a2233c466888121f6017453c84e1152a22b41aa82cf06c229ca02ec4370cde19ac2c7855f087201741b044398e3210e2228c1db085a2a0c0b48613086e1ec454292c1119a43ec54a857f14f2137c2af817b0216114439787d08c2705a40ed842d15061c742c784d30f623a8454294990d064b0446888cd110643ec4738a950fa2198438c8a7884870dfc5918283163508fe3098cba83b729ec1bf88ca80971cbc76586910e5e48e40258243047e04ac376404b8d2248e4135826f03b602a4055804b06d911f623e868f0f622abc214938b15451a3e2ba876a8cbf4acc1dd45759ac22aa423e8aa50e6e2ad43478ab30aea43f433e8aaa8aeb1a3c5598aa90b021cdc55a847d154a167c21683952cfe2344466887921f615d4557948105621844555865f0c2615ac3938aad0e7e0fbc3b992090a92137cb3b80788aeb11f45528aa90e6e2ad41ca868f156659fc46787770f662474399871b06fe29c41208aab0bc21bbc0b48575102d1bbe23e8aa50e6e2ad43d9891d0e661bba3bdd2d701520172377cd0502e51a3e39b8ab508fa2a94347858120b21bbc538468f8e6e2ad41ca847d154a2aa445b967f102a233487d94bd02d2545c0b9926b14e111f62de8737156a1dec557878b154211f4559828314e21a3c12087af17422aac48e870111c24a7a23ec78b15421dec5578737156a1a6455487770f2211f42c18aa3098a2aac2f08795154e1cec27095dd11a2233c45682cf0f760f1c6958c0108ca29c41b0892d10fe29248c6891c8f771cdc55a877b155e2aa43ca8aa72bba2344441879108fa160c5518aab0f162a849a78aad0d6a1bac3e8479595521e4423e858315461e0c3c58aa10ef61cdc10887b48f231c84555446b88d605fa23ec77b155e1cdc55a847d2bd11e2e3bd8737156a0dac55983910f5e1cdc55a891d155e01ac555477b8ef61abc3d88ab30f162a8c375876a8f171e2c3d9891c8f172aa439b8ab50e661c6c11b88bd20b653d40b9477b94e21ec41bf8ab28e6f1e343d387a90f562abc55587370ed70f2c5504737a1f22ad427887370d661dac44e90fb05c20e8c88785970b6616d41af8aa7154a2aa40b4952c8ed719d448e86212b591cde33a891d0c422ad439b889f2b591cde556871d219e21dc77a957c8e6b0dec1b2841b0f162b1a38bcad908522c6a37ed26315291bde30794c90c1501f6a82807d1d0d1b662788a9315391b2e397864516611b2606986af0b311b1e3c689168d771b7444b4593831e289a078c0ef01e1140638e90da84930244124446f82c6164a230c3971ad108162c38204883f038c20f44098f0211821c6c4090719057e0af884a8803100428044558cda11ba1f7c7811261087e88283ef043e1152346c14f030a55da29ec66f0a7919e60c78d1e860b457418246698082337a044d23b0111197e557891d156a4d5c555432b8df20caa2b2c6910efe34c430b85b50aca553209dc18f1b3240dc2e585dd1aae383c0cf866b0cc21e042548e0308f604ec5b94287850e18d20c7c18f0cbe185c6618781053f0e040b8c29f02e1197e0c78d990c2d194e2af86fe8c530a348b2462789261dac2378488801f146c007418f941e37bc0c7417182e22e3a303d0a926e5063e0c78607031238aa303c18f030607242d38e390bb63da40a785cb0bba287c063819b12b9169e07393d4831f3b4c0c78e408b2301bc6f9457784ea09ec34a8e8c8ac312249ed4423884608e22add5450e86237a078c0f10e2e0974198454582e62e0c2c38b7a889f4c2c8684289a862501c348844f04ba122414493da8a83053c019840b24f11456314930e823f139c2bb40f7844e106407b811e896f3bf476a81991d9912c672d847f88fe067c0cd8e8a88ff3a540d28f1288d71d0427388330cb62a5a108c7270f021d0427384f70ac220cc91189310cb6084454b920907a601cc5ab863d2b251136226823d0d2210ec13580ab03b60122172c74d05ca0bf2225c44b0cd21f443c185ad08d300ec1d1815320d1112e3a8878308521b0422587b50f0611a430c8621160e2b443a286b30d22159c3bf872f2a5e024440344698d3619dc363889f0f060dac16c877f05d61d249d588030e6e27ac2b3444b8f0614541e5837b2ade2a82214c67908d612c434d859104ee10a4225847f16422c1438d8583046e11a44628607162d11fe87f8b012296188457d444b8d3619e45918b1f16061cccb2a88d110f21b1c30c88931629)))) (q (q (ReplayFast.packedGroup 6 0x1fc407d9518800338a40a88e210426010487b80010a363dc45f98203087103ee4a98337124d0006205847b00824a9c70d81a50a42000449c91fa818f064c0624067832a064c7094027818a172c2ea85db036603d407380d72a0a16440dc834d2a02009c06380671c32064474040c79e0e064473a406780ce064c716406780823d547068213143e43dc4f980310322111c785806708e63c0c80083f0804f03142e585db036603d407380d72a0a16440dc834d2a02590c54b812f01fa031c0138932818f38640c58e98804f00a40638e610426009c07d40c7852a00c40c58f731f16084c0a8840b2172146c06340fd9f0e062c73a40fb818e38ec7218149097e11cc23c83f11ce1031e14a80310316111c7c58f1701e6054420584bc818b172c2ea85db0366039ca82859103720d34a8080c5209a55ec80d8e7b20123b0c0a8840b04261f3c3f780c72c862a5c0978d791ea203ec4a540c78b96175478640c5aa020d34a828591037206cc06b80e701ea01a42ed85d50b960314063964301fa049c088817d261641a2093c74f25de0cb207ed2a7024e03f40d481a71d1903f60a68ef720263ad473290171e7a11eca1d80fd0a4241cc09c414d829a0ebc71f8f3912ba4012093c1271df63d04812900d1d72408470f8ff7006603f40d285210816084c8fd40c78276110c28e84a5018e2a5c097810f00520fd46f282e48887031c54b8606818f333c6c28e5e818b172c2ea85db00d210240d980f501ce035ca82859103720d34a80846709c604346678f690b26397c063814d0082084c20580c50a3a047c21f9507006600c471540c58baa031c72f85db1ed2172c252935f2a96047c06292e910ca15da062c40b0b2601045f98e6d296a46142219169056239040cf80c4821b172c2ea85db00d206cc07a80e72a0a540454b812f021a00a42ad84a50aee009c1fa45778b961ad4254866f06c2450c1d4455b8dfe1472271c4730cf22a5c329851c88cf172c2ea85db2a0a590c87b84670f6210e2233c7b50a22080e9c583d480d3172c2338591069a05f4a0d910f040601a2233c7a70b96119a25ed50728a23e0a255ce97034a3c52233cef118ad10e67bf81bf18ad10263d78743081204bc39383ef18ad102620485d521ee176c0d995050b2206e421c925a829b05440a68f08887303d42ed85d50a9213aca0d817d26620f0c7bf44098baa315c2ed80790a910d362ea834c869f12f41a78b60869b172c20481b301ea039ca82859103720d34233855b0efa10e2233ca1f0f5e315c170835f06223bc43c09505095620e4489851d094a3b5c1e083f488731e0462b440982fa54042c8834d2a0a06e42e587af037e3dfa1a3c32120d1077e12094c7048206fca2194cd01da06cc0b192fb14924f541ac81df065e1be438393b683bf23e418588c0837f06fc2b58438837f06fc1a3826908720d0c0ef41bf837e13f21a3c1bf09fa0904ae885bd037e10e4ab7843b0812350c69f8781068e54bc47c81690e221254a8290f702fe12a41ea851d08921d741c28381197a32d466384e319950e165678adb1596138c56a434784d2077e2c881de8387590c1b041bf8bba070c21c8781037e564c27b8439038609a41a3872906150d1e21c81c3037e09041a384c904d234fcac983612a160e148898d96868f09040e18439037e564c1b095d1087609a4b1192a71b2d06fe21c82412ba210ec204826913ca06fc1b0880106860d1c1d2888504c61c5c10fc37b08f9070e3c0843904d2089421082412ba218f439f843b2ade17743b284670e2a0d8408b90d10eda070c47c87150aee087cb1194628aef04b41d2841d8a3a36720e1c781087209a411284210482574431e873f08761774400876508ce1c543b68d3f06163ff420e81c3065e14dc285d42f0a21119e11287810cb62912228c21304163faa19ec33d0d0e32fa225cd27278206c221cd56f0482574420487b487f354dc1d88be886bb1c9c17e84f30ee509667178f211e5a096478c435583c2142c5d54315862a056ca808f390aee0d541888f30862b05f487c815b2a023ce45248e3904ae590c278869506ba3cf4442826917b20e045da85cb062a117c3d38f51224e4d7c28e435d82b654041d88f3886ab0ec479e433d8eba16a42cd8b6485bb19047474127808631fa013c021004e1d3c093428187521af4ab3832f01121ab2108c281042233ea140c3810af1084610880c103b60df42bc421199fa1b1c1bc857883b7076c10885a30b522f7a108cbef0b3a2f920edcb37165a166c595408985324fea033cf071de63be47168f0b144a102c10980312a0d017602e8a8700ce1eac540406780ba2a1c2c787a71bc2019c53b87a90b6a0fe454183c70bf218845378873113e16b4ad6835c80cf022402e8a8708e6076c3a2806683b70b744ac406780ba2a1c3d38a8500ce0174543836b06f629cc23e865b02a61e8c857406780ba2a1c04480650bf211cc360858f0f521e9c5418a850c420dec225895908fa12bc39784fd1d965414033408980ba2a1c27387a7150a0dec01d847c80bb076c02e85a302e5017602e8a8127162a146f0858f0bf2022454187332bc6210c31092e5067a0f1c2a6847d1486236a044d38b150a17e42f0805d150237840ed8089085a0d5414084f105420844468822d10f50d569c585ac8503076c216805d1502) (ReplayFast.packedGroup 6 0xedc05281791fce015c97f83cf04c217ac7ca40178d6e1ac435e86650caa005c7f0805301ae372420985bb07e60fdc2438fc9076a146c21f853e81a302bc75380db1f4e05e402980d71b9217d491b841301b21954332848d0b761ac41f983f71f92121c01283b50a3610fc07b823901a103de7e48ea701b63e9c05281791fce3edc06f825104c23e5412981d281bf029406b908081b302bc75380db1f4e02946e480f081a314fc7f040af815e02946e48288815f02940688fc125d60364052808301ae372414b80ae81b302946e486550cca158414e82931f8203461d68fa6814b05e410180f703d61acc72b80d901be03847ed849327f23e6c14984d7246e17344948bc901ae034403d86630caa01546e488052cea0b2c128843f044202947ca81210fa507ae72b80e11fb6080c07b80d901be05e406b85d70456557c0f587470f4a0a4426b891483d705e406f8e5701b203847ed820301ee3f9c92987a901ae08ac7cd955f049207ac3d385cd00a6015c02a824d246e34bc680855d10c220343158721051e13144d091ef1a1d0a3e8fc8bc908950936209931683d707ac7f342499fce06c40f5c7571f6e089c9f4905281ef07ac3a88e5701c23f6c06c80df02f23f9c06b8dc924a608ac7cd82491f6e35b41138251059609d4149950b049a17ec12d852f1f2a3f4c0db933f1012203c3fe883503a6291c7e480f71e55093672b80e11fb605e402a91d9246e09349818860849b014c02b855c8493037c72b80d901c23f6c0f583350bae05e4ac9915b03a20a44162920f075107ae06f8e5701b209242e48f9b01c23f6c6b68fb7058a09d402a94f91f2a06dc0f5880f106a05e47f3805300ae513492942499cae03847ed85cd20b21ed2115c21b0ab1080e06f8e5701c21b9c7ed417982f2080c7d380df01b6501c753420382f20dc410141798406092475380db1f4e0b9c10182491d4e036c7d38dc9049a3edc06c8e5704c23e540bc822b04a2094c9718f9b05170a3c078425384ea1fec3e58c511f360a2c1d58fc0849b092475380db1f4e080c11486e501ae13ec16542498492037c9758dc901ae080c12480df049a08f41298331053a3302129c24901be035c8a4424d847a020c6e4824d015f0cc4057424d8d6e420a124c2031b920924348824d091213a2126c2030dca50640bc42498406137424986e50a5e08a42108471051a0b9a101cbdb032209241488fc104062f6c06b842309f909267ed80e11cae2f6c11490c90dc62f6a115c2f705e23ba40ae8fb684070eac7db41919fb6037475341658a5a23fa0a6c6c1296504be3b0876f0921041635e824882071d143bf83a720ae0804994956506520cacab1850928c103d639388390e8621b43b940eb8d9a1b541a9400d8b8e177436d86e10dce11a4444812f0bae03d447c942f01d636741fc814d02ca375c5f68f9d1f663c746d58e9d1b5e3ee4207852101b624e45c08b8523f61f1c3aa8753001a041408187dd115a5af405f41658bae04bc44486e70dc2177407a88f9285e1b6c0758d9d07f2053479a8ff30a421ec42e885451fe905361d88fa31e363b9499a40eb8f02476c07586d70d9103d626d84d901e904e63c082cd049a00b2097c12f069604b447c412f8bae0af431b8728824f08ac5b140fd88c603d619f83410091004607a878d013a03f419a85bd0f62049c1b2836708fa1cbc060888d00222a02093cabf00222b0a087c36508f903d607a80fd8f1a027407e87330ea20cd487c84f12b8a235441283b305520ac4aa282a7021e1b640608b1a821f1ec4542824125f6574207ec78d013a0cd41bd847d06fe1c6c0b0873321f213c4ae288cf11aa21dc412875b0766184415380fd0b96077a07ec2a7067e43e419a85f90db24b9c15e8a7f1c224bb485740f581fa11f43c6875105b203d42d640fd86ca0f9207ac09d02c20cd40608ab10e66540484880fd01ea2c3400892e716362c5434586ab120e1ba4278861102ca571207ec161066a027419f80c12a021ccc1b58567002219f49738ac315820af434586ab120e1ba4278861111b6571204ec0fd013a34840b9409d813a0e2ca72409d813a43e407e410d857a0e941648b1d08522b6a07ec4f1072605ca04ec47d0bce027207dc379123901de03b8172818f05cc256865b084901a62ea80c702b6058c07d80c702e617740348e7302b605a42c981551c72051407e85cb1cf503f606e8f9280d31774063816902aa056c0b98069030e389c20585cb04a6287a07dce771c52061c0b940c7818e066c07d85dd0b9639d207dc0c70332066c0808197008617540b4816102b6058c03985cb1c5a287c73c8e671c3239ac0628e610426038ca0640c78baa05540ad81631c3638dc0348e3929461fb441a88630b9638ec2c585dd1c6a10fc2058441142e38c428f85711c6503168c592dd27d20a4434586fa80d338e40c38e1a80cf313c05e8cf4804f01a423f40018366039c2e580270002590c54b810d00ce12c4034c1a7035206847414067836603d42e580e700d2176c2ea802700022a5c2ad935f2a0a16440dc954d094a04bc08780c5077e1df439588bf13ce143a000c0c5036603d4a828591037200040ca81931c4d00060628195004e54041a695050b2206e40d980d701ce1024062806708f601042e585db018e38847148e23042605440008e1d033e)) (q (ReplayFast.packedGroup 6 0xdf487d88ed17a9036e1be8bea80cb16f482c80f10f6216f406d87330f5e17e40328bcb01f62eccae288cf01be2efc22f872d05b6195433989eb0c2203dc5fd40df81b603c43d880de81f743e45e540658f620194078c0db01e20e444dc8f3281e316f482c80db0bf2538c078839700d503c659290f91651037e1bc8a8081b703643d8806501b603643d8837d1585036e06c87b10b7a1ebc06d90f901be03c41bb8c0a81e3037c399839506ee5714353838911a2233c441881510ee41fc63981e3135a26c4637871d0cfe03c430885ed0bde37443ac81cb038e0cec20381ef0f962d3c05c87b881e34c7c630926b169d037e17082510e66117c39686550ce60e2c06f80f111b6184407b837d162103de3a6860b2d5e188a078c7332b8a4ad45a185a31869037e1288c3d1a3a0e243a681e32d5e183c30594ed26f5036e06c87330f6216f43d785f50d3e036c22f872d0ce60e2c86988cf06fa2c24225891a81b71a7c39980df01b60e5c86988cf10ee595c1be8aae81bf0ddcb1240db972a4d545a740d986fa0a0a06ac0d509de338c4808cf481ab2e3c29a8baa805f0b0c756802e81a31e0417083610cba19943378599095102be00987b4814f05cc053837d1665029e0538ba702e6030407d40a78d82004c3c187b4814b0e740ba8eba814748040c740a18bbe144c41785b881330da40b9406580ca01c61b4810e80cb1d4400987b501820da454f401f943e172c0e4401380260da400f4013803e1d2400987ab0f4e1ea40328ca5194201c424583a72aa6556c2cb85b3192232640b88c9b085a2a54435888b2bfa040c5604071803e004c3d3806516be1eac65085bd0efe09d41c982b100e2026438c8c56813332645af817d02e2326c2ce89112a3a3dca038c0130f4e172c3d1817d02e23d62032c381003f1d2400987a70efe007c28d8065158e0dec4014065803e1dfc38c810e803f05cc00987ab0f4e1ea41f6801f00e2026458f8b1b1606554430c859d10ae0194574409986d6007a038c7a70f561ea400f836b16362c540b98b032aa2028c0328ae910de13c4081955280cb004c0be87ab0b7a1e9c2da95531f1e13c402982b10aca447200fc01307da05cc3a487ab0b7a1e9c3d48ac7158a2b0c20d8065003e2b043598071157209dc55b8ecb29961bdc27881e3017a0e4c158827f0f7e229ca6f8abe80e3004c3d38ac70f522b1438d8173157a58d455b85650b59007e00987a7158e1ea4562877511e21eac56188ef0d862ae41bf85b50d7229cc00f856500a5004e1d18013066a339c170835f0222113a01cc303096223cc74c40138026172ca7d4013a9f60e8c04c8fab00e23a743cf8013048e0a941a38f1d034611a43d380388027171c2e18071013211a41d185bd0f4e02840098039895a05ca009c5b31f6a3a747d88fab1f6603740d1840b1e3a4a9ca178075028a3b7464f8f451c92111c509845700263ebc7d683b900710286038809907461d8c2d9879b0b6a170c04c846907461eac2de87a70efe0d7c0b987011e8e22fc95e80a106be0ba438a8701077e143c914868080e302641d180af014a170c2e385b50b66223c90080d501a6009403893fd014d02960528ef0815f554c95d9587013216d477091f8814f3d5c78e8faf1f563f3c7d98523014d026623487a927b20b8404c80af01a647e495c40af85c20e8c1af84690f521eacab79139074653ec3cf90bf0b66170c04c82e10e924f649eb82330a323cdc10e815d015e41b49149224815f16f428840a5aaa60264900408f8336067c74640879d6e065c79f4055a8360f0a029c05300aa2c8c5818ad908562b1c2c0817302fa168c0ba839d0de62a542bf8af709be1bc437a839b0abe1e4c27888cd103a22d41188a85010e171c2d887170d620ae434589190dd2078c10086112d8a2c52043cd9f023e1cc4988405580a62c0c56c842b158e474c3bf87ab16361c5c42385b502e605f40ba805509e21a7411a836508fa1c641f6859d126e366c86140558f565a9438b40538476160c1fe4017814a005c0c88dc90c2d005e02a8053002e3e6c05280d71b92036432a86650ac23a9c06d8fa704360b2a02ac055002e3e6c0528dc9047a021c75380db05163e9a043c29b066250c202ac053002e3e6c0528dc900aa3a9c06d8fa704360a2c4d94055a80e029200bc0af1d4e036c7d38017133e02bc75380db1f4e029400b805504fa3f040298dc902f226bc7ca80d700ae3edc178825104ca097410385f5246e121c19887a10d7d015e11382ca80ab005c0578ea701b63e9c05280d700a60154130929680ab014c00b80af1d4e036c7d380a502f23f9c06b8f95120620243fe80551f9217ac0e981d504a20bac16386a90996470202acf951206203c4088053015e3a9c06d8fa7014a116c23b80d7014a25fc239841908b602bc75380db1f4e05e402b8dc900aa429c7e9923707c60ed41ea4055a842023a029c0af1d4e036c3738fa6802f02bc75380db1f4e02946e480170dbe1b4c15c808701bd005e00b8fb701a209d40578ea701b63e9c25780a500aa035c06c86bd12fe3f240f8880f109a014cb498fe080a702940bc8fe70eae0e34a5b8f94802f02bc75380db1f4e02946e480f1015e3a9c06d8fa7044e09d405281791fce035c35e86b1002e3f4c4bf8fc900a64cfc0da81b725c23e52029c8090f9a) (q (ReplayFast.packedGroup 6 0x6347ae40578b86172c007818d1ebd0076032851b0b96000c00c801d00ae102c0318f0f029604f2031c18d001d015e81b8730803b01942e580191471003e03280030b8e172c2e185b30b6200642cb818f1d4a3f647ef8f610816003c794853b1fa211e45b981b716ed003e03285cb0032171c7ec85c31fbe102c7b0800f0007019400c85b10006007498085cb141d000e032801d0006171c2e585c30b62006481b8057206e018c29c853300ca215495d8c5680c7019481b851b00c63a447ad8f5d1ebe28dc23c8823087e03cc0918f0f029e1cc47674063a06e018c273947480c7061c0b7816d0e6246fc95d8c8e803b019400185c70b8616c400c89652836007403a882300c60214524810b266201345ee408580ca16c42738823087e05f412385c70b96170c2d980190a3620cc2888085022202845e185bb060a0be47b3812301ae47e45fb408580ca05f40bd808511ba02ba03ac06512ca172c00c816b00ca000c0be85cb003216c403a83a11511018e032817d05b61cbc4b29259025613dc03180ae80eb4c0496480678216098a031c17d12ca05ec964809128e1007603280190b96171c00e800302fa43dc4b285c30b621d3c58c81cb0e32070486e93d707e500764b2853b193e04443988df705f24b2423c8074800701942d88003003a019c03189650702139c47f8379181d019e0328c290b0e30aa031c065003a000c2e385cb0b6200640c68a0f206e28e47ae93010e623a4423c8d5d0a7214cc031865b00ca0b849078f7e80c7019447f8374803b01942e585b10032028c09d801d00af3df43988a38803b019400c85cb027605ac032941b02d200642e585b101463a9409d80030b66165c544838b003a098c042806300ae01ec033838718223acc604406780ca019c61c944f222901ee0328c2b070e301a02bc72f0c8a145a00ec06502fa172c00c85b101462a241ac8ea50276000c2e385c30b66146c524810b17ea0c340bd807b1fbe3ca4205814b003a1cbc27a9265185230ac61680c3040a12d43ee401d80ca29242e580190b62028c7528a891caa00c42e18fdf1e52052c2e3830d17ea010428d90951f6a00747b882130c85000e03285cb0b62006402b80a300063a9203ac731038d000e03285b10032015c05185cb017a01d40b4816d02de3df46718c8f00060e1c62f407580ca006402b85cb0b8601d421f8f6121ee025c04a925c812f01940be80570b9600642e38fd909ce292404b87988277259409d407580ca02e405e80570b8e172c2e180190a3601d20b5c731012b327c13140759b8a3f647ef8123029e052c77387311e51015e03285c70b96170c2d880190b2e146c04a838b00ae4a4c46987f700ea074c0b58169193e29240d68bc3017a02e4411843f024637e20b5c0650b62074c98085970032172c2e3809500ae4a4c46987f700ea0e2c2e1851b02d602f405c8823087e06340d58f5f0296048a0b5d29311a61fdc1c58e91035e3a8c0b5814b081645ea0e9c0650b96006450780650b2e00642d885cb0b8e025402b929311a61fdc1c5816902fa06b413180bd1046119427380978a1a179203ac38b1b7a01d404b8e5102ce0b8c398825e82cf29240c98ee2812f025c1864075816e4c040d6818b1ca1015e03285b30b620e0467a805700ca346c3fa83cc80af01942d98d1b0b6233d487d881d073232a43c0871918cd007603285cb0b8616cc2d8801907521e0417081d3003a098c085817b012213dc057401da1ee506c3a78c9f01de0214524949900c600742a3807502ce015c6a2846282cf1d3c3d9845d226e0fa40c0407580ea4af40b383f30dc64bb20e9c0650b660ea417085cb0032283c1b080ef1fb9025603285cb0032074c0ea80950726243204ac17d00ca172c00c94cd0129075603285b103a645942e585b3003207540e6896502fa506c87b810b005a024403282c5015e4af492087410cad024636886dd01210756398878103a9074e03285cb0b6600640e981d50f021cc41318c9f20c507560be80c1121a36d439841d380ca16c42e581d5073e171c2e180190a36076c0e6960714923b7c0198bed03a5076e9809201141d075603285c70b96170c2d9851b03aa292c52781d283ab16cc2e385cb0b86146c2c38a21143a074e1c98f9f1e3e3eec7de82ad055e052c7b841cb85c20e8419641c7993e33520dbc0dd08f250447648b790fc209cc6a0419180ca06445d341b58b6616c42cb8587119206d487587c10f7a231c92285b10b2e2e545ba87b325822e5a0dac58716f210b42bd87bd118e49145cd41a387022e3a0c8c06506d207045af41798b0e16ba0aec085037d048603285ac8227044ca81410f9f163c2c0c18e7880bb017453a41038c4e241207dc54b02f503de87c817c81e3093c13740db80c227b436540c188c20d3a03ec739047d019603280db00fa16f400980c120b22f3c1b28bc48183019406d807d00260304b178bce80fb019415d87b10b7a004c3be938b00fa030417d80db17ae543c5f7858521f21c6416281db0c86172c80440db80ca0df415d407d80ca0aec9c587b10b7a0b8482c872b28ee58ec03e8263212a425c31d8497032a15ca03ed64300f901963d780650f6206c44dc80db0ba5037e2d485a30421036e3d887af00ca06c405389b90f621ebc03281b106f224743978a9901b61a64a7885a3119a) (ReplayFast.packedGroup 6 0x19dc3a0851b0d2e0dec1508a7308fa200c46882d9025a19843368883269e17cc2f68ac1038a1844939937b151a02ac4b442bf84ba09c40f885bd0f66176c561842906f6025c15f83ed0e820b8c40142bf84e2004c56487b315860a84468888303e20dec23e82d9157e0afc308876d1dda536a15fc1f104e2004c56487b315860a841bd847d050629cc1368ac10e7e2354412825d0852025c2ed85bd08361dcc19a809d076609ce153804a84db09c40098ac90f662b0c15088d11116097455c9679157d097613887a9159209b41f681730b520b04a82859103e21ecc561837b08fa0b641418a730b9616f415f825d08362af40be8273012e0a8c348954b09420b8c055941d0e7a1a8c30b9091050239ba160c2bf04e21ea456481f104da0fb412e87ad09fa1ecc2cb8ac3157a05cc33b966906f60a0c13988d108fa29cc04b888305b21a44898954b157e0f1c1e980ab0e4217cc1a48eec857f15ac138426d84e21ea4564825d03e21ecc56185b10ac613f43a0851b06f62af40b985a30b7a09cc40182e3012d097613887a91592106c0f884af099a133c2648ac304ba0fb42b1874106f60a8423e88d1069221e43b9861104d9097613887a915921334561869903e2131412e8ab684e30afc561827115890afe0098ac9057e05cc2de8abd158a1ccc35784cd03e21c6c2d194f506fe234486b8a731106025c69584332b6a2afc1e383d107a602a433e85f311ce0dec0e2845d08fa04b418442bf8d8205cc0f88ac51572004c56487332baa2af487f809706fe29cc55f867d15861a2420d81f100261ecc2c78ac9158a1ccc39a847d05b2116446d8ac10c221aacb20893f057e0b041748ecb06da1c34275882703fe1412178c6c1015d09c63608751015d09762e28abc8487222c43c957d2a56078c1538270846f29ec0fd858300b9084657a83810421089605381b083b32bfc0ea858315a9018e5f0806308024122086c3a109e100de01b810d08fa222412e4037960a2be4590851b036a076401b8a8706fe06d201bc225015e2c3c11b88c510821aac3a681b5006e4ca4a32817309e20f5c69d836b15d61bac5644237815e0894355874d036a2c8438d837f046e2a1c56d825d06f613543c082e1048211f421b8855211a0d82112c0af036a2c8438d8b17044a23141bf8237150e2b6c12e87810482533c338817310ae2baa112c0af1116220c58b8b210a3616f40da871b161e533c33e96ab0bda2bac1e38bb103b32b6c2bc91f2821b0dec0da4037806e2c74086821e806f18440da86cd0dc609741bd878129aa090426a847d038a0764ae8872f05b254bc8c08b0500c2160c17e8adb006e04ac1e1410d836a1c8436080af0ea21db416f84df0e2a13ac8508b0509f204b41128a87021a0972112c6c1048504360da85bd121254bc11281d902d2043422989df15b5087e10f81b485bf06d410f8b2105be15bc59042df8ebe196c12e4097812e0e0455b411b85be046a174c6ab2a8e465c306922914090b9e07795b685cb2c14088c38102210b8e32c866b22ba0fec5ec846c828305047a68ed91ea105060a0904d0a4a40fa0a0ced920890086014802102822672166c33d05790b2e2538ed10b710b1e2b5887f0a910b0e123924281ab0104725406580ca0352029c06500a50af60328354857701945f340c780ca031a152c06522a1090e032824280ef019403b417180ca05c214fc0650e2d0a6e0328a3c852f01944ff40b180ca02c2149c06509590a3e0328c6683c301940f0428b80ca211a144c0651efd0a1e032861c84ff01946a7427d80ca0efa13bc0650fb109d6032895484df0194411425d80ca587a129c0652aa10946032953a849f01948f5424d80ca474a124c06512b508fe0328956815f0194057423b80ca28ea11cc065187108ce0328c0e846301945c1422b80ca2822113c06516ed08860328b44843b019458f421180ca342a103c065174d081603289ce8407019458141fb80ca2a120fac06515ed07c60328ac683df019458a41eb80ca2ba20edc06515b107560328b1a83a701945c741c780ca31f20dbc065175506d60328b22835f01945af41a380ca2e7a0c8c065174506360328c4e82db0194683416b80ca34920b3c06519e1055e0328c4682870194665413d80ca34da091c065194104460328d1a81e7019468a40e580ca34b2061c065147d02f60328b528147019466340a180ca2db204bc065191502560328b34810b01945ff408380ca2e6203ac0651619018e206840f0805015e97581f501ca01240fd930107c2020c0a18333009e0f141f540558026336c2f4861700ae015493886670e620dbc6908fc080af01943338cdb0e62015493880570e5e1c2c598815706320c3c2d6887509da0a1c47a80ae80af004c66d85e90c2e199c398836f082d015666d85e90c2e199c398836f00ca11f41e58be725aa0f9200ec313285e2cc200cc065053d003e2de8f8e8007019400181a300ca007400c800f02d2000c2d98597085a06d42bd819111d62eaa00ec065001e05a400185b116e606d45bb401980ca007400183bf087e003c0be89650b8e172c2e185b10032015c524810b0e62119499892c9078e01540328195070638547298e2f0c5e03cc726405780ca000c27385c300324ccc063401d80ca003c2e385cb0032059c186400f8b8e172c0078057003a))))) (q (q (q (ReplayFast.packedGroup 6 0x3302005c0430042002431482950016014402382991982039ca398155019e004c2ee85d50a36080495d808f046a0e3c80f9023205200b4a43901c808700840048629052a02dc0219007062e40641d7902705325a62021c2950012008402180470bb63f4a021c531082a0c8418f88a1111d00b685a81f70821008601080451f3500862d38294801301140048021019208b47cd4021808a00240108fef005a3db40a48351001a0812010c14900260ea2004c295064205240168295062e0c9ca018009285e015c180804304020082021c295285e04fc0218a211376032c4ea404380860114023820f158226f44e2869f09c2075a107c39d1ef60bd40ba89a6827f09340228047125e092449e894312c224ac4a682d10e46138439d869f110d032e0ba8a2c811f011402389612856253202bc08f0192086414a802d02920c5c004805719820554a828048811f0a540168149001250bc010d2eb0042039c51993ae80af50bc074828d14664bac9d780219afa012a004c29504a614c4247849f062e0c9c010813f00ae023cafd9403029209741f580cb13a6358c060800900a23fe480790271cd63fa481582550eae083c66e8def05e90976129848f26860a5429884fc84a7023c023901f052a0c5c80883af1ffd08d60228047158250ac4ea422da7aa0a520a4c02d0292123c8318047008a3fc41908294829300b411680e7029108b60168045045a549414c8f9a845b0a54016906301a20c4c0748d9c82934aec068402d805a0a520a3c149028e3be2113c13d072a055a112c6610cda20b210fc00d03f506de00981b683fb003404a41d9a146188a0e7c58705c906f60b98369035d05760b88172825b0f7c0d140c789ce1d04063409b84fa05ca04bc09702e501ae02e800d00d602840db823102e61a6c04bc59503a501ae00681b704620a9402e86c10b1e01ac04d8225010619d431092e50a9a025a04dc06b001a06dc118805d010615ac2c786752b3a025e87288d110f21a6c878801b04e60252035c00d036e08c402e80bd21ca233c39d87770106074c270842d077636444f4877102d208b40d782cf06c101760068226805b022c889400d870204b4006809706fe017411b956f006d003604b837b070215d41bf805d046e49041c5952f02d21e143c38581025a1e043c6817321f213c4353815d0b4653c44688883001a026c5858691039e1c640e283e715ea17cc27083c71b264d64573400d80ba0e040b9809721f213c4353815d29e2168c1bd857506fe08dc920838b2a5e05a412082d90f021ccc006802d00d611640ec8b110d222a3c84d84df1b262b92016c00d00ba057404b837b070215d41bf82372a5e05a4120812d0f02293458486910e32452c69385c10776426c2168ae0801b01740ae809706f60e042ba837f046e54bc87b94d3248216043978781001a1a2c0de8a4d29fe00b48468644837b0e041bd80970aea0dfc02e823702e643e427886a702ba53c446690fb0b46534ca97816905b21e0422c81bd084e018454a88ff151e2bc20dec73304821e0443484d50d563414571415d8702025c87c84f129a60dec2ba837f00ba08dc920838b2a5e0b64096878115f62c0403584b315fe116457e8a8f0d56018426a405d870204b4009837b012e15d40b9805d2a5e49040b4838b1112057202ec381025a0dfc53d8a83150e1ccc2d194f521ae01720aec71307ce05741728b0f15f21c24922415d8f2649bc466964d15f504b61c0837b012e15d416c872f0f02534c87c874306861c2c8fe928b0922593c1d1857d0e620cbc4e986010c0a5ad4a9781bd02f6096c045815d0b8e0b2a095c1330355025e1c0804a811f18a4074828d043657ec9fd407187f62cc2029cd79011e12aa026c6770cea01d2016c02d025610d2025c013025a012c04b807107da06d410e807506ca11f416c804d03de1854029404d843a05cc0da807506ca11f416c83910b524ad4468881503fa1844026820283fb1d340da873307224ca42788277046a1a9c8cb946506ce078c1eb81fb29721a2c8d681ea80e304b4025821d036a1ccc04b83910e9e07f40b9820300e20b6403a806b009a075430a81ef0d564a748cb93290c1207ac0f1968f09e107f6096804b043a06d404b861100ea0d9423e82d900a7080c0b9804d8e660e44a7a85a304a6233c46686f313d6207432486472d4622d2025c12d012e004c2de87b3036a0754025829f009a0fb42d88053040605cc0be81750b463e3a026c12d002606d40ed805313ea080a025c12d00ea04b400981b50f66075415088d110f20a0c0fd8097072216f42b5804b03d6080c02682b109e21a8c0b9817d05c605d46c1404d9a560f4c348954d015615ac3938675003601f430881ef0e7e017c3b9404b8ad6004c2de82a3025a1ecc0ea86750bc206d414181fb0542234404b839108e611d4278867500e2012c15382b5056e01f41b681ef0e1a1c1c27384eb0d6e1bdc0fe804c83e3004c10f412d86d6025e04b80131591025e138874304e2025c3d98ac2812f0b0412e8ab9057e0fb40f890e511a221e41bd828308fa29cc16c825d0852025c0f88677057e0fb4138841b0ad61dcc1368611158256b4850863309e204b422642c183e209c41bd834308f90afe0f8825d04e21ecc5618429012e106c15f87ad0f522b2455f87210ac6488c1e983c724b2) (ReplayFast.packedGroup 6 0x92411f88ad05ae0b5400a887106d2163201ec129007a04fc0db81a30d3e1e0446690fb046205cc03b824102e2074caf08a9504fa10b409e805c82e30b844678877036e026c1038733038e595c11a80bc80ef04a401e81a311a2222c118809b040e025403b81710c2a020a0b8c173036e1a7c45d88a300ba0f5c0e995e10b02055c13e4077834621e4445809b040e57f40e3867b00ba0aac11083a10d7a090a01ec12902e201dc397874d05c21e040db809b040e1ccca978083022e251c06780cb007906f61bc817282e30a4c0b94129836e026c1038733025206bc09f91450f1e068c35382ef044104a609f81b70136081c3998128827f004c15e412987221e4a04dc1bd0382026a06cc22b03bd026e00981d3036e08c415e873b09c2026caa1922f00ba226c06c81290ca2191c325842b2352578405088d102d21a4440a811502e605c43c082e104824aec1b1909b044204fc1c581a32b5a56ac30d947a8253026c11881d3036e594c08a40d9812a06dc06c81148137026c0418099035e1e0400981b703c607f409481a3022a01ac13c86a3044104a634887270aa6054c3a183ef0f02004c84d806b019e04a40ff83c283c706dc118873b00260af40e9823903460bbc11080d91172078c0944239938e234443c9379022908d64a38082814f1b040534007931e001a048c091000d08b61b9800681e303c4003422b8d825472113c6c1070903ae0758006827304e400342198d820a7a108c4d5000d00b60168006841f25f4003420d9d42001a102c8e9000d080629e800683ef574400341f391ba001a0f4d465000d079e35d800683cb225400341d78d9e001a0eacd67000d071e360827e83772ec400341b18d8248c20d6c6c12191064636085f6831b51c400341758d822eda0b6d4bf000d05aeb20800682cf239c00341579166001a0a4d5b5000d04fe3608250827b19c400341358d824af2099c6c108e102b6056800682571b041274129a376001a091d14f000d046e3188006822b1ecc00340fd8dc6001a079c6db000d0396368800681bf1ac400340d58d5e001a067c6ab000d032e345800681931a2400340c78d820b12061c2b9000d02e63738006816f134c00340b1898e001a057c4cd000d029e00380af0162029c59f85ab1852126cae78c23186613c411c89910a36162409481c1186d029e2d1859f00ba2484110851b0936573c59d80c71682160c09480a6816302bc28d8013000e06344cd8b470162313461d85a1185a126cae78c270e3e310a058c1c1015f004c05880af187502c602b8013167e02be05785a30b362cf2057cb470b3a30c2055cf3b1ee6065c758407d8cea01f2052c59f1b25028e16c80fc805b1a44016408f91fa08aa042c4eb0235015e3c680de80a30a2415d4045873e2952021c0091cb900b60128826800f0034003874f005a0b6404787810c6900b60e3837903a9001e02280f3008606440ea816d0b3a01440168169072e015c2c08585014610cc87c815714aa234446788cd11a6222c43b90fb0fee27bc0d680b7000e1ad4283837d0109001e02884c5005a273452482c701ca05ac016816902da06c414380070a01015e0c88397005a05a40b6895f1246055c17780b080a300b40b4816d02ce004c09e85a51bd203ca022c17d005b00b4021c013027900b60b6802d0b520642016c0f3014a015c0b6873b03220144055802d07ae415c064815703c620840218866805b064402880a502da015c05788cd21f62a54215804303c600b406440438856028c213865100ae1ad4021819100a21e3405c83a9008a141c12740b9a57608040918d8906ce1a8c04240af80864ab40b6402d815e05b4270873b0a4e14ac0998135026217d40218051103e015c239823b0146131406584b91092211440580b9005a2a543de88d310421e5c0ab81f30c9a4aec0dd88b5024500b611d80c30ca210bc0f281bb02ae22d401640b988161cec06a80b90dfa1fe432591f08197032c02b40ab81e60144057816d09c2015c23980430e7608ec07280b113ae234446688d3111643ec3fb8a95025610ac05184c5015614ac29388a30bfa04c4106840f01723e04065cf87093a172c12f40b981aa06b2055c05701e601440b6804301ca275c46690fb152a10ac05184c50862109c32888d30fee04ac47d88d1111602c44918581014a11cc39d823b0186032c0ab80b9117242244578085055a0abc3088d132d22455c05583d31ed60a1c02f83231e4d032e95d808f811e048a05cc16d07b2010c4eb88d30fee08ec0ab81e703d2032c86680b90359032e02181aa81931ad497c40af808605b439d885110a643ec46788210f2e055c32592bb152a048c0ba8190814b010c0b68191015e50bc064812302ea02946c78f7b06ae071c167872f022a4282057c191008602bc091878105c24aec1b1865d0cca0904162824f1f3e238c63d40af82da02940e390ab015d015e0b38057032103262f1829680871e341c88042811f0da40ea405782da1a942d2873b072e1e5c46690fb00ae048c047893701e5023e21680f280af1a940b685a50e760e5c3cb88d30fee4aec0ab81d5079a03ca028c16f03a9011e399873b042101160ab968102d9010e113802da576048a010c7e3257e1a32005c61706de16f46f78617092a283a004c021052a0c5c01080090c520a5400592d10642)) (q (ReplayFast.packedGroup 6 0x1240d0819f033635d42d38d508093002c00a8d8f034e06a46b885a71a95002e00585bd206e002c00ec7810095002e024880109fa00540058997023a007408f883305e202da00ec049100200540058997023a18b42f4807b0a92007403c829a80f7005400585e90c5a0c4c024801309fa0bc405780b90839012600a800b0bd218b4024829b0ad60092024c1590e5e0594192881a804b00b4028400b8016157c00580250e62200427e8543091e194a005c00b004a0124279805500a2196c3a48015004a1cc4005804900aa185c28185d70b9e11944e180a10e2608dc224837f03b501562b5802c8093002c27e8e1700f6531a01cc3a11525002e005804a804b00e4012829b0e5e012440092588093157c01c402580aa00e42e680250106040c8ed86550176175c2a1848f01e60c6c0244025807201542e691db05c2009403d81d708d60bc2012d1db0a6e1f14247835f004a02348ee8299053a33940eb92730eca0bc202ac0390abe13f201cc617002a00e414d809b00aa020c4d5800b019e55040df8257046e16f44e140cf86360a4407480d080ab00e414d801500aa0c741b0824100a1026e01c829b1c2e01ec04d83608177173401685070ad614446fa854881370b8414d40398c2e1cbc2de81c9009600e42ef85130136040c30f409b8a2614441de948a8093185c0e48015138655041598236807316f430b81c900960b6c397804902264aec3a68325178e00e41b140498b7a185c0e4856d0ad2012ca9780151356270c11b804901d2095caa040498392012ca978015138608dc04182db00920c1caa082a90219025e0a78514807700ec397855706420892040cefd1daa067474040398cca19bc01c924280f7199433782c3048e00e622a84a2804f009c01c406f86b201942de802d048206fc6a1843b1a7e09a42e385c300de03e403d873f0102183ca8581f90ae21db4454850b065d02062e1830b06421ca42e185c700260644165407b80f643e44e9407b86b21e04040807b012e534c9be4097a69603d203dc7430eda1d9403d40818e861cbc394834300f7045c0d88639065d01be87c808b04d206fc0168781240248542d8806f00da4a9c07d802d011627b40f64065822a00b605d94cd0742004c00a80972a2e05a4067828f005a01942d185ab1ddd00b604b8013299a0e8405d9517071605a4067828f002a00b488a88d30fee41f404d838702f23022016c097002653341d080bb2a2e0e2c0b480cf051e01ec94788d30fee004c05d94cd0742545c0b480cf00ee480417885bd01a600b406590f7002a09043c0948f01e2327ca219538805b004c2de82f10176025ca6683a12a2e05a4067807704821e04016817b021633440408f0c81a7004c2de82f10176025ca66838b0742545c0b480cf00ee480400a82410f02064c0ca826f035600b4098817b021654d471680818102077c0728304819f005427880cf001a06d2067c0cf001a0872067c0cf0e663412052c42d014a2a542aa84e5256d033e00681ea817f064ca9c40bb85e202ea05ec1110b0e16140a140bb84821e04065813d05c20d8404b89248143005448782bd0b120b3204dc3790465026621482270eb9025e12082f1012e07dc04c88f92a5e0904857872f0f0221fc3224099812e0bc412081f7149254ba04bc2f12a5e1e04072809104220904857952f0f02506c06d40958f020c4c39888f8810b3a8c7cc827b1f45020e333801480030554000408182c60002014c11f24b600a49d74077800616e2035c28303f5017604284d0807b161c09d4015801a005404c81af0f0206f438c80bc802f084c3e34015836e00540b480170d4e088495d815c802f00f402e8231014204b401e805d046202841ed83d70026026c103807700d6153c2a8854d03a610b40db82a521ca233487d84e1233216e4467887711a22104441801502d21ccc3bb8249047e1d3404b9057045a07a4110811b0106178438e913f1ba222b404a8107017e005c3dc87c70f8621243e680bb090602043db82d505a606bca9780bc8177281c26184452439005e06b80bb01a6285400b815505b902fe04d8339040d028601e82310136081c03b854f0aa206dc152805d21ca074c270842d11aa2094467885311a2210400a8733049208fc2958481090a040409b808101ba1fcc3ef912d017e0e5419c927e812f004c03580cf0e9a08c427081b700ba4394467885311a2210415280150136081c3998249047e1844994860904420f5c940852b0176040409b80830fe618948964077836e00f402e823121ca074c4678877002602cc1eb83df034601ac3a681b70136081c39981e90c2201dc3ac403d807a02840db8097046100f62398231036e026c10387330eee004c124823f087e020c2f0871d057a074c3c784e111a2233c441888b10f221dc456803d2726188433a85510a9e1d6cb08801b042e5a7201ec015007a068c3a680d50162026c103871d0866163c10681bb078e04a404a956b0cfe18440b3932905ce504a094c0d5086608440ae403d81aa00540b481d30136081c38e8433046209240db96950c2a574c90883d707ba082c142858f041a06ec97583c7257655ac2f881af02ee236200ac2310136081c0098129119e233487d803d03a60af49da8a9511f6193c2158431002a01de38e8082802b06dc3bb809b040e1ccc0d781d309c2) (q (ReplayFast.packedGroup 6 0x15c443c8a05003618441ae40218536007400980770b7e0d6c3c093f710be172c131810b212e05ec0828134803b0a6c0328288802f037c06186a10245002eac9832e8013052c12c4005801e0bc4002817f00260022002c0050016005400b800108fa07c42d1837b0405005e005801d0b7a176c024400f803a002c00b872f0bb616f4007873124b200f2007c005002e003c2de801d002a014c38c803a801f004c00580e70366058c6f785a7001216f47e240098012003c0024017822a0046012829a801f0054389805702de0442002c00b002e055400e87312a0a16440dc801100160024002801d002e1cc40aa95012a0a16440dc8021001e009c01c92bb09e20aa4032821e801f003c73040278096002c00b801d0e6254140aa859103720042010c00b002e00743988021004e185c00840278042002c00b801d0e62002400a8081030e009c0ce85d52051009e0108009002a007400b87310102061c00585d51d85008600b8009001600542de8021205206742d38ec28043002c2ee801d002e1cc40028009003e3bf481194a30fd21f5402589e31cd60b840768fdd06c5007e009809c802f004c010809d002e00c47fc8f43002a002400e80270c2e007c14a8005001637bc96c8029096e403c694895104261f942a08032806300540048017003a009c30b801f000a002ca80815b096e00a469494a30fd21f544f18031033200ce2ee9022806317747a540298baa002a010c0150012005c00e80270c2e007c00581831bde12da00fce3b033239aa00bc005001200740058591002e185c0738def25b203140d980690312007c00782570042087c17581bf0535003e2de85dd001d007e77c83b11de5005e004800b002a005c0c28189003d005e00585d5000a0024005801500a6177401488f70062102c0708447284e1f4c3eb88290fce130ca5182f1002e1d440ad95010156107c01981510296021c3b68f528067111c07094270fa6217451440319d7e065c7a54029800a002400e800b002a03b41fd90911c4a005c04394a30fda20d441585dd0052065c75f8ec514521d4402582f1005a0814a204029a9461fb441a80ff1d1e3d2c2058a290cd21d4402580ab05e200b40f3401f91ee0fec00bce81032e3b32008c5d5143d003e77990092006111c04b40058026002c2ed8009003a002c00b800500221cc40874005803a00142de800f02fe1cc4419400f8016007400480171cf2003c82380e10b7a413422394270fae20a43e987e7000a04543a89505003e1cfc01480310976565c202904f206a1d942ff92290e7a15c47a79529263a37bc785403187ae16f4239869b07e248a41e0846505be1d740598ace8053001439f800b003a002400b8e7901c2509c3eb88290b22541400a904107fe115c25d8ec108e6169c9688e5905320a74099922a803f002c00e8009002e39e482380e100621644a828015003e12ec23983f7008651a42d38def25b24b4472c8f4f028e406414c80c508a21f1a00fc3ff080a410489e9034801f177400540058016001400785dd208d0046004801d0016005400b8f4f021e065c6f78ec0800b002c004801d001e16f4178904d0022005c73c807f01c2111c0029427206a1f5c41484c3097201641ff8473208248a437f85150e623c2a00bc5912a0a00540dc861702aa1e72008c18703163c2c1fd8e78801f176c0054009801600a400485db1f150026014801d001601e400485dd1f0e03740708e990c2e390a004c07b0082002c0148033001200440ad83fb17b2005c7218f8700b620a4178843d001d004603d800b005200cc0048ed500221f242ae885b0fca005c0aa81611e2e04947bb40178052002c00a950103663dcc073821304123ddc7b68311062e009a008c02900f60104005803300261644a8280832a0222640d981b91ee63e1c0738e991c8600242de801f001e00dc00881091eee005c3e940838a9a00240aa81611e2e3ddc3ab85bd0bba0bc47c88fc50a223e1c07e8f730426461404f847324523e0a03dc029003a053c0a58ed50e623c5a03cc0290016102c2ee8f868083002c014803300121d442ed85dd022a3e2c7c3840b00f23dcc07186c51f221db47bb815104261f22019c03300623b541fd8e42801301040048e9880f300a400585dd1f0e176c7c5800f0ea254040a2815502b63c5c76a81930b6d00ee009801500f21c4a014c00b0b22541400e803b0e6205542d389930372176c2de801300f6000420b935f2a9600a203dc5bd0016176c01d801d00931c6401ec72f0016007439893330e7900ee00585d5007a00ec00585912a0a005402480e7002601ec38984170146573c044407b8016039c0d98013031e11bc03cc015057a015c0e74049807a012416c872f003a0054518871329f6012a024c01500a600f416c872f003a28c402b8049002602f2024c013103100f614d8015007a014401692bb0092069400581150456029c1588f108093002c08a822b014e0ac4749403d85360b8495d800b01ce5384066403b8076418c14d403b8016005401392d91bde2cc200ec0791b3e012400e877f0e1e1c0c3c0800b002a54142c8803b00da2df40aa81610a3a078402b828105ca173401e403b8f020a6c38680152a0206cc073803b1a9606946b84079803a1e0400c4049801600540248ded1b3e06740cc8d5b0b4e35fa024c00b002a) (ReplayFast.packedGroup 5 0x3fec1d88266802f00440b692bb05360914002849d00ba50c2008c16d2576005c0089300802f030c42c8016802308f406580050b4e12642df9036801f00b40be400d8cc242cc1ae400b801a002c018821c80170034101800b03d6004c0da8733002a00a40fd801f2bea234440a801124d613c2005c015001a004c0da8397001600940b4800f001a080c0258015002606d42d885bf03ea00cc01b866f048e13c4353804511a201d4441800b015e03540258781001a00a40fd85e10cfe1c744e581db004e052201bc00d002606d439980150406168c3c9800d005207ec0258781001604f40ed8685040600940b48033002606d446880750bc213fc4e54033801a012c01481fb045e0f22012c033001a080c3978037001a07d400580d5002606d439980150b46012c3c08029004a1d2c466858121f62a5421581db019205240dd80b1027a501c0f38bfd049608041f78138806f22240254033801a00a40fd837708f900a6014804a8063002c08a402980160192013c1e702cd004687c804a801700340258013036a01ac005804d05b61e04016812f21f213c400981b50542234443c8ebc80170144008829b005a07c400681f5004e00c41208013040600cc01b803900521a44054826b05361e04a6994c7193e16e40bd909b277a152c4e98743001500a60ed8029145d00e62788395005a004c15380ef026a05340d685d9045201d403e81ef0e7e504c2dc4037a1f20a6a019c011053607c400681f509c2166c15088cf004e00c439d8777048211f401981df04c200dc3b88074806f0b3c0e182ec80670a844688879053613f4257804d2b563582018c0550535009e14d94d300220a6c01681f1001a07d401885bd0482004c3c082e121f241a41b0813502d200cc3b483450c8a080c0138061145e344c0ed403385360904008802d001a11f41708361006243e409a9097254e08ac3a1832f043607b41794031853600b40f882a111a2220c120847d04d210ec0df81c5051601d42e187250bde534c308937d1f95004614d8781002216f40288563048200343b385b129a608643bd84f6805305a4a63402785920e9404c4025a4960052010c5bf0042008e1638262804316fc085811514922d240bd876d0042008c38a817d003601bc09381dd121100864b2886d0ebe21541ac829a80370a2414d941b005a008400d85bf1ffa01cc84b85cb04c500862df8a49058d006e14d801300ee16fc1ad835928361e04144828f005a006c54584c5295e1ad499880ef193e017c3a1818080370a6c01681d1054e007400980770042099433985bf05360d641c585970f02172c2e385c32cf6098c41888d1212a)))) (q (q (ReplayFast.packedGroup 4 0x3e00685db0bba001ca36950502fa16f487b82e121a24cec92d400d8216590c81885db0bba2594178800902164c2c0bd809301d6590c38c950521ee083c1f8806302fa004c2de87310ab6056ca80818d000e51b40f9947d01ae05a400a838b001a09bc05e965f005e51a43ff80471a0a233413a814b184643ec052400d8bb617740318295062a413480490510282023c0a589fc801305f4009807708e6506c2df80030b8e0b844b2800705e2170c2e580d5001a0524131810b0e6205ec7f6930b25921e2404880eb17ea15c47c29069003a0c34321822303b2130410a8c77140a2114414832f22d20bfc01a805b00123a8c04293051ca5003606a90f712ca501ca779499193e475409e815702d60d6c100802b007d001e003800f000e05f487c800d0022036403240118b960036003817d0ad620043938743000e259400a94cd05c2154c43f908d29a6098c049808b0e6221f400d85c725160d0c010825b001a0cba003c0132a2e001c1d480c1000a00642e58f58800f001400385bd0b9640da003c0110d7a4aec14d8007048a1cbc00282f10b7a172c3a191fd2516283c2be804f0fb5004695d829b000e004403b800480231dfc1d3870b05e1001e0028011000e0e9c03b40118022037c0b680c325760a6c11e8015002e0794af9831100e2) (ReplayFast.packedGroup 3 0x3e00381208013172c0024001800200142e58001000a16fc51c80070242000400285bf000e0024a038a0e8013000495d801305c21e0400a80050b7e000ca178007039a002417885c303ce01dcb1d82e10f0204f40ab81bb03aa02b41258fc713ce0cba004c001000a16fc5074001802a259400485bd000200340858a490e6222c40bd400d802a00341318c9f017e54d2006c007280e098a000c17d0b7a176c00085a70116125496c966d2666072a000c00d0bba001ca36817d0b7a0bc4004800f002205ec049820f0032005c04a800080333c340c981951c59005e2ed80130b7a00242ad401192ca001c08c86cb00a1)) (q (ReplayFast.packedGroup 2 0x5f4170800912ca057c27e80f502a6008483440098002008c0024003800a2594398800d000e000400289650e6204540638003254e01b4a358529070204aa002c0050b7e000400380090026045400787812576031c00b87310022312200bc007018e00540088267280e391a008c007002a04ac0ba80b5175d) (q (ReplayFast.packedGroup 1 0x48fe8050800700043d68005000e0024001808b280e019c0bd400981ee0012001c001000a001c00a80030012292443e85c7022a031c00080050e86) (ReplayFast.packedGroup 0 0x2c0038001000a259400180090e222f34b214009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32143 : (runProg 6 (evenMask 217) (s32143,get4 s32143 0) p32143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7674,(R u1 Z5 1)⟩,⟨(R u91 Z961 91),Z4606,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),Z5189,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,Z6658,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z4764 u78 78),Z1151,Z1151⟩,⟨Z1998,Z5415,Z1998,Z1998⟩,⟨(R u53 Z2761 53),Z6898,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4017 u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1335 u94 94),(R (R Z4880 u78 78) u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2176 106),Z5808,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2934 121),Z7149,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4178,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5026 u79 79),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2348,(R Z6234 u16 16),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7377,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7783,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4647 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z5234,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6736,Z2677,Z2677⟩⟩,⟨⟨Z250,Z3829,Z250,Z250⟩,⟨Z1178,(R Z4785 u78 78),Z1178,Z1178⟩,⟨Z2023,Z5582,Z2023,Z2023⟩,⟨(R u53 Z2818 53),(R Z6940 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z461,(R Z4053 u79 79),Z461,Z461⟩,⟨(R u91 Z1384 91),(R Z4902 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2196,(R Z5855 u114 114),Z2196,Z2196⟩,⟨(R u57 Z2951 57),(R Z7194 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z721,Z4266,Z721,Z721⟩,⟨(R u91 Z1590 91),(R Z5051 u79 79),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2416,Z6286,Z2416,Z2416⟩,⟨(R u128 Z3246 128),(R Z7428 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,Z7824,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),Z4716,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,Z5305,Z1935,Z1935⟩,⟨Z2717,Z6775,Z2717,Z2717⟩⟩,⟨⟨Z303,Z3875,Z303,Z303⟩,⟨Z1224,(R Z4821 u78 78),Z1224,Z1224⟩,⟨(R Z2055 u48 48),(R Z5693 u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2859,Z7028,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4090 u79 79) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1423 91),(R Z4932 u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨(R u121 Z3028 121),Z7261,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4389 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5085,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2485 112),(R Z6332 u16 16),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3341,(R Z7458 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3730,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R (R Z4743 u78 78) u79 79) u109 109),Z1114,Z1114⟩,⟨Z1968,Z5369,Z1968,Z1968⟩,⟨(R u117 Z2743 117),Z6826,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3976 u78 78) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4853 u78 78) u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2095 57),(R Z5729 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2902 128),(R Z7075 u16 16),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4119 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u94 94),(R Z4978 u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u106 Z2271 106),(R Z6110 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u128 Z3084 128),(R Z7303 u16 16),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z916 u114 114),Z4494,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1787,(R Z5159 u114 114),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6470,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R Z7480 u16 16),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3500,Z7682,(R u1 Z10 1)⟩,⟨(R u4 Z976 4),Z4613,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z5200 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6674,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z208 65),Z3787,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R Z4768 u78 78),Z1158,Z1158⟩,⟨Z2007,(R Z5524 u109 109),Z2007,Z2007⟩,⟨(R u117 Z2782 117),Z6905,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4026 u78 78) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R (R Z4890 u78 78) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2180 106),Z5813,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2938 121),Z7163,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4190,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 Z1520 30),(R (R Z5031 u79 79) u109 109),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2368,Z6244,Z2368,Z2368⟩,⟨(R Z3179 u64 64),Z7388,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z7791,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z4682 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R Z5260 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,Z6743,Z2684,Z2684⟩⟩,⟨⟨Z264,Z3833,Z264,Z264⟩,⟨(R u32 Z1184 32),(R (R Z4791 u78 78) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2027,Z5586,Z2027,Z2027⟩,⟨(R u53 Z2822 53),(R Z6944 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4058 u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1388 91),(R Z4907 u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2212,(R Z5862 u114 114),Z2212,Z2212⟩,⟨(R u121 Z2976 121),(R Z7198 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z725,(R Z4284 u109 109),Z725,Z725⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5055 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2420,(R Z6302 u16 16),Z2420,Z2420⟩,⟨(R u128 (R u112 Z3296 112) 128),(R Z7432 u16 16),(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z7835,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z4726,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,Z5309,Z1942,Z1942⟩,⟨(R u53 Z2725 53),(R Z6782 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z317,Z3880,Z317,Z317⟩,⟨(R Z1232 u96 96),(R Z4825 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2061 112),Z5705,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2881 u64 64),Z7042,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4100 u79 79) u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1435,(R Z4938 u79 79),Z1435,Z1435⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7275,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z873,Z4406,Z873,Z873⟩,⟨Z1718,Z5110,Z1718,Z1718⟩,⟨(R u112 Z2489 112),(R Z6340 u16 16),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3355,(R Z7465 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1123 u94 94),(R (R Z4748 u78 78) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1972,(R Z5394 u109 109),Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z6852,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3984 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R Z4857 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5742 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2908,(R Z7079 u16 16),Z2908,Z2908⟩⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z4998 u79 79),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6146,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u128 Z3091 128),Z7318,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z930,Z4506,Z930,Z930⟩,⟨Z1799,(R Z5167 u109 109),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6522,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,Z7715,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),Z4620,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5207,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6694,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3800,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R Z4775 u78 78),Z1163,Z1163⟩,⟨Z2012,Z5540,Z2012,Z2012⟩,⟨(R u117 Z2789 117),(R Z6917 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4038 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1372 91),(R Z4894 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2184 106),(R Z5830 u109 109),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2942 121),Z7176,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z670,(R Z4221 u109 109),Z670,Z670⟩,⟨(R u32 Z1557 32),(R (R Z5035 u79 79) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6266,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3233 u64 64),Z7395,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,Z7805,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4694,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z5284,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2698,Z6756,Z2698,Z2698⟩⟩,⟨⟨Z277,Z3858,Z277,Z277⟩,⟨(R u32 Z1191 32),(R Z4796 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,Z5658,Z2033,Z2033⟩,⟨(R u117 Z2836 117),Z6979,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z493,(R Z4068 u79 79),Z493,Z493⟩,⟨(R u91 Z1392 91),(R Z4916 u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨Z2999,Z7223,Z2999,Z2999⟩⟩,⟨⟨Z731,Z4299,Z731,Z731⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5067 u114 114),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u112 Z2432 112),(R Z6308 u16 16),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7438 u16 16),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3718,Z7849,(R u4 Z145 4)⟩,⟨Z1076,Z4732,Z1076,Z1076⟩,⟨Z1955,Z5329,Z1955,Z1955⟩,⟨(R u53 Z2735 53),(R Z6787 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,⟨(R u57 Z1242 57),(R (R Z4843 u78 78) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2067 112),Z5720,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u128 Z2894 128),Z7057,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4108 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1450 30),(R Z4949 u79 79),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2252,Z6068,Z2252,Z2252⟩,⟨Z3052,Z7287,Z3052,Z3052⟩⟩,⟨⟨Z885,Z4416,Z885,Z885⟩,⟨(R u106 Z1743 106),Z5129,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6370,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3373,(R Z7470 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3745,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1127 u94 94),(R Z4752 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,(R Z5407 u114 114),Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z6866,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3995 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1299 30),(R Z4871 u78 78),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u106 Z2164 106),Z5748,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z7114,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,⟨(R u30 Z1508 30),(R Z5003 u79 79),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2297,Z6172,Z2297,Z2297⟩,⟨Z3098,Z7339,Z3098,Z3098⟩⟩,⟨⟨(R Z942 u27 27),(R Z4522 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1813,(R Z5178 u114 114),Z1813,Z1813⟩,⟨Z2584,Z6602,Z2584,Z2584⟩,⟨Z3425,Z7615,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7724,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4642 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z5229 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,Z6728,Z2671,Z2671⟩⟩,⟨⟨Z237,Z3823,Z237,Z237⟩,⟨Z1172,(R Z4780 u78 78),Z1172,Z1172⟩,⟨Z2018,Z5557,Z2018,Z2018⟩,⟨(R u53 Z2808 53),Z6929,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4046 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1377 91),(R Z4898 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2188 106),(R Z5835 u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2946,(R Z7188 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z717,Z4248,Z717,Z717⟩,⟨Z1567,(R (R Z5045 u79 79) u114 114),Z1567,Z1567⟩,⟨Z2412,Z6280,Z2412,Z2412⟩,⟨(R u128 Z3242 128),(R Z7418 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,Z7812,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),Z4709,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),(R Z5290 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2713 u114 114),Z6760,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨Z1212,(R Z4815 u78 78),Z1212,Z1212⟩,⟨(R Z2051 u48 48),Z5679,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2846 117),Z7005,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z515,(R Z4085 u79 79),Z515,Z515⟩,⟨(R u32 Z1412 32),(R Z4923 u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2232,Z5872,Z2232,Z2232⟩,⟨(R u57 Z3010 57),Z7234,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4310,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6322 u16 16),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3321,(R Z7442 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u30 Z1093 30),(R (R Z4737 u78 78) u79 79),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1962,Z5354,Z1962,Z1962⟩,⟨(R u117 Z2739 117),(R Z6791 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3951 u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4847 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2073 112),Z5724,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2898,(R Z7068 u16 16),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z581 68),(R Z4114 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,(R Z4968 u79 79),Z1485,Z1485⟩,⟨(R Z2266 u42 42),Z6090,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3073 u64 64),(R Z7298 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z895,Z4478,Z895,Z895⟩,⟨Z1773,Z5139,Z1773,Z1773⟩,⟨(R u112 Z2498 112),Z6426,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3382,(R Z7475 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3757,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1131,(R Z4759 u78 78),Z1131,Z1131⟩,⟨Z1984,Z5411,Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6875,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z384,(R Z4005 u78 78),Z384,Z384⟩,⟨Z1316,(R Z4875 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2171 106),(R Z5793 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2930 121),Z7125,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4168 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5011 u79 79),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2318,Z6214,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7366,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4598 u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,(R Z5182 u114 114),Z1817,Z1817⟩,⟨Z2634,Z6638,Z2634,Z2634⟩,⟨Z3467,Z7657,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7675,(R u1 Z7 1)⟩,⟨Z966,Z4608,Z966,Z966⟩,⟨(R u4 Z1828 4),Z5192,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,Z6660,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z202 65),Z3780,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R Z4765 u78 78),Z1153,Z1153⟩,⟨Z2001,Z5416,Z2001,Z2001⟩,⟨(R u53 Z2762 53),Z6901,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4018 u78 78) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1336 u94 94),(R (R Z4881 u78 78) u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2177 106),Z5809,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2935 121),Z7155,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z657,Z4182,Z657,Z657⟩,⟨(R u30 Z1517 30),(R Z5027 u79 79),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2356,(R Z6236 u16 16),Z2356,Z2356⟩,⟨Z3158,Z7380,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7784,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4648 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z5250 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,Z6737,Z2679,Z2679⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨Z1179,(R Z4787 u78 78),Z1179,Z1179⟩,⟨Z2024,Z5583,Z2024,Z2024⟩,⟨(R u53 Z2819 53),(R Z6941 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4054 u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1385 91),(R Z4903 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2198,(R Z5856 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z7195 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z722,Z4278,Z722,Z722⟩,⟨(R u91 Z1592 91),(R Z5052 u79 79),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2417,(R Z6294 u16 16),Z2417,Z2417⟩,⟨(R u128 Z3247 128),(R Z7429 u16 16),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,Z7825,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),Z4718,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z5306,Z1937,Z1937⟩,⟨(R Z2718 u114 114),Z6776,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z304,Z3876,Z304,Z304⟩,⟨(R Z1229 u96 96),(R Z4822 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2056 u48 48),(R Z5695 u114 114),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2871,Z7031,Z2871,Z2871⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4091 u79 79) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1424 91),(R Z4933 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2237,Z6006,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7262,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z859,(R Z4390 u109 109),Z859,Z859⟩,⟨(R u65 Z1703 65),Z5086,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z6334 u16 16),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3351,(R Z7462 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R (R Z4745 u78 78) u79 79) u114 114),Z1115,Z1115⟩,⟨Z1969,Z5371,Z1969,Z1969⟩,⟨(R u117 Z2744 117),Z6827,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3978 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4854 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2100 57),(R Z5730 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2903 128),(R Z7076 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4120 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,(R Z4993 u79 79),Z1499,Z1499⟩,⟨(R u112 Z2274 112),Z6114,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u128 Z3085 128),(R Z7304 u16 16),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z917,Z4498,Z917,Z917⟩,⟨Z1788,Z5163,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6474,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z7483 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,Z7683,(R u1 Z11 1)⟩,⟨(R u4 Z978 4),Z4614,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z5204,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6678,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z212 65),Z3789,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R Z4770 u78 78),Z1160,Z1160⟩,⟨Z2008,Z5530,Z2008,Z2008⟩,⟨(R u117 Z2783 117),Z6908,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4032 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),(R (R Z4891 u78 78) u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2181 106),Z5814,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2939 121),Z7164,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z661,Z4198,Z661,Z661⟩,⟨Z1553,(R (R Z5032 u79 79) u109 109),Z1553,Z1553⟩,⟨(R (R Z2370 u42 42) u48 48),Z6246,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R Z3209 u94 94),Z7389,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,Z7794,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4686 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z5266,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2690,Z6744,Z2690,Z2690⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨Z1186,(R (R Z4793 u78 78) u114 114),Z1186,Z1186⟩,⟨Z2028,Z5654,Z2028,Z2028⟩,⟨(R u117 Z2833 117),Z6973,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4059 u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1389 91),(R Z4912 u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2215,Z5863,Z2215,Z2215⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7199 u16 16),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z728 u16 16),(R Z4290 u114 114),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5056 u79 79),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2421,(R Z6305 u16 16),Z2421,Z2421⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7435 u16 16),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,Z7837,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z4729,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,Z5310,Z1945,Z1945⟩,⟨(R u53 Z2728 53),(R Z6784 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z323,Z3881,Z323,Z323⟩,⟨(R Z1233 u96 96),(R Z4838 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2062,Z5707,Z2062,Z2062⟩,⟨(R Z2883 u64 64),Z7044,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4102 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1436,(R Z4943 u79 79),Z1436,Z1436⟩,⟨Z2241,Z6040,Z2241,Z2241⟩,⟨(R u121 Z3039 121),Z7280,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z877,Z4410,Z877,Z877⟩,⟨Z1724,Z5111,Z1724,Z1724⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z6342 u16 16),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3357,(R Z7466 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1124 u94 94),(R (R Z4749 u78 78) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1973,(R Z5395 u109 109),Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z6853,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3986 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R Z4858 u78 78),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5745,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2914 57),(R Z7080 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z600,Z4143,Z600,Z600⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z4999 u79 79),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6158,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u128 Z3095 128),Z7326,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z938 u27 27),Z4510,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,(R Z5169 u109 109),Z1802,Z1802⟩,⟨Z2576,Z6526,Z2576,Z2576⟩,⟨Z3418,Z7575,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3536,Z7719,(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R Z4626 u109 109) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z5224,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6713,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z219 65),Z3801,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R (R Z4776 u78 78) u109 109),Z1165,Z1165⟩,⟨Z2013,(R Z5553 u114 114),Z2013,Z2013⟩,⟨(R Z2805 u114 114),Z6920,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4040 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1373 91),(R Z4895 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2185 106),(R Z5832 u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2943 121),Z7179,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u30 Z671 30),(R Z4222 u109 109),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u32 Z1561 32),(R (R Z5042 u79 79) u114 114),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2388 112),Z6270,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3234 u64 64),(R Z7400 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,Z7806,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),Z4695,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1900 117),(R Z5287 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,Z6757,Z2700,Z2700⟩⟩,⟨⟨(R Z279 u78 78),Z3859,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1197 32),(R Z4797 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2036,Z5660,Z2036,Z2036⟩,⟨(R u117 Z2843 117),Z6980,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z500,(R Z4076 u79 79),Z500,Z500⟩,⟨(R u91 Z1393 91),(R Z4918 u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2226,Z5869,Z2226,Z2226⟩,⟨(R u57 Z3000 57),Z7224,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4302,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5069,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u112 Z2433 112),(R Z6314 u16 16),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u128 (R u112 Z3307 112) 128),(R Z7439 u16 16),(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1087 30),(R (R Z4733 u78 78) u79 79),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1957,(R Z5334 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2736 53),(R Z6788 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3885,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1244 57),(R Z4844 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2070 112),Z5721,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2895,Z7064,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z574 68),(R Z4109 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1453 30),(R Z4950 u79 79),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6078,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3060,Z7290,Z3060,Z3060⟩⟩,⟨⟨Z887,Z4418,Z887,Z887⟩,⟨(R u106 Z1749 106),(R Z5132 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u112 Z2495 112),Z6394,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3375,(R Z7471 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3749,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1128 u94 94),(R Z4754 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,Z5408,Z1977,Z1977⟩,⟨Z2753,Z6870,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),(R Z3996 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1300 30),(R Z4872 u78 78),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2166 106),Z5750,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),Z7115,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z614,(R Z4158 u109 109),Z614,Z614⟩,⟨(R u30 Z1509 30),(R (R Z5004 u79 79) u109 109),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2299,(R Z6174 u16 16),Z2299,Z2299⟩,⟨Z3102,Z7340,Z3102,Z3102⟩⟩,⟨⟨(R Z943 u27 27),Z4550,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1814,(R Z5179 u114 114),Z1814,Z1814⟩,⟨Z2585,Z6618,Z2585,Z2585⟩,⟨Z3427,Z7638,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,Z7727,(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z4644 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z5231,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,Z6731,Z2672,Z2672⟩⟩,⟨⟨Z243,Z3826,Z243,Z243⟩,⟨Z1174,(R Z4781 u78 78),Z1174,Z1174⟩,⟨Z2020,(R Z5564 u109 109),Z2020,Z2020⟩,⟨(R u53 Z2809 53),(R Z6934 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z436,(R Z4048 u78 78),Z436,Z436⟩,⟨(R u91 Z1378 91),(R Z4899 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2189,(R Z5837 u109 109),Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R Z7190 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z718,Z4249,Z718,Z718⟩,⟨Z1568,(R (R Z5046 u79 79) u114 114),Z1568,Z1568⟩,⟨Z2413,Z6281,Z2413,Z2413⟩,⟨(R u128 Z3243 128),(R Z7420 u16 16),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3680,Z7818,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1044,Z4713,Z1044,Z1044⟩,⟨(R u117 Z1913 117),(R Z5291 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2714 u114 114),Z6761,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨Z1215,(R Z4817 u78 78),Z1215,Z1215⟩,⟨(R Z2052 u48 48),(R Z5684 u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2847 117),Z7006,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4086 u79 79),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1413 32),(R Z4925 u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2233,Z5962,Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7235,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4311,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5079,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2481 112),(R Z6326 u16 16),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3331,(R Z7455 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R (R Z4739 u78 78) u79 79),Z1103,Z1103⟩,⟨Z1963,Z5360,Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z6798,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3971,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R Z4848 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2076 112),(R (R Z5726 u109 109) u114 114),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u128 Z2899 128),(R Z7070 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4115 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,(R Z4970 u79 79),Z1487,Z1487⟩,⟨(R Z2267 u48 48),Z6092,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3074 u64 64),(R Z7300 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z901,(R Z4482 u109 109),Z901,Z901⟩,⟨Z1776,(R Z5140 u109 109),Z1776,Z1776⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6442,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3384,(R Z7476 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1135,(R (R Z4760 u78 78) u109 109),Z1135,Z1135⟩,⟨Z1986,Z5412,Z1986,Z1986⟩,⟨(R u53 Z2757 53),Z6878,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,(R Z4008 u78 78),Z387,Z387⟩,⟨Z1317,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1317,Z1317⟩,⟨(R u106 Z2173 106),(R Z5794 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2931 121),Z7141,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4170,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z5021 u79 79) u109 109),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2319,Z6218,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7367,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4600 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,Z5183,Z1818,Z1818⟩,⟨Z2635,Z6642,Z2635,Z2635⟩,⟨Z3488,Z7658,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7678,(R u1 Z8 1)⟩,⟨Z970,Z4610,Z970,Z970⟩,⟨(R u4 Z1831 4),Z5194,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6662,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z206 65),Z3784,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,(R Z4766 u78 78),Z1154,Z1154⟩,⟨Z2003,Z5417,Z2003,Z2003⟩,⟨(R u53 Z2763 53),(R Z6902 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4019 u78 78) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1337 u94 94),(R (R Z4882 u78 78) u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2178 106),Z5811,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2936 121),Z7159,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4184,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1518 30),(R Z5028 u79 79),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2357,Z6238,Z2357,Z2357⟩,⟨(R u30 Z3177 30),Z7384,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7787,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z4678 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,Z5256,Z1865,Z1865⟩,⟨Z2681,Z6740,Z2681,Z2681⟩⟩,⟨⟨Z253,Z3831,Z253,Z253⟩,⟨Z1181,(R Z4788 u78 78),Z1181,Z1181⟩,⟨Z2025,Z5584,Z2025,Z2025⟩,⟨(R u53 Z2820 53),(R Z6942 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4056 u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1386 91),(R Z4904 u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2207,(R Z5858 u114 114),Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R Z7196 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z723,Z4280,Z723,Z723⟩,⟨Z1594,(R Z5053 u79 79),Z1594,Z1594⟩,⟨Z2418,(R Z6298 u16 16),Z2418,Z2418⟩,⟨Z3263,(R Z7430 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,Z7827,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z4720,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1938,Z5307,Z1938,Z1938⟩,⟨(R u53 Z2721 53),Z6777,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z306,Z3877,Z306,Z306⟩,⟨(R Z1230 u96 96),(R Z4823 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2058 112),Z5699,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2878,Z7034,Z2878,Z2878⟩⟩,⟨⟨Z546,(R (R Z4092 u79 79) u109 109),Z546,Z546⟩,⟨(R u91 Z1429 91),(R Z4935 u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨(R u121 Z3036 121),Z7269,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z864,(R Z4391 u109 109),Z864,Z864⟩,⟨Z1706,Z5087,Z1706,Z1706⟩,⟨(R u112 Z2487 112),(R Z6336 u16 16),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3352,(R Z7463 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,(R (R Z4746 u78 78) u79 79),Z1118,Z1118⟩,⟨Z1970,(R Z5382 u109 109),Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z6835,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3980 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4855 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),(R Z5731 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2904,(R Z7077 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z592 68),Z4122,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z4994 u79 79) u109 109),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u112 Z2275 112),Z6126,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u128 Z3089 128),(R Z7305 u16 16),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z918,Z4499,Z918,Z918⟩,⟨Z1790,Z5164,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6482,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R Z7484 u16 16),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7701,(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4616,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z5205,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z6690,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z213 65),Z3791,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R Z4772 u78 78),Z1161,Z1161⟩,⟨Z2009,Z5533,Z2009,Z2009⟩,⟨(R u117 Z2787 117),Z6913,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4034 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1368 91),(R (R Z4892 u78 78) u114 114),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2182 106),Z5816,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2940 121),Z7167,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u30 Z662 30),Z4218,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 Z1555 32),(R (R Z5033 u79 79) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6250,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3211,Z7390,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7797,(R u65 Z34 65)⟩,⟨Z1023,(R Z4690 u114 114),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5267,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2691,Z6745,Z2691,Z2691⟩⟩,⟨⟨(R Z275 u78 78),Z3837,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1187 32),(R Z4794 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2029,(R Z5655 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2834 117),Z6975,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4066 u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1390 91),(R (R Z4913 u79 79) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2219,Z5864,Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R Z7200 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z729 u16 16),Z4297,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5059,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R Z2423 u48 48),(R Z6306 u16 16),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨(R u128 Z3301 128),(R Z7436 u16 16),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z7843,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z4730,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z5311,Z1949,Z1949⟩,⟨(R u53 Z2729 53),(R Z6785 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3882,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1234 u96 96),(R Z4840 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2064 112),(R Z5717 u109 109),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u128 Z2890 128),Z7050,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4103 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1446 u96 96),(R (R Z4944 u79 79) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2242,(R Z6042 u16 16),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7283,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z879,Z4414,Z879,Z879⟩,⟨(R Z1734 u42 42),Z5113,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u112 Z2491 112),Z6350,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3359,(R Z7468 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R (R Z4750 u78 78) u79 79),Z1125,Z1125⟩,⟨Z1974,(R Z5396 u109 109),Z1974,Z1974⟩,⟨(R u117 Z2750 117),Z6859,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3988 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u30 Z1293 30),(R (R Z4868 u78 78) u109 109),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2123 121),Z5746,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),Z7092,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,⟨(R u30 Z1506 30),(R Z5000 u79 79),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6162,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u128 Z3096 128),Z7329,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z940,Z4518,Z940,Z940⟩,⟨Z1803,(R Z5170 u109 109),Z1803,Z1803⟩,⟨Z2581,Z6592,Z2581,Z2581⟩,⟨Z3420,Z7576,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7720,(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4634 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z5226,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z6716 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z225,Z3803,Z225,Z225⟩,⟨Z1167,(R (R Z4778 u78 78) u114 114),Z1167,Z1167⟩,⟨Z2014,Z5555,Z2014,Z2014⟩,⟨Z2806,Z6923,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R Z4042 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1374 91),(R Z4896 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2186 106),(R Z5833 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2944 121),Z7184,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u30 Z672 30),Z4238,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨(R u32 Z1562 32),(R (R Z5043 u79 79) u114 114),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 Z2391 106),Z6274,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3235 u64 64),(R Z7408 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,Z7809,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z4702,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R Z5288 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,Z6758,Z2701,Z2701⟩⟩,⟨⟨(R Z280 u78 78),Z3860,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1209,(R Z4798 u78 78),Z1209,Z1209⟩,⟨Z2040,Z5661,Z2040,Z2040⟩,⟨(R u117 Z2844 117),Z6988,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z506,(R Z4078 u79 79),Z506,Z506⟩,⟨Z1394,(R Z4919 u79 79),Z1394,Z1394⟩,⟨Z2228,Z5870,Z2228,Z2228⟩,⟨(R u57 Z3001 57),Z7227,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z811,Z4306,Z811,Z811⟩,⟨Z1659,Z5071,Z1659,Z1659⟩,⟨(R u112 Z2435 112),(R Z6316 u16 16),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z7440 u16 16),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3721,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4734 u78 78) u79 79),Z1088,Z1088⟩,⟨Z1959,Z5337,Z1959,Z1959⟩,⟨(R u117 Z2737 117),(R Z6789 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3886,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1253 57),(R Z4845 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2071 112),Z5722,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u128 Z2896 128),Z7065,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4110 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1455 30),(R Z4951 u79 79),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6082,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3066,(R Z7295 u16 16),Z3066,Z3066⟩⟩,⟨⟨Z888,Z4419,Z888,Z888⟩,⟨(R Z1761 u114 114),Z5135,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6406,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3376,(R Z7472 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3754,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R Z4756 u78 78),Z1129,Z1129⟩,⟨Z1981,Z5409,Z1981,Z1981⟩,⟨(R u53 Z2754 53),Z6871,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4002 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,(R Z4873 u78 78),Z1302,Z1302⟩,⟨(R u106 Z2167 106),Z5752,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2928 57),Z7116,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z615,(R Z4166 u114 114),Z615,Z615⟩,⟨(R u30 Z1510 30),(R (R Z5006 u79 79) u114 114),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2302,Z6200,Z2302,Z2302⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7349,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4590 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1815,(R Z5180 u114 114),Z1815,Z1815⟩,⟨Z2613,Z6630,Z2613,Z2613⟩,⟨Z3462,Z7639,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7773,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4645 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z5232,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z6732,Z2673,Z2673⟩⟩,⟨⟨Z248,Z3827,Z248,Z248⟩,⟨Z1175,(R Z4782 u78 78),Z1175,Z1175⟩,⟨Z2021,Z5579,Z2021,Z2021⟩,⟨(R u53 Z2810 53),(R Z6935 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,(R Z4050 u79 79),Z440,Z440⟩,⟨(R u91 Z1379 91),(R Z4900 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2191,(R Z5853 u114 114),Z2191,Z2191⟩,⟨(R u57 Z2948 57),(R Z7191 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z719,Z4250,Z719,Z719⟩,⟨Z1569,(R Z5048 u79 79),Z1569,Z1569⟩,⟨Z2414,Z6282,Z2414,Z2414⟩,⟨(R u128 Z3244 128),(R Z7423 u16 16),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3682,Z7821,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),Z4714,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1919 u109 109),(R Z5299 u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2715 u114 114),(R Z6764 u16 16),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z301,Z3873,Z301,Z301⟩,⟨Z1218,(R (R Z4818 u78 78) u109 109),Z1218,Z1218⟩,⟨Z2053,(R Z5685 u109 109),Z2053,Z2053⟩,⟨(R u117 Z2848 117),Z7019,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4087 u79 79),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1418 u27 27),(R Z4928 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2234,(R Z5970 u16 16),Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z7244,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4387,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5082 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 (R u112 Z2483 112) 128),(R Z6328 u16 16),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3337,(R Z7456 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,(R (R Z4740 u78 78) u79 79),Z1105,Z1105⟩,⟨Z1965,Z5361,Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z6804,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3973 u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R Z4850 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z5727 u109 109),Z2079,Z2079⟩,⟨(R u128 Z2900 128),(R Z7071 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4116 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),(R (R Z4971 u79 79) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6094,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3075 u64 64),(R Z7301 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4490 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1779,Z5146,Z1779,Z1779⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6450,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3385,(R Z7477 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R (R Z4762 u78 78) u114 114),Z1146,Z1146⟩,⟨Z1992,Z5413,Z1992,Z1992⟩,⟨(R u53 Z2758 53),(R Z6886 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4013 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R (R Z4878 u78 78) u109 109),Z1322,Z1322⟩,⟨(R u106 Z2174 106),(R Z5795 u109 109),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2932 121),Z7142,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4174,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5024 u79 79),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2320,Z6222,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7373,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z956,Z4602,Z956,Z956⟩,⟨(R u4 Z1822 4),Z5187,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6646,Z2639,Z2639⟩,⟨Z3489,Z7667,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7679,(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z4612,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5197,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z6666,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z207 65),Z3786,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R Z4767 u78 78),Z1155,Z1155⟩,⟨Z2004,Z5523,Z2004,Z2004⟩,⟨(R u117 Z2781 117),Z6904,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4020 u78 78) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,(R (R Z4889 u78 78) u114 114),Z1338,Z1338⟩,⟨(R u106 Z2179 106),Z5812,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2937 121),Z7160,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z659,Z4186,Z659,Z659⟩,⟨(R u30 Z1519 30),(R (R (R Z5030 u79 79) u109 109) u114 114),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2358,Z6242,Z2358,Z2358⟩,⟨(R u30 Z3178 30),Z7385,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7788,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z4679 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z5257,Z1871,Z1871⟩,⟨Z2683,Z6742,Z2683,Z2683⟩⟩,⟨⟨Z254,Z3832,Z254,Z254⟩,⟨Z1182,(R Z4790 u78 78),Z1182,Z1182⟩,⟨Z2026,Z5585,Z2026,Z2026⟩,⟨(R u53 Z2821 53),(R Z6943 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4057 u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1387 91),(R Z4905 u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2210,(R Z5860 u114 114),Z2210,Z2210⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7197 u16 16),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z724,(R Z4283 u109 109),Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z5054 u79 79),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2419,(R Z6300 u16 16),Z2419,Z2419⟩,⟨(R u128 (R u112 Z3293 112) 128),(R Z7431 u16 16),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,Z7834,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z4722,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,Z5308,Z1939,Z1939⟩,⟨(R u53 Z2724 53),(R Z6781 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z311,Z3878,Z311,Z311⟩,⟨Z1231,(R Z4824 u78 78),Z1231,Z1231⟩,⟨Z2059,Z5703,Z2059,Z2059⟩,⟨(R Z2880 u64 64),(R Z7038 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4098 u79 79) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1430 91),(R Z4936 u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨(R u121 Z3037 121),Z7274,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z871,(R Z4398 u114 114),Z871,Z871⟩,⟨Z1712,(R Z5109 u114 114),Z1712,Z1712⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z6338 u16 16),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3353,(R Z7464 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1121,(R (R Z4747 u78 78) u79 79),Z1121,Z1121⟩,⟨Z1971,Z5388,Z1971,Z1971⟩,⟨(R u117 Z2747 117),Z6836,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3982 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z4856 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5738 u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2905 128),(R Z7078 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z595,Z4126,Z595,Z595⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z4996 u79 79) u114 114),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2276,Z6142,Z2276,Z2276⟩,⟨(R u128 Z3090 128),Z7317,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z924,Z4502,Z924,Z924⟩,⟨Z1796,(R (R Z5166 u109 109) u114 114),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6486,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R Z7486 u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,Z7702,(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z4618,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5206,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,Z6692,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,(R Z4773 u78 78),Z1162,Z1162⟩,⟨Z2010,(R Z5534 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2788 117),Z6914,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4036 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1370 91),(R (R Z4893 u78 78) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2183 106),(R Z5829 u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2941 121),(R Z7173 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4219,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1556 32),(R (R Z5034 u79 79) u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6260,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R Z3232 u64 64),Z7392,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7803,Z35⟩,⟨(R u53 Z1027 53),(R Z4692 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),Z5283,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2697,(R Z6749 u16 16),Z2697,Z2697⟩⟩,⟨⟨(R Z276 u78 78),Z3854,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1190 32),(R Z4795 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,(R Z5657 u114 114),Z2030,Z2030⟩,⟨(R u117 Z2835 117),Z6976,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4067 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1391 91),(R (R Z4915 u79 79) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2220,Z5866,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7212,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z730 u16 16),Z4298,(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u32 Z1611 32),(R Z5065 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2425 u48 48),(R Z6307 u16 16),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨(R u128 (R u112 Z3302 112) 128),(R Z7437 u16 16),(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,Z7846,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z4731,Z1070,Z1070⟩,⟨Z1954,Z5312,Z1954,Z1954⟩,⟨(R u53 Z2731 53),(R Z6786 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3883,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1235,(R (R Z4841 u78 78) u109 109),Z1235,Z1235⟩,⟨(R u112 Z2065 112),(R Z5719 u114 114),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u128 Z2893 128),(R Z7053 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4104 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R Z4948 u79 79),Z1447,Z1447⟩,⟨Z2250,Z6054,Z2250,Z2250⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7284,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z882,Z4415,Z882,Z882⟩,⟨(R Z1736 u42 42),Z5114,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6358,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3372,(R Z7469 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1126 u94 94),(R Z4751 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,(R Z5404 u114 114),Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z6860,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3993 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1294 30),(R (R Z4870 u78 78) u114 114),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u121 Z2125 121),Z5747,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z7112,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z603,Z4154,Z603,Z603⟩,⟨(R u30 Z1507 30),(R Z5001 u79 79),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u106 Z2284 106),Z6170,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 Z3097 128),Z7334,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z941 u27 27),Z4520,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,(R Z5171 u109 109),Z1808,Z1808⟩,⟨Z2582,Z6594,Z2582,Z2582⟩,⟨Z3422,Z7602,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,Z7723,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R Z4638 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z5227 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z6727,Z2670,Z2670⟩⟩,⟨⟨Z228,Z3806,Z228,Z228⟩,⟨Z1169,(R Z4779 u78 78),Z1169,Z1169⟩,⟨Z2016,Z5556,Z2016,Z2016⟩,⟨(R u53 Z2807 53),Z6928,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4044 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1375 91),(R Z4897 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2187 106),(R Z5834 u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2945 121),Z7185,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z716,Z4246,Z716,Z716⟩,⟨(R u32 Z1563 32),(R (R Z5044 u79 79) u114 114),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2401,Z6278,Z2401,Z2401⟩,⟨Z3237,(R Z7409 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,Z7810,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),Z4706,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),(R Z5289 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2710,Z6759,Z2710,Z2710⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1211,(R Z4814 u78 78),Z1211,Z1211⟩,⟨Z2046,Z5678,Z2046,Z2046⟩,⟨(R u117 Z2845 117),Z6989,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4080 u79 79),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1407 32),(R Z4920 u79 79),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2230,Z5871,Z2230,Z2230⟩,⟨(R u57 Z3002 57),Z7229,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4308,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5072,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,(R Z6318 u16 16),Z2444,Z2444⟩,⟨Z3317,(R Z7441 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1090 30),(R (R Z4735 u78 78) u79 79),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1961,Z5338,Z1961,Z1961⟩,⟨(R u117 Z2738 117),(R Z6790 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,(R Z3898 u79 79),Z334,Z334⟩,⟨(R u57 Z1254 57),(R Z4846 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2072,Z5723,Z2072,Z2072⟩,⟨Z2897,Z7066,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z580 68),(R Z4113 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,(R Z4967 u79 79),Z1473,Z1473⟩,⟨(R (R Z2265 u42 42) u48 48),Z6088,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3072,(R Z7296 u16 16),Z3072,Z3072⟩⟩,⟨⟨Z890,Z4470,Z890,Z890⟩,⟨Z1765,Z5137,Z1765,Z1765⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6422,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3380,(R Z7474 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3756,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1130,(R Z4757 u78 78),Z1130,Z1130⟩,⟨Z1982,Z5410,Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6874,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4004 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1305 30),(R Z4874 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u106 Z2169 106),(R Z5792 u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2929 57),Z7124,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z619,(R Z4167 u114 114),Z619,Z619⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5010 u79 79),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2316,Z6206,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7350,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z950,(R Z4592 u109 109),Z950,Z950⟩,⟨Z1816,(R Z5181 u114 114),Z1816,Z1816⟩,⟨Z2623,Z6634,Z2623,Z2623⟩,⟨Z3465,Z7656,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7779,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4646 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z5233,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R Z6733 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z249,Z3828,Z249,Z249⟩,⟨Z1177,(R Z4783 u78 78),Z1177,Z1177⟩,⟨Z2022,Z5581,Z2022,Z2022⟩,⟨(R u53 Z2817 53),(R Z6937 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z446,(R Z4052 u79 79),Z446,Z446⟩,⟨(R u91 Z1381 91),(R Z4901 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2194,(R Z5854 u114 114),Z2194,Z2194⟩,⟨(R u57 Z2950 57),(R Z7193 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z720,Z4258,Z720,Z720⟩,⟨Z1573,(R Z5049 u79 79),Z1573,Z1573⟩,⟨Z2415,Z6284,Z2415,Z2415⟩,⟨(R u128 Z3245 128),(R Z7425 u16 16),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3683,Z7823,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),Z4715,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5301 u114 114),Z1924,Z1924⟩,⟨(R Z2716 u114 114),Z6768,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z302,Z3874,Z302,Z302⟩,⟨Z1221,(R (R Z4820 u78 78) u114 114),Z1221,Z1221⟩,⟨(R Z2054 u48 48),(R Z5686 u109 109),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2857,Z7024,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z529 91),(R Z4088 u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1422 91),(R (R Z4929 u79 79) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2235,Z5982,Z2235,Z2235⟩,⟨(R u121 Z3027 121),Z7245,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4388,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5084,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2484 112),(R Z6330 u16 16),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3339,(R Z7457 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,(R (R Z4742 u78 78) u79 79),Z1108,Z1108⟩,⟨Z1966,(R Z5365 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6825,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3975 u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R (R Z4851 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z5728 u109 109),Z2083,Z2083⟩,⟨Z2901,(R Z7073 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z587 68),(R Z4118 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),(R Z4977 u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6106,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u128 Z3083 128),(R Z7302 u16 16),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4491 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1782,(R Z5157 u109 109),Z1782,Z1782⟩,⟨(R u112 Z2502 112),Z6466,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3386,(R Z7479 u16 16),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3776,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1150,(R Z4763 u78 78),Z1150,Z1150⟩,⟨Z1995,Z5414,Z1995,Z1995⟩,⟨(R u53 Z2760 53),Z6897,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4016 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R (R Z4879 u78 78) u109 109),Z1328,Z1328⟩,⟨(R u106 Z2175 106),(R Z5806 u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2933 121),Z7148,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4175,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5025 u79 79),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2321,Z6224,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7375,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4604,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z5188,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z6654,Z2645,Z2645⟩,⟨Z3491,Z7670,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32143 ok32143)
