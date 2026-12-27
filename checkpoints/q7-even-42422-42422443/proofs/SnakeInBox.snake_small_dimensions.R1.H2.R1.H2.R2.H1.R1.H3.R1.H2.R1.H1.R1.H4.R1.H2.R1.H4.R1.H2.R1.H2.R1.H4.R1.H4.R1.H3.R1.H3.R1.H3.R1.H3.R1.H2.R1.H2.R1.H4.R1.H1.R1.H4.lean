import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s39189 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277113) (lf 6789122473134578204686) (lf 548869)) (node (lf 88859811084653856798556166) (lf 112159246368844) (lf 8560289137286418513952) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 8486322028001467220020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 1022398488668962828) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1384601) (lf 3228009) (lf 8559982885914686996500) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1117010363385823237) (lf 8560172060188781084734) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 918834384776822838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 925807) (lf 1022413882771505178) (lf 925807) (lf 925807))) (node (node (lf 10403094675) (lf 94563234840583) (lf 6051252714582900473878) (lf 10403094675)) (node (lf 31339772698647) (lf 8264952087519248678956) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 8855401027962940342330) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 1022439175700070488) (lf 16980549861) (lf 16980549861))) (node (node (lf 156132396138508) (lf 1008905281637974068) (lf 7010591495007622332442) (lf 156132396138508)) (node (lf 2072763) (lf 98961281417262) (lf 2072763) (lf 2072763)) (node (lf 53332287299617) (lf 1080987063388209230) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 7231916387398939181068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3293511) (lf 7674593210272011567118) (lf 1597575)) (node (lf 3825541157) (lf 1117004866700378188) (lf 6789194543922755797030) (lf 3825541157)) (node (lf 14564270279) (lf 8265060178308352278580) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 1022439170599796748) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7453250302387237781643) (lf 3473779) (lf 7305649324896429572116) (lf 7453250302387237781643)) (node (lf 11879686313) (lf 1135030259721961477) (lf 8560289158177139441734) (lf 11879686313)) (node (lf 132505178579089) (lf 1080963973643927606) (lf 132505178579089) (lf 132505178579089)) (node (lf 111225344864161882050265136) (lf 1022435873407041568) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 1035922481221517356) (lf 7231871356900223533078) (lf 810731505810817156)) (node (lf 100617327796375) (lf 8264979109117012951084) (lf 100617327796375) (lf 100617327796375)) (node (lf 103971162662587912732344344) (lf 9298239979323086733370) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375563279) (lf 100064484245558) (lf 8191327230915257237530) (lf 6375563279)) (node (lf 516151) (lf 102259816349742) (lf 516151) (lf 516151)) (node (lf 843875) (lf 1026943867054456916) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 8191237151226128269324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3391829) (lf 7969849201842958352398) (lf 1613957)) (node (lf 3154485291) (lf 136348502523982) (lf 8560118009296671146032) (lf 3154485291)) (node (lf 1679437) (lf 1035926877187506228) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1044959917650018318) (lf 1941731) (lf 1941731))) (node (node (lf 5301985295) (lf 3539325) (lf 7674674278363839266836) (lf 5301985295)) (node (lf 12550840499) (lf 1117019160351539302) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 9150611981338590085174) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 1044959919260631078) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 112155286683653) (lf 8191210135125922136086) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1026915279751987244) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454455960) (lf 8265105227498765598796) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641107641) (lf 8191029985643268849676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813457) (lf 1135007170716205110) (lf 7010555469509138186272) (lf 15100813457)) (node (lf 13356277955) (lf 123151745400878) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 8855446079352376918102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 7674512145478718750734) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3473761) (lf 6124994653782087483412) (lf 598033)) (node (lf 11068532859376786292772) (lf 131948912214023) (lf 7231979461982978293816) (lf 11068532859376786292772)) (node (lf 15906513101) (lf 9150611980239078457396) (lf 15906513101) (lf 15906513101)) (node (lf 7315693645) (lf 1022439171136667668) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 131950455947269) (lf 8191291198819703324692) (lf 5436088337)) (node (lf 11363716797751741415444) (lf 819749693805674540) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232641372183) (lf 102260219166778) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 972881979761164350) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 136348502523950) (lf 7969714100451206758426) (lf 14563877013)) (node (lf 1531963) (lf 8486511174787770613804) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 9298239989218691383372) (lf 6510338127) (lf 6510338127)) (node (lf 1024097) (lf 7231844329804901122060) (lf 1024097) (lf 1024097))) (node (node (lf 88255274378863047984037892) (lf 1026922976333217799) (lf 8191210140623480274976) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1080987063388209198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 8855473106447699329120) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309873) (lf 8559964868217642598414) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 7674566188674247294990) (lf 286731)) (node (lf 127005875298467) (lf 963882479503720524) (lf 7231871364596804927524) (lf 127005875298467)) (node (lf 4899528773) (lf 7527109350565335220276) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 1022407284762116108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3359083) (lf 6789122476433113088020) (lf 1006739467)) (node (lf 34637770711055) (lf 1135024762902249558) (lf 8191291221909447508030) (lf 34637770711055)) (node (lf 62128917192783) (lf 8855355989767643299894) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 1022431474957811738) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 94563637493767) (lf 7010483406417541988374) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 9150395803058917769260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 8486511182484352008250) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 5682236762817187397644) (lf 2023543) (lf 2023543))) (node (node (lf 4228128795) (lf 1080962874132037637) (lf 7231979445490303877146) (lf 4228128795)) (node (lf 2072749) (lf 1116991671687872558) (lf 2072749) (lf 2072749)) (node (lf 15101321433) (lf 1080989262411497550) (lf 15101321433) (lf 15101321433)) (node (lf 3227913) (lf 8560081960708442816524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3440973) (lf 7231916388498450808846) (lf 1335443)) (node (lf 7046897705) (lf 117653516173317) (lf 8560081975002093977638) (lf 7046897705)) (node (lf 15638012101) (lf 9150503893848021368884) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 1022401787338113038) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5167521805) (lf 3408249) (lf 6789149498030877360148) (lf 5167521805)) (node (lf 132503030833297) (lf 1035953267547095140) (lf 8560289168072744091736) (lf 132503030833297)) (node (lf 1008921229187940496) (lf 8412679167994082541622) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507057856721) (lf 1022418281489170468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838921751) (lf 1116987273641295877) (lf 7010555464011580047382) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 9150422824656682041388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 1008918473160114252) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375858199) (lf 963870381587218437) (lf 6789140497428692369440) (lf 6375858199)) (node (lf 1564857) (lf 1035930175722176558) (lf 1564857) (lf 1564857)) (node (lf 1859779) (lf 1135030259721961556) (lf 1859779) (lf 1859779)) (node (lf 3473693) (lf 8560262104693537964044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 581639) (lf 3539285) (lf 8191237152325639897102) (lf 581639)) (node (lf 3959775267) (lf 117653516222469) (lf 8191210149419573297200) (lf 3959775267)) (node (lf 12249124497688531386436) (lf 8265105214304626065460) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 1022408384810631188) (lf 1958091) (lf 1958091))) (node (node (lf 79174434898054) (lf 3441023) (lf 7231979442191768993812) (lf 79174434898054)) (node (lf 12282388643) (lf 1135033558995271782) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 9150666024534118629430) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 1022439173015715888) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 8926167086) (lf 8191246163922941165590) (lf 2214797333)) (node (lf 12416639129) (lf 963864884029325356) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 9150548943038434689100) (lf 1728667) (lf 1728667)) (node (lf 1121531563521802424) (lf 6789095450437302304780) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87650737709102135901454371) (lf 102263507501114) (lf 7969786161343779700768) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 138546787237934) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 8855464093750886432854) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440941) (lf 5682272792713718054926) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1106053) (lf 3391845) (lf 7674521155976508391444) (lf 1106053)) (node (lf 97318390292645) (lf 138546787287045) (lf 8560145035292481929272) (lf 97318390292645)) (node (lf 15906480269) (lf 9298194940028278063156) (lf 15906480269) (lf 15906480269)) (node (lf 7315497005) (lf 1022407285433204758) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 810742494416699397) (lf 8560289130689348747284) (lf 11879456911)) (node (lf 12148170901) (lf 963864884029014060) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215052822) (lf 1080966172667134010) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599349) (lf 1022425980218163268) (lf 8389599349) (lf 8389599349))) (node (node (lf 7969822190145161576596) (lf 819754091852234757) (lf 7010501423015074758682) (lf 7969822190145161576596)) (node (lf 1414162721943142426) (lf 8486529189186280128556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 778327) (lf 125351037141070) (lf 778327) (lf 778327)) (node (lf 8389599345) (lf 8191075021639542636556) (lf 8389599345) (lf 8389599345))) (node (node (lf 125906229436579) (lf 1080966172666970117) (lf 7969876233336327274528) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 1135032458745249838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 9298240000213807661152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 6493947546356924235790) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 6125057700878335901710) (lf 77978150488493595035746308)) (node (lf 1035927981128999046) (lf 1026932874152804428) (lf 7010555471708161441828) (lf 1035927981128999046)) (node (lf 5436416069) (lf 8412553066105004310580) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 1022418279878557708) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3506539) (lf 7969714097152671875092) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 1035951068523839584) (lf 7969885260326791331908) (lf 91277957943849737030778894)) (node (lf 101553901350691461298487368) (lf 963870381587415094) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7449731119) (lf 1022407286104293408) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 1008900880973791237) (lf 7969714098252183502870) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 8486529196882861523002) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 6493893502061884063756) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612439) (lf 1116991672560844852) (lf 8191210137324945391642) (lf 6375612439)) (node (lf 34638576148527) (lf 100060793061422) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179297) (lf 1135039055815114830) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 8191183108030599725068) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3408207) (lf 8560081961807954444302) (lf 1089541)) (node (lf 15637749927) (lf 125353251864654) (lf 8560118003799113007142) (lf 15637749927)) (node (lf 1663051) (lf 1008905279020580916) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1022413881966198798) (lf 892971) (lf 892971))) (node (node (lf 112711552835723) (lf 3187075) (lf 6789194534027151147028) (lf 112711552835723)) (node (lf 1466419) (lf 1080989263955099748) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 9298122883533751631926) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 1022439172210409508) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782161559) (lf 1135001673158066220) (lf 7010591492808599076886) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7896125292435443646508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043033) (lf 1135019264605536332) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121032761) (lf 8559955859918876213260) (lf 8121032761) (lf 8121032761))) (node (node (lf 10551960982613844475918) (lf 1035927976698888197) (lf 8191093047033168429088) (lf 10551960982613844475918)) (node (lf 12819243169) (lf 112155421147182) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076773038304280644) (lf 1135032458745249876) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490079) (lf 5903624714399380570126) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1630343) (lf 3473751) (lf 8560181040999756775438) (lf 1630343)) (node (lf 11611234443) (lf 123151745449991) (lf 8191237171017337569328) (lf 11611234443)) (node (lf 12249124497688531337228) (lf 9298122882434240004148) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1663147) (lf 1022421578950361108) (lf 1663147) (lf 1663147))) (node (node (lf 1140973581) (lf 3277185) (lf 8191210134026410508308) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 1135039056419192944) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974708232082422267924) (lf 918836584202731578) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023669) (lf 1022424879901212728) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 123154228576302) (lf 8560289131788860375062) (lf 5972959257)) (node (lf 12416622761) (lf 1080958476085788716) (lf 12416622761) (lf 12416622761)) (node (lf 2072801) (lf 9150593979034708475980) (lf 2072801) (lf 2072801)) (node (lf 2072701) (lf 7969687071156861091852) (lf 2072701) (lf 2072701))) (node (node (lf 11476983971) (lf 102263641767994) (lf 7674674284960909033504) (lf 11476983971)) (node (lf 55530236715075) (lf 136347495596078) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273252903) (lf 9150621006130030886998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359023) (lf 6493929531958414721038) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646727) (lf 3539301) (lf 6125012668180596998164) (lf 1646727)) (node (lf 11611234445) (lf 1026938369496236037) (lf 8191246182614638837816) (lf 11611234445)) (node (lf 44535523106831) (lf 7527109351664846848054) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 1022425977131155478) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 837764092583575557) (lf 6789095455934860443670) (lf 14026940557)) (node (lf 101716973625493) (lf 1116987273641312300) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1008908577555513402) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 1044959921273897028) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 918833285130780677) (lf 7010510430214329516058) (lf 12550627467)) (node (lf 12819325083) (lf 8855473077860397006892) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 138546787287118) (lf 1843297) (lf 1843297)) (node (lf 1729450434685173856) (lf 7010501415318493364236) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 8412490009117514285188) (lf 1116994971095728186) (lf 7969885240535582031904) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1135039055815114798) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9298240002412830916708) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 7305604285601620901902) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 7305649321597894688782) (lf 1597573)) (node (lf 3288670247) (lf 1035940073541779532) (lf 7231979450987862016036) (lf 3288670247)) (node (lf 7047094345) (lf 9297996781644673400884) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 1022425976460066828) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3539313) (lf 6493992585651732906004) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 1117015860944044037) (lf 8560226106682844512324) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 1135007169977630774) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161873) (lf 1022421579755667488) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801155093) (lf 1026915281966759980) (lf 6493992586751244533782) (lf 46732801155093)) (node (lf 101717107859607) (lf 9297978762848117375020) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 8855473085556978401338) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 8190993956846249820172) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 1135006071204577332) (lf 8191246166121964421146) (lf 1812127759)) (node (lf 4228341807) (lf 1080963973643681838) (lf 4228341807) (lf 4228341807)) (node (lf 15101206689) (lf 1035945568885194836) (lf 15101206689) (lf 15101206689)) (node (lf 3244303) (lf 7969849200743446724620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3244369) (lf 8191183109130111352846) (lf 565253)) (node (lf 12416589993) (lf 131950321729614) (lf 8191210143922015158310) (lf 12416589993)) (node (lf 1679563) (lf 1116991671688085556) (lf 1679563) (lf 1679563)) (node (lf 811051) (lf 1022431474152505358) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7969786154746709934100) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 1135032459483644004) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 9150593966940080570422) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367650955440) (lf 1022421580158320678) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7896026202252887867526) (lf 100064484048942) (lf 8191183113528157863958) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 8855355984270085161004) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 1035940071327039564) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905775456473) (lf 6124994649384040972300) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270353) (lf 1080963975187660854) (lf 7674593220167616217120) (lf 270353)) (node (lf 12416589985) (lf 1117004865827602478) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132933) (lf 1117024657037197396) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 6789068429939049660430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335877) (lf 3277145) (lf 8560289127390813863950) (lf 335877)) (node (lf 1417261) (lf 126450682986501) (lf 7969930285327948841008) (lf 1417261)) (node (lf 13758980237) (lf 9150593965840568942644) (lf 13758980237) (lf 13758980237)) (node (lf 8389533805) (lf 1022431474555158548) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731789) (lf 100064618266629) (lf 8191237155624174780436) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 1135043454465704056) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775721031) (lf 8486421110491804434490) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 1044959920468590648) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 131948911902725) (lf 7010483408616565243930) (lf 12416393367)) (node (lf 136901614280857) (lf 8412679162496524402732) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 8855473095452583051340) (lf 1826911) (lf 1826911)) (node (lf 778303) (lf 6125039685380314759180) (lf 778303) (lf 778303))) (node (node (lf 55528894275619) (lf 1008908580038639674) (lf 7231979448788838760480) (lf 55528894275619)) (node (lf 55530505183301) (lf 1117010363385823278) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 8486529217773582450784) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 7305586271203111387150) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646725) (lf 3457383) (lf 7305604288900155785236) (lf 1646725)) (node (lf 15906250925) (lf 1035945571099918422) (lf 8560289150480558047288) (lf 15906250925)) (node (lf 52232104501263) (lf 8486340043499488362550) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 1044959918186889238) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252850316) (lf 918828890909671468) (lf 7674539171474529533974) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 7527082324569524437036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1116994970223018042) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 1044959921408114758) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111373) (lf 98961684070405) (lf 7674638252865355120666) (lf 1812111373)) (node (lf 105015911276699) (lf 9298276000423524368428) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338129) (lf 1080981565829988430) (lf 6510338129) (lf 6510338129)) (node (lf 3416479) (lf 7231871351402665394188) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 1135009369605242938) (lf 8191291205416773091360) (lf 1368103)) (node (lf 127008023060679) (lf 819754093462863924) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 9298276037806919712880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522871) (lf 8559982882616152113166) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3309881) (lf 7010483402019495477262) (lf 90119)) (node (lf 88859811120682653817520134) (lf 112155823800325) (lf 6494001601647080685604) (lf 88859811120682653817520134)) (node (lf 1035945575462789254) (lf 8855256909476329340980) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404901) (lf 1022399588180606988) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1646745) (lf 3260777) (lf 6051252713483388846100) (lf 1646745)) (node (lf 34637904994343) (lf 1117010364392734806) (lf 7674737351848366751806) (lf 34637904994343)) (node (lf 1712209) (lf 918834385179476022) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1022421579353014298) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 94567060324396) (lf 6125039690877872898070) (lf 12013707411)) (node (lf 65424767508503) (lf 8412526040109193527340) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068439) (lf 9150548933142830039098) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 1044959922616074328) (lf 16980549813) (lf 16980549813))) (node (node (lf 156132798791692) (lf 1026919677798285317) (lf 7674674281662374150170) (lf 156132798791692)) (node (lf 12550840493) (lf 1008905279020367918) (lf 12550840493) (lf 12550840493)) (node (lf 6510288929) (lf 1117015860944044110) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 7674638245168773726220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3342663) (lf 7969741115451901263886) (lf 1204363)) (node (lf 7046766629) (lf 1135019264605519877) (lf 7010555472807673069606) (lf 7046766629)) (node (lf 15638012103) (lf 8412634130898297126964) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1044959917515800588) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3506547) (lf 7674584206371291693076) (lf 1155085)) (node (lf 132503030833321) (lf 1135030260326170720) (lf 8191327260602071187536) (lf 132503030833321)) (node (lf 132506252353737) (lf 1116992771199762486) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 1022439171941974048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 98966046916740) (lf 1035922479140667399) (lf 7305658333195195957270) (lf 98966046916740)) (node (lf 105015642742935) (lf 8412553061706957799468) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297584173080) (lf 9298276008120105762874) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375858203) (lf 100061195714565) (lf 8560262112390119358490) (lf 6375858203)) (node (lf 516143) (lf 102260219002926) (lf 516143) (lf 516143)) (node (lf 811043) (lf 1035951066443415636) (lf 811043) (lf 811043)) (node (lf 3375389) (lf 8191291194421656813580) (lf 3375389) (lf 3375389)))) (node (node (node (lf 122887) (lf 3424597) (lf 8191210130727875624974) (lf 122887)) (node (lf 3959791659) (lf 138546787237893) (lf 7231979457584931782704) (lf 3959791659)) (node (lf 44535388921925) (lf 1080962874132299828) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941707) (lf 1022401787740766228) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 7969822183543728963604) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 1117019160485757030) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 9298185933928534933558) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 1022418282294476848) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 112159112134702) (lf 7305793441184017317910) (lf 2214797335)) (node (lf 12416639157) (lf 1080958476085739564) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 8412679180088710447180) (lf 1827027) (lf 1827027)) (node (lf 136904835801273) (lf 5903651734897633214476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123156108083344) (lf 918836583665713157) (lf 7231916398394055458848) (lf 123156108083344)) (node (lf 13624713411) (lf 126450682937390) (lf 13624713411) (lf 13624713411)) (node (lf 134706081079493) (lf 9150593984532266614870) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227943) (lf 7969660050658608447502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598041) (lf 3490145) (lf 6789077440436839301140) (lf 598041)) (node (lf 90673421184014633310388236) (lf 136347495596037) (lf 7674701319752812838968) (lf 90673421184014633310388236)) (node (lf 14027432077) (lf 9298185932829023305780) (lf 14027432077) (lf 14027432077)) (node (lf 7315693613) (lf 1044959918052671508) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 131950321729543) (lf 8560226080294565445652) (lf 5436219409)) (node (lf 12416622771) (lf 837764092583591980) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215151174) (lf 963872580610670650) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 1022435875420307518) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 138546786975749) (lf 8191075029336124031002) (lf 12416458905)) (node (lf 1414164371814629418) (lf 8855446056262632734764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794719) (lf 9298276018015710412876) (lf 794719) (lf 794719)) (node (lf 991345) (lf 7305631306099873546252) (lf 991345) (lf 991345))) (node (node (lf 88255274414891845003001860) (lf 1026922978682372154) (lf 8560145022098342395936) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 1117015860944044078) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 9150621011627589025888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326257) (lf 5903651735997144842254) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 7969714093854136991758) (lf 548875)) (node (lf 819747502366670982) (lf 1008918473160097797) (lf 7305658340891777351716) (lf 819747502366670982)) (node (lf 5436416071) (lf 837768491972378676) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 1022408384273760268) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812045835) (lf 3391851) (lf 7010483405318030360596) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 1026943869269082208) (lf 8560226103384309628990) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 9150503894947532996662) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 1022435873004388378) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 94567060373548) (lf 7231844335302459260950) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 9297969755648862617644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 8855446063959214129210) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991351) (lf 5903597691702104670220) (lf 991351) (lf 991351))) (node (node (lf 6375612443) (lf 1080962875541815348) (lf 7305766421785276301338) (lf 6375612443)) (node (lf 16980025517) (lf 1135006070465789998) (lf 16980025517) (lf 16980025517)) (node (lf 15101321425) (lf 1135032458745249870) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 7010591487311040937996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3457357) (lf 7305703364793423233038) (lf 1597587)) (node (lf 11342766245) (lf 117656804573262) (lf 7010591501604692099110) (lf 11342766245)) (node (lf 14564335817) (lf 9298077846437966217268) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1022405085873045518) (lf 909421) (lf 909421))) (node (node (lf 5167751181) (lf 3424633) (lf 7010510426915794632724) (lf 5167751181)) (node (lf 16174686377) (lf 1035953267681312868) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823225868432) (lf 8486466144289054965814) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057856689) (lf 1022421580024102948) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546404981246148614) (lf 1116987274514333740) (lf 7674638250666331865110) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 9297996777246626889772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 1035940071326990412) (lf 136904298930391) (lf 136904298930391)) (node (lf 1117028512710705334) (lf 7674512144379207122956) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375858191) (lf 1008906381149601846) (lf 7010501426313609642016) (lf 6375858191)) (node (lf 1564849) (lf 1080966172666970158) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 1035953265466703956) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 8560289126291302236172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1171591) (lf 3359063) (lf 8560172033800502018062) (lf 1171591)) (node (lf 3959775243) (lf 117656804573268) (lf 8560145030894435418160) (lf 3959775243)) (node (lf 12248998395249496195084) (lf 8486466143189543338036) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 792714904921833492) (lf 1958059) (lf 1958059))) (node (node (lf 9664848006) (lf 3473791) (lf 7305766418486741418004) (lf 9664848006)) (node (lf 12282388627) (lf 1117024657909678192) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 9298239977124063477814) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811059) (lf 1044959919931719728) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 117653515911173) (lf 8191291199919214952470) (lf 3825410069)) (node (lf 16711622839) (lf 1008900880974118956) (lf 16711622839) (lf 16711622839)) (node (lf 1663131) (lf 9298122895628379537484) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 7010456379322219577356) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 102263641718842) (lf 8191147090228696973344) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 117653516222510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 9150611998930776129622) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 5903633721598635327502) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187975) (lf 3424613) (lf 7969669061156398088212) (lf 1187975)) (node (lf 11879686315) (lf 138547391594580) (lf 7969876246530466807864) (lf 11879686315)) (node (lf 8707800064226900869260) (lf 9150666023434607001652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 1022408384944848918) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 810742499852582956) (lf 5903651740395191353366) (lf 14026940559)) (node (lf 12416622757) (lf 1008900880973807660) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038389123694614) (lf 1116994970222968890) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 1022431477776384068) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 819754097153851444) (lf 7969732114849716273178) (lf 1269787)) (node (lf 11584834533905444192282) (lf 8855464070661142249516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778319) (lf 126450682986574) (lf 778319) (lf 778319)) (node (lf 8389599329) (lf 8560009903114404757516) (lf 8389599329) (lf 8389599329))) (node (node (lf 125905692598437) (lf 1080966174076698682) (lf 8191237162221244547104) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 1080990361923141678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 9298276029010826690656) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473717) (lf 6789095451536813932558) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 6789140487533087719438) (lf 1138821)) (node (lf 1035927981061849222) (lf 1026932871938015239) (lf 7674638258362913259556) (lf 1035927981061849222)) (node (lf 5973286981) (lf 8486340042399976734772) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 855760901658624012) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3539307) (lf 8191075026037589147668) (lf 11476770955)) (node (lf 1450033) (lf 1035951068658057312) (lf 8191246189211708604484) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1026920777310126134) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194343) (lf 1022408385615937568) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 1008900883457245228) (lf 8191075027137100775446) (lf 1220629)) (node (lf 101717107957911) (lf 8412535047308448284716) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 8855464078357723643962) (lf 53332287348821) (lf 53332287348821)) (node (lf 974951) (lf 7010402336126691033100) (lf 974951) (lf 974951))) (node (node (lf 4228128783) (lf 1116991672695062580) (lf 7969876230037792391194) (lf 4228128783)) (node (lf 4228341815) (lf 100061195714606) (lf 4228341815) (lf 4228341815)) (node (lf 123710025113761) (lf 1135043453861691470) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 7231979437793722482700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3440975) (lf 7010591488410552565774) (lf 106501)) (node (lf 11879653541) (lf 126450682937349) (lf 7231979452087373643814) (lf 11879653541)) (node (lf 5302231115) (lf 1026919677798498356) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 1022418280012775438) (lf 909411) (lf 909411))) (node (node (lf 112711552868493) (lf 3219847) (lf 7010555462912068419604) (lf 112711552868493)) (node (lf 3691421747) (lf 1117018060839911524) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 1044959919126413348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145171) (lf 98959536537605) (lf 7305739397988488773654) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 963882476215369804) (lf 136904298930377) (lf 136904298930377)) (node (lf 8120901689) (lf 5682272791614206427148) (lf 8120901689) (lf 8120901689))) (node (node (lf 10551960982613441822734) (lf 1035927978779656246) (lf 6494001599448057430048) (lf 10551960982613441822734)) (node (lf 1515697) (lf 112155823800366) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280612) (lf 1080990361923141716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522851) (lf 6051198666989325418510) (lf 3522851) (lf 3522851)))) (node (node (node (lf 598023) (lf 3490135) (lf 8191291195521168441358) (lf 598023)) (node (lf 12550758563) (lf 123154362794068) (lf 8560172052492199690288) (lf 12550758563)) (node (lf 114912724082885) (lf 8412724202890844700724) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986468854513834) (lf 1022424877485293588) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 2214731791) (lf 3309953) (lf 8560145015501272629268) (lf 2214731791)) (node (lf 1482805) (lf 1135039055815114759) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 7896125300132025040954) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007267) (lf 1022431476971077688) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 125353251864622) (lf 6125039693076896153626) (lf 5973155865)) (node (lf 12416622745) (lf 1116987273641623596) (lf 12416622745) (lf 12416622745)) (node (lf 2072781) (lf 9298167931624653324364) (lf 2072781) (lf 2072781)) (node (lf 208915598835820) (lf 8191048000041778364428) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 8338730055520019054755) (lf 963872583764852794) (lf 7969822190140798730272) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 138546787287086) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 9298194958719975735382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 6789077437138304417806) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187973) (lf 3359079) (lf 6493947549655459119124) (lf 1187973)) (node (lf 11879686309) (lf 1026938371710943318) (lf 7969930289725995352120) (lf 11879686309)) (node (lf 52232238784527) (lf 837769591886659638) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 1022431474689376278) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 837764097616855084) (lf 7010456384819777716246) (lf 11879587985)) (node (lf 134702591025301) (lf 1135001672419229740) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 1026922976333430842) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 1022431477910601798) (lf 8389566517) (lf 8389566517))) (node (node (lf 102264984453258) (lf 918833288956182580) (lf 6789194537325686030362) (lf 102264984453258)) (node (lf 12550824107) (lf 9298194935630231552044) (lf 12550824107) (lf 12550824107)) (node (lf 53332690018385) (lf 1008923970718318670) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 1116994970222804999) (lf 8191246169420499304480) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 1135043453861691438) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 9298276031209849946212) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 7674539167076483022862) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 8191093037137563779086) (lf 1138823)) (node (lf 3825541159) (lf 1080976069681348684) (lf 7969849213937586257956) (lf 3825541159)) (node (lf 7047159881) (lf 918833285265195060) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 1022431474018287628) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3359091) (lf 6789140490831622602772) (lf 13624270987)) (node (lf 91882494582086001678942224) (lf 1117015861816655968) (lf 8560262135479863541828) (lf 91882494582086001678942224)) (node (lf 132505178579145) (lf 963870381587464246) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161841) (lf 1022424878290599968) (lf 7584161841) (lf 7584161841))) (node (node (lf 5704687637) (lf 1026915279751708679) (lf 7010501420816051503126) (lf 5704687637)) (node (lf 135802102669479) (lf 7527109346167288709164) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 9150620990736868098106) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 8559928838321111941132) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079639) (lf 837769595174993974) (lf 7969930273233320935450) (lf 4228079639)) (node (lf 516155) (lf 1116992771199516718) (lf 516155) (lf 516155)) (node (lf 123709622460577) (lf 1080981565829988436) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 8191210129628363997196) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155205) (lf 3260753) (lf 7231979438893234110478) (lf 1155205)) (node (lf 15637815465) (lf 131950455947342) (lf 8560145025396877279270) (lf 15637815465)) (node (lf 13758980235) (lf 1135006070466002996) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 972855591482097678) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 3441021) (lf 8191147083631627206676) (lf 918828891447050372)) (node (lf 3959873587) (lf 1080990361923141637) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 9298167919530025418806) (lf 1761491) (lf 1761491)) (node (lf 1085497268139327664) (lf 1022424878693253158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963870386017198214) (lf 100064618266670) (lf 7305766419586253045782) (lf 963870386017198214)) (node (lf 66524279136281) (lf 9150503889449974857772) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454570648) (lf 1080976068271833164) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456441) (lf 7010438364923710062604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 794657) (lf 1116992772072472630) (lf 7969741125347505913888) (lf 794657)) (node (lf 104465954111648) (lf 1135019264605519918) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132901) (lf 1135039055815114836) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260709) (lf 7010429358823966933006) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598021) (lf 3293529) (lf 5682272796012252938260) (lf 598021)) (node (lf 24741897609229) (lf 126452763508820) (lf 8191291214212866113584) (lf 24741897609229)) (node (lf 14027432133) (lf 9298167918430513791028) (lf 14027432133) (lf 14027432133)) (node (lf 7584194637) (lf 972858890016981012) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 100064484048903) (lf 8560172037099036901396) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 1135043453861691399) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232775720983) (lf 8855355991966666555450) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 1022424880303865918) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 131950321729582) (lf 7231844337501482516506) (lf 14563877015)) (node (lf 16711622825) (lf 8855401020266358947884) (lf 16711622825) (lf 16711622825)) (node (lf 6510338135) (lf 9150621000632472748108) (lf 6510338135) (lf 6510338135)) (node (lf 1720439936224313406) (lf 6493974566855176880140) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 55528894308389) (lf 1008908580172857402) (lf 7305766425083811184672) (lf 55528894308389)) (node (lf 55531042054213) (lf 1135024762163740718) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 8855464099248444571744) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211569) (lf 7674521152677973508110) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253521) (lf 3506535) (lf 7674539170375017906196) (lf 1253521)) (node (lf 11611185293) (lf 1080981565829988357) (lf 7305793463174249873470) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 8855274924974350483510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 1022405086678351898) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 918828887084204039) (lf 7969687076654419230742) (lf 1204243)) (node (lf 1499191) (lf 810742496161595436) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1135009369000935482) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 1022435876628267088) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214764557) (lf 98964972666932) (lf 7969786158045244817434) (lf 2214764557)) (node (lf 855786745484361882) (lf 819754091852234798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332689952801) (lf 1117010363385823310) (lf 53332689952801) (lf 53332689952801)) (node (lf 3449251) (lf 7969741114352389636108) (lf 3449251) (lf 3449251))) (node (node (lf 56628003282983) (lf 1135009369739460666) (lf 8560226086891635212320) (lf 56628003282983)) (node (lf 127008023044291) (lf 819754093865517108) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 639588119544446988) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178809) (lf 6051252710184853962766) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286727) (lf 3359035) (lf 7231844330904412749838) (lf 286727)) (node (lf 88859811120685952419553286) (lf 112159112200268) (lf 6789149506826970382372) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 9150404814656219037748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835916005) (lf 1022401787203895308) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1646761) (lf 3309929) (lf 6125039689778361270292) (lf 1646761)) (node (lf 26941189316623) (lf 1135024762163740677) (lf 8191246185913173721150) (lf 26941189316623)) (node (lf 53331750412365) (lf 8265060179407863906358) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 1022424877887946778) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 94563637493765) (lf 6493974572352735019030) (lf 14161191059)) (node (lf 30239992635415) (lf 8486313016404165951532) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 9298122885732774887482) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 1044959923018727518) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813719) (lf 1026919680013271092) (lf 7969822186842263846938) (lf 2214813719)) (node (lf 1482925) (lf 1035926877187244078) (lf 1482925) (lf 1482925)) (node (lf 6510223393) (lf 1135030259721961550) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3244363) (lf 8191102044336818536462) (lf 1335435)) (node (lf 3825606697) (lf 1135019265209892940) (lf 7969786164642314584102) (lf 3825606697)) (node (lf 14027399365) (lf 8486421107193269551156) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 1022398488803180558) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3020005387) (lf 3539315) (lf 8191093040436098662420) (lf 3020005387)) (node (lf 11879686289) (lf 1135030260460388448) (lf 8560262142076933308496) (lf 11879686289)) (node (lf 132506252353681) (lf 1135007169977679926) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 1044959918857977888) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 98966248267908) (lf 1080958477495304236) (lf 7674593214670058078230) (lf 98966248267908)) (node (lf 135802505322663) (lf 8486340038001930223660) (lf 135802505322663) (lf 135802505322663)) (node (lf 103972048137830297584074776) (lf 112155823816780) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228046863) (lf 100064484294710) (lf 6125057710773940551712) (lf 4228046863)) (node (lf 12819325111) (lf 1008908577555300398) (lf 12819325111) (lf 12819325111)) (node (lf 1876195) (lf 1080987063388209236) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 8560226075896518934540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3473749) (lf 7305793436785970806798) (lf 188423)) (node (lf 3154468899) (lf 138547391594574) (lf 7674701315354766327856) (lf 3154468899)) (node (lf 42336231399437) (lf 1116991671688134708) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 1022405086275698708) (lf 1941675) (lf 1941675))) (node (node (lf 79174434898054) (lf 3383707) (lf 8191183112428646236180) (lf 79174434898054)) (node (lf 12148170899) (lf 1135033558256893957) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 8855473083357955145782) (lf 48933972369477) (lf 48933972369477)) (node (lf 974931) (lf 1022424879364341808) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 5234868229) (lf 7674728322658879438870) (lf 3825410071)) (node (lf 136901614297269) (lf 1116987273641574444) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 8486466156383682871372) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933528) (lf 6125012663782550487052) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1335331) (lf 918836587491065914) (lf 7305703374689027883040) (lf 1335331)) (node (lf 14161584323) (lf 131948912164910) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 9298167937122211463254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 8191020979543525720078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3514795) (lf 7010438369321756573716) (lf 598057)) (node (lf 11068532859376786292748) (lf 136348368306260) (lf 7969849224932702535736) (lf 11068532859376786292748)) (node (lf 130306155323533) (lf 8855473082258443518004) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 1022401787874983958) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 94561087356933) (lf 8191327227616722354196) (lf 9731956877)) (node (lf 101716973740197) (lf 918828887084220460) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1008908577555464250) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1108019663920054450) (lf 1022439173955239998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563942553) (lf 138547391594542) (lf 8560009910810986151962) (lf 14563942553)) (node (lf 1414164371814629402) (lf 9150593961442522431532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376054863) (lf 117653516222542) (lf 6376054863) (lf 6376054863)) (node (lf 991329) (lf 7674566187574735667212) (lf 991329) (lf 991329))) (node (node (lf 88255274414894044227608580) (lf 1035930177802911802) (lf 7305793446681575456800) (lf 88255274414894044227608580)) (node (lf 125907840344261) (lf 1135030259721961518) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 9298194964217533874272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 6051225688587089690638) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 8191075022739054264334) (lf 286739)) (node (lf 1035920284480454790) (lf 1008918475643289676) (lf 8560036937906308562980) (lf 1035920284480454790)) (node (lf 5973286983) (lf 837768492375031860) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 792710506875322380) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033271307) (lf 3441003) (lf 7231844334202947633172) (lf 5033271307)) (node (lf 91277957880799342247591950) (lf 1026943869403299936) (lf 8191327250706466537534) (lf 91277957880799342247591950)) (node (lf 62127843418185) (lf 9298077847537477845046) (lf 62127843418185) (lf 62127843418185)) (node (lf 909391) (lf 1022439171539320858) (lf 909391) (lf 909391))) (node (node (lf 12013756563) (lf 963864884028997637) (lf 7305631311597431685142) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 6863008545114027376684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 9150593969139103825978) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 6051171644292049518604) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780943) (lf 1080962874132037639) (lf 7674701303260138422298) (lf 2214780943)) (node (lf 138550948823212) (lf 837769590141796398) (lf 138550948823212) (lf 138550948823212)) (node (lf 15101321377) (lf 1135033558256894030) (lf 15101321377) (lf 15101321377)) (node (lf 3293449) (lf 7231952416195958210572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3490125) (lf 7674638246268285353998) (lf 1597603)) (node (lf 11879653543) (lf 123154362794062) (lf 7674674288259443916838) (lf 11879653543)) (node (lf 15638077641) (lf 98961684283444) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1022407284896333838) (lf 893027) (lf 893027))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 7231871355800711905300) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 1080989263820882020) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898653840) (lf 8855401025763917086774) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057660081) (lf 1022424878559035428) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615582834835) (lf 1135001672419213317) (lf 8191147084731138834454) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 918828887218683948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 1080976068271784012) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 7969660049559096819724) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844508694) (lf 1026920777309929477) (lf 7674584212968361459744) (lf 10551960982613844508694)) (node (lf 1564833) (lf 1116994970222805038) (lf 1564833) (lf 1564833)) (node (lf 1876069) (lf 1080989262411497556) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 5534689832924518449166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3408215) (lf 7674737325460087685134) (lf 1237127)) (node (lf 11611234467) (lf 123151745449989) (lf 7305793455477668479024) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 8855401024664405458996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859787) (lf 1022413882368851988) (lf 1859787) (lf 1859787))) (node (node (lf 9597698182) (lf 3506559) (lf 7674701299961603538964) (lf 9597698182)) (node (lf 12550824099) (lf 1117024658043895920) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 9298276005921082507318) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 679987) (lf 855785090914435128) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 117656670355502) (lf 8560226081394077073430) (lf 5972893717)) (node (lf 136901614297257) (lf 1026915279752036396) (lf 136901614297257) (lf 136901614297257)) (node (lf 122059885199514) (lf 8412724216084984234060) (lf 122059885199514) (lf 122059885199514)) (node (lf 1121531562716496056) (lf 7305604284502109274124) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 102260219002885) (lf 8560081971703559094304) (lf 11476967587)) (node (lf 1613893) (lf 123151745450030) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 9298185951520720978006) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506477) (lf 6051207674188580175886) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253511) (lf 3457381) (lf 8191029990041315360788) (lf 1253511)) (node (lf 97318390292621) (lf 138547525812308) (lf 8191237175415384080440) (lf 97318390292621)) (node (lf 44535523139599) (lf 9298239976024551850036) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980517101) (lf 1022418280549646358) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715085) (lf 819749693805658117) (lf 6125012669280108625942) (lf 10805715085)) (node (lf 12416622741) (lf 1026915279751725100) (lf 12416622741) (lf 12416622741)) (node (lf 122610110882003) (lf 1135009369000886330) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 1022435875822960708) (lf 8121131061) (lf 8121131061))) (node (node (lf 483355) (lf 837768490630152197) (lf 8191093043734633545754) (lf 483355)) (node (lf 12819325107) (lf 9150611975841031946284) (lf 12819325107) (lf 12819325107)) (node (lf 15101321431) (lf 131948912214094) (lf 15101321431) (lf 15101321431)) (node (lf 8389533793) (lf 6125057699778824273932) (lf 8389533793) (lf 8389533793))) (node (node (lf 125906229502117) (lf 1080966172666970119) (lf 8560172043696106668064) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 1135033558256893998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 9150621013826612281444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506485) (lf 7010456380421731205134) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7010501416418004992014) (lf 1204357)) (node (lf 1384489) (lf 1035940071326973957) (lf 7010591500505180471332) (lf 1384489)) (node (lf 7047028805) (lf 8855274923874838855732) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1022421578413490188) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 3285391) (lf 8560009907512451268628) (lf 13624254603)) (node (lf 62125695688749) (lf 1080987064797626464) (lf 7969930296323065118788) (lf 62125695688749)) (node (lf 101553901350691461298487312) (lf 1080963973643878454) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16108085478) (lf 1022413883174158368) (lf 16108085478) (lf 16108085478))) (node (node (lf 3556941843) (lf 1008900883591462956) (lf 8560009908611962896406) (lf 3556941843)) (node (lf 105015777091735) (lf 8855256905078282829868) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 9150611983537613340730) (lf 66526426882133) (lf 66526426882133)) (node (lf 974935) (lf 7674485122781442850828) (lf 974935) (lf 974935))) (node (node (lf 6375612431) (lf 1135006070465789957) (lf 7674737332057157451802) (lf 6375612431)) (node (lf 4228341815) (lf 1008906378532012078) (lf 4228341815) (lf 4228341815)) (node (lf 15101272273) (lf 1008923970718318676) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 7305766414088694906892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3457359) (lf 7305739393590442262542) (lf 172037)) (node (lf 12416524453) (lf 126452763508814) (lf 7674701309857208188966) (lf 12416524453)) (node (lf 12175202411205714526218) (lf 1035926877187457076) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 909387) (lf 1022424877082640398) (lf 909387) (lf 909387))) (node (node (lf 774698310208405636) (lf 3375485) (lf 7231916391796985692180) (lf 774698310208405636)) (node (lf 3959857203) (lf 1135032458745249797) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 8486511180285328752694) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 1022413883576811558) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 819738705199775878) (lf 98964972404782) (lf 7674674279463350894614) (lf 819738705199775878)) (node (lf 1515577) (lf 8412634126500250615852) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 1008918473160163404) (lf 136904298930329) (lf 136904298930329)) (node (lf 66527500640313) (lf 5903633720499123699724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1318945) (lf 1080963973643681797) (lf 6789149504627947126816) (lf 1318945)) (node (lf 1515681) (lf 1008918473160097838) (lf 1515681) (lf 1515681)) (node (lf 107598678076771388835266596) (lf 1117019159478976596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 6124985643284297842702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 139269) (lf 3178841) (lf 8560226076996030562318) (lf 139269)) (node (lf 12550758539) (lf 125351037140997) (lf 8191246178216592326704) (lf 12550758539)) (node (lf 14027432139) (lf 8486511179185817124916) (lf 14027432139) (lf 14027432139)) (node (lf 1941613) (lf 1022425976996937748) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 3342721) (lf 7305793440084505690132) (lf 3288473615)) (node (lf 31339638579221) (lf 1135039056553410672) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486509076) (lf 8265060181606887161914) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007251) (lf 1022435875017654328) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 126450682675205) (lf 6493974574551758274586) (lf 10268893333)) (node (lf 16711622837) (lf 1135001672419541036) (lf 16711622837) (lf 16711622837)) (node (lf 16980385997) (lf 8486529206778466173004) (lf 16980385997) (lf 16980385997)) (node (lf 2072821) (lf 8559982881516640485388) (lf 2072821) (lf 2072821))) (node (node (lf 1351717) (lf 963872583899070522) (lf 8191183119025716002848) (lf 1351717)) (node (lf 55531042021443) (lf 1008923970718318638) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 9298239994716249522262) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 7010438366023221690382) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253509) (lf 3408231) (lf 6789095454835348815892) (lf 1253509)) (node (lf 97318390243469) (lf 1026938371845161046) (lf 8191291218610912624696) (lf 97318390243469)) (node (lf 52232104534087) (lf 8264979114614571089974) (lf 52232104534087) (lf 52232104534087)) (node (lf 15906676941) (lf 1022435872735952918) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 837764097751072812) (lf 7231817313704694988822) (lf 14027071633)) (node (lf 12148056213) (lf 6715425585324827770924) (lf 12148056213) (lf 12148056213)) (node (lf 122610110881943) (lf 1035930175722389562) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564565) (lf 1022435875957178438) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214813717) (lf 918833289090400308) (lf 7010555466210603302938) (lf 2214813717)) (node (lf 12550824091) (lf 9150666019036560490540) (lf 12550824091) (lf 12550824091)) (node (lf 6510338137) (lf 1026938369496236110) (lf 6510338137) (lf 6510338137)) (node (lf 3227907) (lf 8191093036038052151308) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 1116994971229945914) (lf 8560181050895361425440) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 6863008549512073887796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 9298240003512342544486) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 7969687072256372719630) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 7010510423617259749390) (lf 1204359)) (node (lf 7046766631) (lf 1080976068271767559) (lf 8191210142822503530532) (lf 7046766631)) (node (lf 13490512069) (lf 918833285667848244) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 972854491970469900) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3391859) (lf 7010501419716539875348) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1117015860944044039) (lf 8560289157077627813956) (lf 11216124826914795094032)) (node (lf 132506252353741) (lf 1008906378532257846) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 1022425977802244128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 1026915282100977708) (lf 8191093041535610290198) (lf 810731505810817156)) (node (lf 135802102669463) (lf 837764094328520748) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 9298194943326812946490) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 5903624713299868942348) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375563287) (lf 918834388467810358) (lf 8191291202118238208026) (lf 6375563287)) (node (lf 4228309039) (lf 1135007169977434158) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976446263456) (lf 1117010363385823316) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227927) (lf 8560145011103226118156) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3342673) (lf 7305766415188206534670) (lf 1220741)) (node (lf 15637881001) (lf 136347495546885) (lf 7010591507102250238000) (lf 15637881001)) (node (lf 1663171) (lf 1008905279020630068) (lf 1663171) (lf 1663171)) (node (lf 13355938164704931299370) (lf 1022435872199081998) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 918828891648401540) (lf 3473789) (lf 8560081965106489327636) (lf 918828891648401540)) (node (lf 3959840787) (lf 1080990363466727526) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 8486529194683838267446) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 1022425978204897318) (lf 958563) (lf 958563))) (node (node (lf 963870385950048390) (lf 102258474074117) (lf 7674701301061115166742) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 94563637772332) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117012018962432152) (lf 1117004865827668044) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 7674521151578461880332) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6509830169) (lf 1135007169977434117) (lf 8191102054232423186464) (lf 6509830169)) (node (lf 1597507) (lf 5637783598) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 1135043453861691476) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 7231790287708884205582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3318163) (lf 5903633724897170210836) (lf 204817)) (node (lf 26941055082509) (lf 131948912214021) (lf 8191327243009885143088) (lf 26941055082509)) (node (lf 130306155323589) (lf 8486529193584326639668) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 1022435872601735188) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 9060335621) (lf 8191246162823429537812) (lf 5435957261)) (node (lf 93091568007182266614972436) (lf 1135043454599921784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 9150503897146556252218) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1022425979815510078) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 136347495284741) (lf 7305631313796454940698) (lf 10805780629)) (node (lf 16711622809) (lf 9298122878036193493036) (lf 16711622809) (lf 16711622809)) (node (lf 6510338135) (lf 9298194953222417596492) (lf 6510338135) (lf 6510338135)) (node (lf 1024121) (lf 6789122472035066576908) (lf 1024121) (lf 1024121))) (node (node (lf 55528894341157) (lf 1026922976333217797) (lf 7674701306558673305632) (lf 55528894341157)) (node (lf 55531042086981) (lf 1026943867054456878) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 9150612004428334268512) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 7969669057857863204878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384593) (lf 3539303) (lf 7969687075554907602964) (lf 1384593)) (node (lf 15906218149) (lf 1080981565829988359) (lf 7969876249829001691198) (lf 15906218149)) (node (lf 100949364644900102929465358) (lf 9150422830154240180278) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1022407285701640218) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 918828891043889196) (lf 8191048005539336503318) (lf 1543675923)) (node (lf 34638441930791) (lf 810742496564248620) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 8265105217603160948794) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 1022439175163199568) (lf 16712114405) (lf 16712114405))) (node (node (lf 156132798840852) (lf 1008905279020367877) (lf 8191147086930162090010) (lf 156132798840852)) (node (lf 1532085) (lf 837768490630152238) (lf 1532085) (lf 1532085)) (node (lf 6510338081) (lf 1135024762163740750) (lf 6510338081) (lf 6510338081)) (node (lf 3482023) (lf 6789194529629104635916) (lf 3482023) (lf 3482023))) (node (node (lf 56628003266595) (lf 112155421147141) (lf 8191327234213792120864) (lf 56628003266595)) (node (lf 963880284776317062) (lf 7896026217641687826484) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 1022395190134030348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211577) (lf 6125039686479826386958) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 7305631307199385174030) (lf 155659)) (node (lf 127005875314855) (lf 963882479369502796) (lf 7010510435711887654948) (lf 127005875314855)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 1022405085738827788) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793767374980) (lf 3342697) (lf 6493974571253223391252) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1135024762768031830) (lf 7969930293024530235454) (lf 34637904994319)) (node (lf 62127843434573) (lf 8412634131997808754742) (lf 62127843434573) (lf 62127843434573)) (node (lf 909415) (lf 1022425977399590938) (lf 909415) (lf 909415))) (node (node (lf 10403111059) (lf 94566926155820) (lf 6789122477532624715798) (lf 10403111059)) (node (lf 34638307581975) (lf 8855247897879028072492) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 8412724206189379584058) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982748852) (lf 5534662810227242549260) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 2214813711) (lf 1035926879268028468) (lf 8191183115727181119514) (lf 2214813711)) (node (lf 2072757) (lf 1080962874132037678) (lf 2072757) (lf 2072757)) (node (lf 12986944728738332016672) (lf 1035953265466703950) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211529) (lf 8191147079233580695564) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3375437) (lf 7010555459613533536270) (lf 1597579)) (node (lf 7046832169) (lf 5637783557) (lf 8191147093527231856678) (lf 7046832169)) (node (lf 14564270277) (lf 8855355988668131672116) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 1022399588314824718) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5167489035) (lf 3252619) (lf 8560027921910960783380) (lf 5167489035)) (node (lf 16174686381) (lf 1035953265466703877) (lf 8560289163674697580624) (lf 16174686381)) (node (lf 1080987069898653896) (lf 8265105215404137693238) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 1022408385884373028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 1080958476085460999) (lf 8191102048734865047574) (lf 1237015)) (node (lf 135802505322647) (lf 8855274919476792344620) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297449857048) (lf 963882476215320652) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375530511) (lf 100064618512438) (lf 6493992592248802672672) (lf 6375530511)) (node (lf 12819316918) (lf 1026922976333217838) (lf 12819316918) (lf 12819316918)) (node (lf 1892579) (lf 1117015860944044116) (lf 1892579) (lf 1892579)) (node (lf 3440925) (lf 8191327223218675843084) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3490133) (lf 7674728318260832927758) (lf 319495)) (node (lf 3959808043) (lf 138547525812302) (lf 7969849220534656024624) (lf 3959808043)) (node (lf 44535388872717) (lf 1135006070466052148) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 1022407285298987028) (lf 1958115) (lf 1958115))) (node (node (lf 79174434898054) (lf 3408255) (lf 8560117993903508357140) (lf 79174434898054)) (node (lf 12550856883) (lf 1135033558861054054) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 9150620988537844842550) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 1022431476434206768) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 9060335662) (lf 8191237156723686408214) (lf 5972893719)) (node (lf 12416639145) (lf 1135001672419491884) (lf 12416639145) (lf 12416639145)) (node (lf 1826971) (lf 8855401037858544992332) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933496) (lf 6493947545257412608012) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2617548835) (lf 918836587625283642) (lf 7674638256163890004000) (lf 2617548835)) (node (lf 13624729795) (lf 136347495546926) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 8486529212276024311894) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375405) (lf 8559955861018387841038) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 7305586274501646270484) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 136347495596039) (lf 8191210153817619808312) (lf 11068532857727317475340)) (node (lf 13758931085) (lf 9150620987438333214772) (lf 13758931085) (lf 13758931085)) (node (lf 8389500973) (lf 1022405086409916438) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 94566925844524) (lf 8560262109091584475156) (lf 10805715087)) (node (lf 12148170917) (lf 94563637510188) (lf 12148170917) (lf 12148170917)) (node (lf 103367511405016791359471638) (lf 1035930175722340410) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 1044959920871243838) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 138547525812270) (lf 6789140494130157486106) (lf 14564139161)) (node (lf 1414164371814563866) (lf 9298167914032467279916) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376054863) (lf 123151745450062) (lf 6376054863) (lf 6376054863)) (node (lf 925793) (lf 7969714092754625363980) (lf 925793) (lf 925793))) (node (node (lf 125905692565667) (lf 1035930177937129530) (lf 7674728328156437577760) (lf 125905692565667)) (node (lf 918844288368394372) (lf 1080989262411497518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 9150666047623862812768) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391797) (lf 6125012664882062114830) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 8560009904213916385294) (lf 548899)) (node (lf 8486322021408760414342) (lf 1008918473160097799) (lf 6789194542823244169252) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 8264979113515059462196) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 1022413881831981068) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3457387) (lf 7674566191972782178324) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1035951066443415557) (lf 7674737355146901635140) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 100061195911222) (lf 62128917192781) (lf 62128917192781)) (node (lf 909359) (lf 1044959918455324698) (lf 909359) (lf 909359))) (node (node (lf 14161240211) (lf 963864887183458348) (lf 7674566193072293806102) (lf 14161240211)) (node (lf 105015777091763) (lf 7527091331768779194412) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 6124958620587021942796) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128791) (lf 1116991671687872517) (lf 7969849208440028119066) (lf 4228128791)) (node (lf 1564735) (lf 918834384642424878) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1117024657037197390) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 7969822179145682452492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 8191147080333092323342) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 125351037091845) (lf 7969822193439333613606) (lf 12416524455)) (node (lf 15638143177) (lf 963869282075787316) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1022408384407977998) (lf 893003) (lf 893003))) (node (node (lf 95117487743115) (lf 3506553) (lf 7969741118750436147220) (lf 95117487743115)) (node (lf 1080961228892078224) (lf 1080989262411497479) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080987069898621072) (lf 9150548930943806783542) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132506789224625) (lf 1022425978070679588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118207768879251) (lf 1135001673023848492) (lf 8560081966206000955414) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 918828887621337132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 1117004865827618892) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121032793) (lf 8191020978444014092300) (lf 8121032793) (lf 8121032793))) (node (node (lf 10551960982613844508686) (lf 1026920779524898870) (lf 7969732118148251156512) (lf 10551960982613844508686)) (node (lf 12819308705) (lf 1135009369000722478) (lf 12819308705) (lf 12819308705)) (node (lf 57731139018789) (lf 1117018059967332436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408159) (lf 5682263785514463297550) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1368199) (lf 3424599) (lf 8191246159524894654478) (lf 1368199)) (node (lf 12550774955) (lf 123154228576340) (lf 7674728336952530599984) (lf 12550774955)) (node (lf 12249124496039062568972) (lf 9150548929844295155764) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859755) (lf 855765299705135124) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 3539327) (lf 7969849205141493235732) (lf 1187857)) (node (lf 12550824083) (lf 1135039055815114757) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 918836583800078394) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13651122103079349665842) (lf 1022421581366280248) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3825475609) (lf 117656804573230) (lf 8191327228716233981974) (lf 3825475609)) (node (lf 136901614297241) (lf 1035922479140995116) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843405) (lf 8855446073854818779212) (lf 1843405) (lf 1843405)) (node (lf 1121530463204868280) (lf 7674539165976971395084) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013838499) (lf 102263507550266) (lf 7010591498306157215776) (lf 12013838499)) (node (lf 42336097181763) (lf 131948912214062) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 8855473100950141190230) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 6124994650483552600078) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3506533) (lf 5903651739295679725588) (lf 1384583)) (node (lf 11611234469) (lf 1008923973335646294) (lf 7969885253729721565240) (lf 11611234469)) (node (lf 52232238784583) (lf 9298276004821570879540) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177933) (lf 1022424877619511318) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 819749699107340332) (lf 6493947550754970746902) (lf 11879456909)) (node (lf 16443187381) (lf 1080958476085477420) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748119) (lf 963872580610719802) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 1022439174357893188) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 837768495663366196) (lf 6789149501329412243482) (lf 12550627475)) (node (lf 12819325099) (lf 9298185928430976794668) (lf 12819325099) (lf 12819325099)) (node (lf 15034212566) (lf 136347495596110) (lf 15034212566) (lf 15034212566)) (node (lf 8121098337) (lf 6493992581253686394892) (lf 8121098337) (lf 8121098337))) (node (node (lf 6641602578041397330052) (lf 1080966174210916410) (lf 7674737335355692335136) (lf 6641602578041397330052)) (node (lf 1026932878649892996) (lf 1117024657037197358) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 9298194966416557129828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 7231817309306648477710) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 7231862345302922264590) (lf 1335429)) (node (lf 2751782949) (lf 1035940073407561804) (lf 8191183121224739258404) (lf 2751782949)) (node (lf 5973352521) (lf 9150422829054728552500) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 1022424876948422668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403045515) (lf 3482023) (lf 6125057704176870785044) (lf 10403045515)) (node (lf 62125695672361) (lf 1080987064931844192) (lf 8191291225207982391364) (lf 62125695672361)) (node (lf 101553901350691461298454544) (lf 1116992771199713334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 1022418281220735008) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 1026915279751708677) (lf 6125057705276382412822) (lf 5704458261)) (node (lf 135802505339063) (lf 9150404810258172526636) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 9298185936127558189114) (lf 53332287348809) (lf 53332287348809)) (node (lf 974903) (lf 7969633027961332547596) (lf 974903) (lf 974903))) (node (node (lf 6375858209) (lf 1135006071070359604) (lf 7969885237237047148570) (lf 6375858209)) (node (lf 4228341807) (lf 1026920777309929518) (lf 4228341807) (lf 4228341807)) (node (lf 15101272225) (lf 1026938369496236116) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 7674701295563557027852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3490127) (lf 7674674275065304383502) (lf 303109)) (node (lf 15637749925) (lf 131948912164869) (lf 7969849215037097885734) (lf 15637749925)) (node (lf 13758980291) (lf 1080962874132250676) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 1022425976594284558) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 3391869) (lf 7674638249566820237332) (lf 918813498284261508)) (node (lf 3557187619) (lf 1135032459349426276) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 8855446061760190873654) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367919390896) (lf 1022418281623388198) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963853893275631750) (lf 100059182383109) (lf 7969822184643240591382) (lf 963853893275631750)) (node (lf 31339772813353) (lf 8486421102795223040044) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454570696) (lf 1026932871938080844) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643491687329514818043960) (lf 6051207673089068548108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 270361) (lf 1080963975053443126) (lf 7010510433512864399392) (lf 270361)) (node (lf 1450145) (lf 1080976068271767598) (lf 1450145) (lf 1450145)) (node (lf 134706081112293) (lf 1135033558256894036) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195173) (lf 6493920524759159963662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204805) (lf 3227993) (lf 8191327224318187470862) (lf 204805)) (node (lf 837764100167843978) (lf 125353251864660) (lf 8560181059691454447664) (lf 837764100167843978)) (node (lf 114912724082829) (lf 8855446060660679245876) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 936830092997951508) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957263) (lf 9060073477) (lf 7674728321559367811092) (lf 5435957263)) (node (lf 31339638464533) (lf 1135043453861691397) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8412634134196832010298) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 1022439173552586808) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 126452763508782) (lf 6789122479731647971354) (lf 10805780631)) (node (lf 136901614280873) (lf 8265105209906579554348) (lf 136901614280873) (lf 136901614280873)) (node (lf 16913268940) (lf 8855464088253328293964) (lf 16913268940) (lf 16913268940)) (node (lf 2072813) (lf 6051252709085342334988) (lf 2072813) (lf 2072813))) (node (node (lf 29140078338083) (lf 1008908577555300357) (lf 8560118000500578123808) (lf 29140078338083)) (node (lf 46734412161093) (lf 1080981565829988398) (lf 46734412161093) (lf 46734412161093)) (node (lf 108202919607636519910162470) (lf 9298276023513268551766) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3457327) (lf 7231799294908138962958) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384581) (lf 3424615) (lf 7010456383720266088468) (lf 1384581)) (node (lf 11879686285) (lf 1035945570965700694) (lf 8191327247407931654200) (lf 11879686285)) (node (lf 43435743043599) (lf 8412553067204515938358) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 1022439171270885398) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 918828887084204037) (lf 7305604289999667413014) (lf 14027202705)) (node (lf 134702322458773) (lf 6862999537914772619308) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1080966172667183162) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 1022439174492110918) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813709) (lf 98964972617780) (lf 7305703371390492999706) (lf 2214813709)) (node (lf 12550758555) (lf 9298239971626505338924) (lf 12550758555) (lf 12550758555)) (node (lf 53332690018337) (lf 1035945568885194830) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293443) (lf 7010510422517748121612) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855876) (lf 1135009369000722437) (lf 7969930276531855818784) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 7527091336166825705524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 9298276032309361573990) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 8191048001141289992206) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 7305658328797149446158) (lf 1335431)) (node (lf 3288670245) (lf 1117004865827602437) (lf 8560145024297365651492) (lf 3288670245)) (node (lf 14027399367) (lf 7896125296833490157620) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 1022435872064864268) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624369291) (lf 3424627) (lf 7231862348601457147924) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 1117015861950873696) (lf 8191327255104513048646) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 1026920777310175286) (lf 123709085556881) (lf 123709085556881)) (node (lf 7583965233) (lf 1022431475360464928) (lf 7583965233) (lf 7583965233))) (node (node (lf 83572884127876) (lf 1035922479140667397) (lf 7010510428015306260502) (lf 83572884127876)) (node (lf 105015642841239) (lf 7896044227642150830124) (lf 105015642841239) (lf 105015642841239)) (node (lf 103972048137830297584173128) (lf 9150666026733141884986) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228079631) (lf 100060793061381) (lf 8560226083593100328986) (lf 4228079631)) (node (lf 4228309039) (lf 918836583665713198) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 1135024762163740756) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 7674728317161321299980) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3375445) (lf 7674701296663068655630) (lf 1351813)) (node (lf 1400875) (lf 136348368306254) (lf 7674674293757002055728) (lf 1400875)) (node (lf 1663115) (lf 1026919677798547508) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 1022439170734014478) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3506557) (lf 7010591491709087449108) (lf 1171471)) (node (lf 12282405043) (lf 1117019159478976517) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8855464076158700388406) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1022435873809694758) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 102263507337262) (lf 7969849206241004863510) (lf 1253401)) (node (lf 11511308765289750265880) (lf 1008900880974069804) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 1135019264605585484) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238713) (lf 7969669056758351577100) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813465) (lf 1135007170581987382) (lf 6789194540624220913696) (lf 15100813465)) (node (lf 4765294659) (lf 117653516173358) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 8412724221582542372950) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326245) (lf 7305577264003856629774) (lf 3326245) (lf 3326245)))) (node (node (node (lf 335889) (lf 3440993) (lf 6051207677487115059220) (lf 335889)) (node (lf 59926403915789) (lf 131950321729620) (lf 8560289146082511536176) (lf 59926403915789)) (node (lf 114912724033677) (lf 8855464075059188760628) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 999880487781253140) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 117656804573189) (lf 7969930269934786052116) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 810742494416715820) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641470535) (lf 9298077849736501100602) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 1022431477373730878) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 136348368306222) (lf 7674566195271317061658) (lf 12416393365)) (node (lf 9150418326558640242840) (lf 8412724198492798189612) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510338127) (lf 9150666036628746534988) (lf 6510338127) (lf 6510338127)) (node (lf 1024113) (lf 7010483400919983849484) (lf 1024113) (lf 1024113))) (node (node (lf 88253503491431971867082756) (lf 1026922978548154426) (lf 7969849211738563002400) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 1035951066443415598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 9298185957018279116896) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260721) (lf 8191029986742780477454) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646737) (lf 3178857) (lf 8191048004439824875540) (lf 1646737)) (node (lf 15906218125) (lf 1080981567373705302) (lf 8191237178713918963774) (lf 15906218125)) (node (lf 100949364644900102929432590) (lf 9297996782744185028662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 1022408385213284378) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 94563234840581) (lf 8559982887014198624278) (lf 10134659219)) (node (lf 34638441930775) (lf 7896017206044386557996) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 8486466146488078221370) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114357) (lf 1044959922079203408) (lf 16712114357) (lf 16712114357))) (node (node (lf 156132798840844) (lf 1008905281503756340) (lf 8560081968405024210970) (lf 156132798840844)) (node (lf 1532077) (lf 918833285130780718) (lf 1532077) (lf 1532077)) (node (lf 6510288977) (lf 1026943867054456910) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 112159112151116) (lf 8560262115688654241824) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 8264961099116549947444) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487591464) (lf 666609717308719116) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227961) (lf 6493974567954688507918) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p39189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17129fec35505f14fee44b886ca7f31d8448953f78ec225fa9fac34b05f14fce34385d28f13229c3c48066a78b125c9e28066a797019c9e581dea7e321ac45688baa7df086c9a153d782b2021a9ead3d727aa1d223cdc8b10f354fb629a8086a7ab058c9ea53eb9172227436753e989ba28aa9f3c29d067e4f963ff87dca7c714d49f0c4a5010d4f4e9e98c7e86170c2c46493df915a1fd29eec6f7113f22b444f86ce8fcf22e43f353db8e261a1c28585090ab20fc43ad93770ba54f669d3880a90a31c6427188510ba51e4e4598792a7af05949eac0f3010d4f4e1cc8b9ca7a310ac3a253cf81ea021a9e6c83f099d2a365458a8d010d4f2e3db8786a793149c3c5c0670f1621629e2d3c50f114f1e24c885790ae4f164538838a7870ecc35953c18f321ee645387b8a77f03ac04353bd82ce021a9ddc52b0a114ee615682ab010d4ede199832b020e056409b53b5843e077a9cec71d27394ece456884e96132c2429b8c16a763219441b4b09961231bc3368c6b0ece154462c53af82ce08e49d6c0f7010d3186409880e96133184584867127571d7c63553a98fee4e9e44b887898c34e8c46288b50caa1d7c635866b18c24e963778752a6c718f49b1880aa74720149665361872a4d829d0c4ad116920be462882ea6cb16849b2539f81d2031a9cec12906194e6e1f985d28a6f14dc5c453998cd202ac96c539781560f742274537870214dc6375385858e0e941bd4c458852021a29bc53707461a3c9c2876118b215b42a78c4f188a30a438a86f10cca1d6c9cad30311854e4e3c580668fff229c3ff536d90b6200e42e88028f071e0c3e34c05911e18f229bcc0506e2264429b8c0506fe2c240b893850a9e30a405d80ab26da3e6a602c537272631bc9ca8255087e15342a786e3188a30a4602837aa72b26444c99379272a0dec9c98c6f0a6e153c6228c29180b1bc43328753116a1e0c4618c04a72b194412992aaa6f31b8c16682cf26f2153245bc6f118891de63bc88b6a727154429b5389a712213a602d385074a2e2460293918d1e4bea9c7c07f0106070a9c6c76118b1218e09491408eff1dfc431534180ce4d041a0538b820e04f229dc51309c914de62c83810ec231ba286c537010614ea283c50d0db6141a9c4c8ad11914e1e2d085d8a70b15ac61c5383846208ac2e353818b4e16ac10648898f06222431e537f8ea64df631e88b5118a22229bdc09f02de4de621e802ea6ef21dc46453758b5216ac017482b912e20aa9b9c433015611329b8c67926414dbe2d287010ce6171a9b6c3a317114d469a888c28fb3168431e888b0ef21f4c43a88c70522176423c875a8efb1684403880b0ef21df43e98875111e0a442ec84770c791e063c087d88fab1f5443bc8ad10ed4dae1c48b08a6d3091c145536784820a5414552b7a56e18f29b2c3f30bb1214643c889710a14d8e44b888ea6c30aec1b1535f848e0aec1b5535d82b604d29adc4b509c54d6646188c5104d4d5e34f869924bd4d5625d850ea6a7231c3bc880706c54d4646288b4a69f225c3eb534d848e0e64148875b26971f5c44b88caa6930334065802300f604da9a3c0e701d20eea9a2c04f04154d0e19f8067268320043c5c8950f154cfe16586e502160cb299ec3c107fd4cee01f822b039607ca99cc04f045a082a05ac03b04ee02d2082c10502061b9299bc1350e5204da99ac2bf06594cce01e86ff02494cc636e86e30a094cbe99791f1081647da997c40d082e47ba98cc5e308464c62996c5a70bca194a995c1cb03e10f1e02883c707f94ca6027824d04194c9e8ed840f23c547968f2840b0812479a8f2d1ef08224792992c6750cde188a991d32323ea10248f65323881e10548f25321849e194a98fc219043e469298cc04f26310476080811ca63b04040af811ca63710e43295319841e00b42005317883e12ba98ac0510846021a8fdc69b0d3e47ea989c27b261d4c461b88172a61f00ec05a530d8fb61ede45987b6a613013c984530b8456013c0e5820ea613083c00b8086a60f013c1168210903322c440c530586d606cc3d7c80711721eba981c783260322d43a952ff872e03040d7477b83ba1dea97ec35b06ba021a97dc71707421d6a97cc42d010d4bde3788715096a4bd697a8753116a1e0c402889b06c618e436752f58c5a18c4979c6cf06c64bc644f88ad10114bbe07f8122a5db0e6c96692eba58a1d6a3bdc3dd0dea02ac2cf85b510d61dec974c7c910524b9e961863b089d4b9603d8538a5c720b431e877f11214b860558fa2a5bf1c842978504a5bb12ec2a692db887a0ffa256c8c51009129e253807f09594b66242843308994aae955854ca58719a496152bd8b3e1bdc33192bca5af046c26752d58b3e19841ee84d505ae16d2969c5a50b894b4639486e4a59f10cc31e52cd87364b2e0b692c984860d9a963c4270e890e2e1c5839b258d0e2e1c592c79a321d841c08df487170e2c3b08df4a58b231c960c8b9100d0e2e1c588050f061e8c1c38c6502da06ec96052c38156099a960c17d023636ca1c5c16d07154afe15a8362a57b07742da438b86ce0d9412182b516e20e2c63252bb8852189a95cc63d118e4ade45c888aa56b0aec1b452b38782107437e83eaa563231446152af8efe2332956c0ab02fd4aae26084c3005d1886123824315e1187e30f80850c41) (ReplayFast.packedGroup 6 0x1c5c009807300d203141c7803f05660774808894d12ae1a3c52d872114ee04a47e683ab050a446252dc6ef0cbe167c52d90ad118a226c46186cf0eb612cc2ac85691e6d296e377859f0daa296c4d988c51136230c367875b096a156479bc56314ee4eec548494d85661c5c1c7803d007600fc34381ff20261c844a681291e6e417c1d6817b2201404e377865f0b3e405c85688c51136230c367875b096615642b49012a15b167c43387e50b660b642f883350e8d405e377859f0daa25244d988c51136230c367875b096a1564809c563129a4eec4a849b38dde197c98049a18e2e004c0398069018a0e3ca07803f11ce23ac490868f03fe404446d85d98566167c45e88bb112e22b443c87f50bb2175418483f10be216bc16b90ac91b71bbc23bc65f0ea507ee01f803b049e005403a8069026a004c03980c500ee005c105803d006200640208079135e236c4b5893911de26cc0ee901103f626841ff80c1202e3f3480c8fb3075a0ea40a0840908ee4d0c8095419834e1d6aa07c5a7281d404688b9011075a06348d2424f854e093c14054178e460d2c16383a511160cb49c0820d0c0e1a4c3a685e709f20ff2a0ac8970f95504e0bc8e7aa823455484381791eb54afe12392bea2a7454c7ac81792109503e303871f241545be8b790a902ea46d2135c26b0ca5502630393fd8d261aca41ac897106948268698f9d02f6478a84bc03d0076010486491d91edb05ec7c94e159c2a0ad44ec4e1593b2254444ec24706c5201e01e803f27f9131e7288e1502f63a62064cf6d0192181c56385f100824ffc55b859f007a01a400b803f00ee2594106868b100e50244df871b03fe482484b85d510ea22e444e84c70dfe0d5417c82c1075a27e41c89206898f181c56389bf0e3601049ff8ab70b3e265c37b82b30d9e131c535540b85a21b92a04d409132e3c3637f8f0ca8130d2c391896500ee01a40648607002e083440385f100824ffc55b859f0dee0eb419586d705620b1c3a489f9048e502449786630b66219c435886d118a22b444b88050f921fac1b4826702f20b7aa04c07500e600ec01f9408900f03243038ac70d1617c402093ff156e167c01e803f281626fc38d81ff0baa21d445c8807281e265c37f835505f20b0415889f9281b091ca06540f807600fc0ee82b3125e0a9c140823f049e27e4a06c39106c5502e02093ff156e01d4039803b007e1c8c1a583ad06561b5c15f8749132e07744979409854e0a0432586b7280b166c0e153f585b24d4e43688970fd53db60648607158e00f401d8069002e00fc03b8965041a4fd4a0580c90c0e2b1c01e803b007e3db402093ff156e1bdc0648607158e17c42cf834b28124d4c1dd892f071e0e94331824113f216cc15a940510e1502637b859f05260a9c4978663048250242d9540b932e1bfc7868f6d937e07fc84b8f6d02f64692a04c261280f21ac45687c8a7eb03243038ac712ca1a2c2f8804127fe2adc2cf803d007e501c4cb86ff06aa3c3417c89bf070a0df4158871b03fe24bc4fc85d504820e449fa54078192181c563804127fe2adc0ee892f054e4d4aa00c5d527eb4f641b153538d161c4c9a993638ad62912978c64b0d6d498612382b526c60d8a86dd00105ae3ec286ad0c905ae4982850d2f10d9d3c3601e803f057e4fd23e8c8c50fa1032601f80c91e1a1b4c2d38ac700d2005c03b8965041a3a9c0ff94009e1b032432386b300824ffc55b86d30db21d1c78682a7125d3c360ee8355132d2a1e10b8ec091170d2c1d2832a88ef11dc01d803f1e1a03647fd4477807600fc23b40c9911603245638a870dfe265c535804127fe2adc034801900f2046c86a83ff214143564cb81dd125e0a9c98450ad807a010485690d50ba2436a984c03b007e3d5e359864b0501222e0648069002e01dc106447781a603447ab40c9819226fc54386d10d261ac435985e70dae004c0348017003201e452283fd08ee2a8c2af834b11160a9c3a6865309f2095c1d2832c88ef14ac1a5874c81932a1c3688069002e01dc17d80c9158e082c90540c98dfe265c02093ff156e01cc03b807505f601e42e79309002601a400c803f12ca501c35982a7125e29141ff80c908ed501e4b2807300ee01d417d80790b9e4c2401d801300d2006401f864b148a0ffc0648477125e0a9c14044778482198c0ee8476a80b31841b1520b8d2617a2543ca452416157c2b28aa3150e500e390852b0e89482e34689652416429c4df8717054e4d4a905c04127fe2adc034801700ee24bc9058ac70e3e1a4c2f487470696082aa00d0a7137d482e03b8069002e173c106807900320ffc389866312ca0904009807301921a3401f90a7137e0e7c0ff84770efa07749b0899706fa27e223bc7130d1a0e7c0ff9011241611dc3ec50a786961c8c3a350a1807a00fc85390a10ba2425a9ffc5a527fd4d4e01d803f070a265c140823f049e27e41cc875b056a4d4a445ca45090600ec01f80410862194432693ff156e167ca0186070d5e0a0449786630d1a2594120863d111622e441888c7280211eaa01c0410c9a4ffc55b859f0c9210c434686b3054e24bc4b28663048218f44478891112e2194465883708f60fc4a00871f0bcd50064b2868d00d2005c03b8ac7041a1c4c1f9875b150e0e3c1cc839f0e4227e44df834b058e0caa9ffc6fd0c22)) (q (ReplayFast.packedGroup 6 0xf2e2d483ca824700f4091411f807a047a066c04b019917be2d385eea5df00f49774137809a04da09cc04d027104f6026813c8277013409d40cb8096032a063c04b018d02e601d80b8817b00ec05e4121807a048209ac04d0269049601e81248b8f16942e345cb8b4a172a2f6c5a70bd917ae2d385ea8bd3169c2f445e78b4e179a0f7c03f03dd07de01f81f683e700fc0f941f5807e07d21f4c04107d10f9e02083e687db01041f643eb80820faa1f7c04107dd17262d285c88b9b16942e653b780964eda53bc03f14ed4ffe33593fea703013c9c052b380824acaa15c53d0b39508638c85a1284150a61d185692601509e3ae8cc88ee71dcc008542581c6507aa11c3f31929213e1d185110e3215a498088c9115a213c9ad8ca0a8434e6c64a541f88164f12062c0c50132026c329541d9e6a41740bc90eaa8371b940889400a833193c12a82530dca505e25e84bf005d5006327864d01424dd29f6c58b09514abe34385d4906f1a3423e875b255e20da9dbc0eb276d4eee36986d90e894ede04d80c6a74b1a3c2b580c125f64d2c14853a38ad615a46be53098dfa18443a253038cc6077413043c98792014428353018d164b3e389875aa23316ac32781f305014406219848508f90d3e38987151ba50d361a7834ca0bf417c2af855b1af9417e6c285651b89171637e92c70b891d3e347868717d90f2639085070a120f241ff474d8e9a1b443a750178a664fb2809c15b02b21d22808c5310a1520164028029020e08341994f378e462014199832b276e04c41a6c34d010d3856391861d069a1d1a548d1b121260b5c8ea4a7780de007c0f94a17a1c23f1423890dc930f410c9448471250921e68ed900308e24772402c04d009e0cca3eccfe31e1605e47d84475a00a442c105c19922b507ee7fb8fc502f23c62064c0c900824ffc034801700ee07ec23a86ff06aa201c78682b10dba082c1c28747281e17c43ec8805130e0e641ca8938900b23bc473839111e51f663ec8667130e090c1b188051016231444b88b510f2285c9d28952942f4e944d78aa913371684345871b142d261e33389df127e266c4f2859f0dde07fc345871b0baa4c0c43947d9924223bc47388f30f971684345871b03fe091ca004475819207ec02093ff08ea24d44c2896f0b3e197c37782470d1e4fdc3e588eb0fb225de45a88c3918a4e8a3ecc04127fe236c4c247cb807600fc15382810c961adc24e897712e610cc9bf4475819207ec3e589c903f601049ff87d912a6277c48c839908e91f6637981fb007600fc32f898705661f64473893f054e0a041ca88c28fb30e7c0348077002e0bec105940f0cbe1bcc3ec4987807600fc03b898711ce24e415382810e460d2ca04864b26520eec35b832b0dae1d242cd876112a1261e1d181fb08ea261a3e5c7cb0191272612c838c918708fc40747d983f600ec01f8987054e4c2414085f1047e192c35b88c3093a1f643fa92be8fb31a3c38b89e5138a27240ff84330fb1230e34787170b3e230c95f880b0ec2225c5488879142f07fc2ea48c38ec227623e5c1fb00824ffc50b86670f9626144b786ef111f1fd4966486d82964d0a3e5c38f00824ffc3e5895313be4afc40288c5116a26823e5c38f0f9624fc15a824311860d8a3e5c1dd0b3e0e3c37986670d1e090453b8753117a22d444b88c510da1f2c44788050b6616d413082670c7a4afc2f88445138a127414986ba94ef0e3c3b088c31c291e0e3c18804942f0e3c0fd804127fe285c49a898512de197c3778a35848e05b43fa8366942f0e3c0fd8987071e11d24c3c04127fe239c4798919129b4afc461c805118a26ca23ac6f303f601049ff803b007e0a9c9848281281208fc32586b708ea254c49f865f056a203e1b187f5a606201223ac04127fe1a3c23a89df15524afc389880f1026233c51887d58ad61d6a23ac68f0b3e197c23a89e5257e1d844058a91112e12744478a17259e28d223ac5f108e9176636a84ef0e9111d6389865f0b3e1a3c3798753117a22d444b88c510f2223c40288c30ba618f495f875b08ea27220fdc1fb05171bfc160880683f701a403b801700f20064a0b820b281e00fc01d824f00824ffc0fd894d00d201dc00b820b007600fc02085d90e2e1fd449a8985130e1a3c120839f0b3e07fc91992071eee16bc12e85d50faa0a2a3fac06900ee005c105803d007600fc3fa895315520e7c0ff92071eee42ac12e82d724460ecc91547f58cce01a403b8017041601d400a81dd026a0e8415986f3007e481c88d830105b21fd43f745d9807e239c475891912421a3c1cf87170de6197c0ff92070bb21d4a4a6c03f0076093c0348077002e082c0398013135e25ac49c88ef0cbe0774120894d04c203141d19207050a40524a6c6ef0cbe1f3c3fac81311821d4a0fdc06900ee005c03c8019282e082ca07804127fe1cb40fd804127fe01e403b8019002e01a4a0b803f0076093c105940f071e25344a9898512322aa412082b303fe26843ebc68f0e2e22f445d88b5112e22b446287d70fea230c14894190619268633389578de61d4a4a6c07900ee006400b806900ea505c01f803b049e082ca078717002a04d40098073018a0e3c32f86ef1342253449a89870d1e07fc8088957112e296e45e875292af09042cf803b00821f5c43c828b0baa09742d78f78929b) (q (ReplayFast.packedGroup 6 0x332c37d855319120f2438f8c950d1a15642d38cb70ade12ec3729485197e3284417c661090a10cc1ee8449104e20bca329100a90b1bec38f86050ce6509c2e38389070e0d6ca41c1cf03dd51f63b08cb70ada32b4a3e86e70dfe1bf46508c03197e12d432f94818a9e32241ee947f8236134c3a98847117d51f63b08cb70ada32b438a8c950d1a1564a30856d195a328425a83c90e2a156446488c727661de4a3d8cbf0cbe5142a3dc71f0c0a1d143a3851106b6138c1f885e70bda18fca3cd3450396171aa20c3c107f950d60c284e4a86708c431453e38a6618343a253a584624d1296fc10927c52e660839336879332542b58cc5192a50d41e492df195a0fcc9d28cc9192a01fc5cc80cb0182413c2109478a74b325496f8cad274a0f2466294352882120ca198b98a88314cc2ce8ca1076a510296fccc5192a1a2496f8cc90e1a4ed296fd3a5079214a425d943525be107c211859d076a1d32a3cc42320ae1cbc82c547787be204403354758842108c3a2544b8ef22132a24c6170b890f9633a83e525a5510625a83f32882512a9bfc67328914b562178748879333141e4941f19921c3434393b4909f10cc9bf43c9909e0f2496a5473820e4f8e0ac8134a1bb12d496b484f998a0f246569435109e325420183f306aa0d746018ca1024a046c86e43c9a74a50d4427852b0e420f240ac813527c651c601583fea74b4e9465b546f991232fc58a877b194151b60e092fca8d708f431154698aa2332aa32c0c1173150d6a1a8c95198a15b4656855928ca2e62a33c7e10f0d51961f98687018250a446588350a9e12042198c88a8c7057c09054618eb60e8c5cc545f856a0d92a2ec2d1004a05caa2dc1dd1809516604b80cca86b331465b87611996325434485592869515e0828120a8ab1e1c3f0829ca8a717d49b3c66126cd49e6399872f24f14aa69549276a8a31bc43a9544f8cce1d4aa26c2290436228aa25d4291731468e8c287312345512638092d2a74b331464a86892749511e04b939ea88b025c0635443820e05caa20c719119623249d393b31142138c2f8943f8a221d32a1ec2b506d54ab60dd92aca87716c4265884710dd4e96662871328721d849d254398ac23252a1bc0eb01954aa639892a8a86b1c4c808543387461c4c06088370866153c644537f848e4dfaa18c2252685509e37d8746a84b08ec31154238aa232daa10c2a50542021a427c84f283f15ac64a50ad820e04d2427d0ad109d4fce33185b2a7db1e1c3f0829ea7c7141c28284bf026942b65cc8cc50e261a2c8568cc9276b1d749d2d011199542b65cc83a3198a4c0446387790e261a2c80890ad19954e6e37a936787ba16c2856cca10e421d843788cb70a561d2437e8477197d213e42790ad19954b5696a8cac909f213ca13535f848e0daa9a6c5a525a6172438282330ca609a40f753498476189a427ccad25aa213a988c0e90195213e5cc93110be21d346628cad2846213a988cb990746331498088cb274e32b43459420a5bb090444952d58ace3252856ccc517321a2c85652af829e4d0a88cc7730eed42b66568569198a1c64808c381071231ec9768b14909f1d7c4274c058dee42b23bec6910ef92356024942491a70124a0f47d7873a1f5a462c6f725a9031602580c49173169488c480585962012428c5a110a122ce25193e291630e749d245c58b4a1712456c719273522ae347934c914f014496e48a588aa4fb2451c5a1255d176636d85d8914316849f9424f8ce2093a445c2c71115226e3909010912f00dc9da46858d0a4d9a44ac04d2691220e1c8935e9103024498845d78b42175a2d8c59f0b61174e2d085d283c300dc0f041e3806e078a0efc03703bd0f8601c83e087bf00e41ef40ad806602b2095c0450255030e02180c28403011c1004203808e080a0f2c03703c90816023820487ef01241fb43f580920fd22eac5a10ba91e9645c87a4908322e44204869917221a23d9c8c50f6521ce46288729097231442547f1918a1fc23ddc8950f75219644a88828fbf22543ef483b912a20ea40fc895103d1dd64538774903b229c44047c3914e1f0a3cec8a70f39204e453881c8393204c0e447f990261fe23f7c8130fdd1f3e40987ce8f5b204c3d6485390ca214a423c865108d20b6432882c8f6321943d847ab90ca1eaa449c897180921ae45688aa8fd322b43f44843915a210a40bc8ad10d520464088816910f2044443483d902220f2442c81111a9208e408882290bb217444247e190ba1f823e2c85d0f891ef642e87bc912321744694815916620523b9c8b10ee51f0645887c08d9f2294367488d91461b3a412c8a10d9d1ece44d86ce8c7b224c31e478f912218f23c6c88d0c7910d6412843483931ecc0e440678f1e019a3c3c78d00cd1e163c380668eef1e1403340118eee00423bac775002116ce2cf85b28b6b167c2da477b8cd21dea96dc05125b54d76026935c900f1bfc403539f80964e7a905c5a724154cde0269336a85f08ac9a240b581de02d29c1c5a527054cf6028933ca71701349c5532b84564caa98ec03d26394c661189318823b00f408e542d81224c4a106c04f0419083e027820e8427013c109440180a21002202c05108090ffe02883fe87fb01441fe440380a2100a108c04f042107c601f81f0817700ec05d40b7807602da0e9c5ab03a5) (ReplayFast.packedGroup 6 0x794986829eaa97022406155458b2a12bc03d80eb01ee400c8f095452a9313e4aa3c1a72211551629f95438e860eeaaa0c41123ba104c8ef85950812476c20384f12a824b9425755418812476c203841123ba104c8ef84f10806165420a91e32a7f181c286553d880e3a6425784a90cde194c351869307fe4c9aa9dc4071d32102c20b841923b6477c8f1933d07820ff42ed84f123c211cc80180cd0136026432985b907d554e6090908aaa6f023c07280c6aa6b1b8436c832eaa6703c405b55318e460caa622c041188954be20b858101c24f12a96c5c107dd54ae25d8508aa53035406991c6aa4f038406b8ffe892b00d401c8037213d124624880610929549620b8efeaa473bd475f85d11e050c5618a813aaa431e1c42e8600a82f505c284547f8de651faa8fc6dd0dc61422147c247051d09d613a81f0aa3b0e5c123951ba5fe1ebc1b35519844a4fb2a83c5f10e9952de0ff88b08a770e0429d54b1858e4b42a4fc16102494fce464951095df059429c807f038514ee2a3853b0b1216342a7856d15de36ec6b08d911baa12d4219868d0e2a0df41bf8c6d16ee046c37c80ab0ef637c4a4f8183030206240c3875b119623249fd88351086120426783f107e614546fa8df90e3e18149f986fd2705527e37c84b50f521e9c3d193fb10864ac426794af0a2a0f249f98df895df0df41bf94b7293a1d4c45a88bf25621eac577949e978b12d43d94aefa56252c41e49385047e541c5eb8bcf176e2f145c38aef0e2a1a3408d80ab0eb606240c05507a5621a3ca8886c30e2a22246bc84331a8d527ea5883c9074a4e1412a80cd293e2f3c5db8b8715de046ca67c0ab0305527e1d1951120061c54a6741d7856e075c16f453baa0e54646f48dd50e2a0df4636949f079204a429d549f8e2a0b1c1d2949f06961c8c19681270a755466a8387611b821c541be837f18ae2d8c4d088b5256254445f055078a8e0df41bf950703765462a83cde91b02315c5b1868d134222f445a934f2562541c1e48729270a08fc5f083a301820a44a4b81f9111554661bf837d0ec22ddc6dd8c6d0df2046c6c88bf107460304120951b07921ca4a8c949eaa3703041d194af056622c446488cd0fd21ec416d83010361546616383a5270a0d2c12a832d019a4bbc7dd50dd8a264372a8bc0ed017954560ab813aaa27039c06555118746543e347875aaa1b0664801550b8fd20b6aa84c2b32987046c16d453b9b76144c25a853b0df2046ca615507a95e3602a82c6f1295952ae25a94aaaa071bc4a2754d18cc25342a80cc571bb607745b154d78e46535aa7fc107026d53f61209492a9f733a42428cdaa9f3192c1bd54f783aa0b82a7ac2c70dc9535e37f94d6a9e70754a78c3cd0b9953be03d811ea9d71be4a758c42a9db077437b85b2a9d71bd462f54e98566227aa73c7611b495396363875aa9c71d8468553f38e460d2c3a4874d0dce1bf42f88df103ba4fcaa70c6fd0b99537e1a586fb0e915376386889ea9b70b2410654d98c620da2a6bc3450e9153563188752a9a7077416c549d8cca5272a68c3dd0b69533e0608d78a99b0dd437254cb83fe4e72420c841118d53263b08c56a98f14aca5954c58e4a1b9296fc6fd25bd530e26794c190822132a5fc6651a9d52f6047802ea9771c7c2f754b98d0e526446492faa8f71bf4a3d54b78de61bc462154b58e3e5292a59c721294952c697d94af0d1e2f12a57c68d25f552b63328752a95704a4a54c51509c9522615d9488a94f1454265462d8de618b444654a58dfe0d543a4462d8c5a1d4aa51c12907e613aaa50c1550269527e3b28df883db07b42e3549d8cce2ce2a4dd30126ee266a9d4d3a9061152662d0871b113d525e3ae87611bcd4b7634892dca92b0a4ca49c0c10d220a3aa48c185031244faa47c6e90de236e2a46c7b31169522e04280810a8144060608691220114ee25a853aa9130acc60a548185760d92a3cc15b027551b6076846aa8d31fbc3675461845e0842a0fc07d0102070a9f1d3e5053d4ed60b68364a29f453c0c6905684fb09f4329501182ae04d264ac1ed137319dc2e6482f896a132a160c2c10dc9171604c80cc88ef024c98743c9a83e0f2423b8ccb0df6332464a870b0d1a404223bd3b50b8a0f243ae8cc908ee1bf465f8ca10a9e32241ee865f0dfe300c373882f195a12d4a3f482f8dfa32fc65086d50a9e32241ee86ff18061b44284850525664bbc08d90d888ef1bf465f865f0dfe300c65086e70b8a14ac65684b529010f26a0f85c528d21d7465086f119920f2438f85c5276a26e43a2882f0c0a205c65f88bb08ed26e665086f107924ed464a868d0b4e1714664871f137232b438a851127c63224a3688c928c151b625a88432766132ca3d83dd197d4f8e2a785c4a5bf1c7ca3c49b9897614ac372850925be1d22417c71f27c626e44db87450e9220bca3692fd1912127c2ce5439917e4e6e3d5817e905f18149cd8661197d17161e48cb70ec2332c3b28cc9192a1a342a98c890df61c7ca1c85a7194220bc65f86730c0a521496985c50dca521e1e283e6a7134e24272539b8be218149cd8cbea8fb0f7433086f5096a132c422883f27f6212c2d884e30be20fc42f354798c0a4e0aa32c1bb023605f29c1c5e70bda18fc9c19478a76b3254346855928ca332438593b4a8cb51f4665855128fa)))) (q (q (ReplayFast.packedGroup 6 0x3ec8ee840b0832476c8f1823b262903eeaac91df080e165422d84a8800f101c0038f5f01f60c848ed840923b2102c8ee845f01e20a4c05c83e700421ff46224321800e3d7caac91df07a213c427c91e122120f3c0038f5f01f602e401d832087a3001c7af80fb052655648ef80b9080e550c29e43cf81ca5532100c7c104010c8698a823d05260eea07dc40723c64c9c20c841523ba476422f879e800f101c00391e3264e106420a91dd23b20f04aaa4007800e46ac20380fb23b254b4aad83c123b6102ca9e40fb800e46ac11b803f052655648ef80b9081210448ed91dd262a03ac80195430812476caac91df0172101c07d853c85ef0434372411581d6031a07dd55923be13c427c954723c1030e0e781f28117165429c4053846e00a408282f7001f16fc0f940078172030c845849f04ba019400780070186422c1908231236e071c3c882d303be1ef41e8849123b210448ee806100b6014c04580ad079e0f6400880fb02291e4605c8124893f047c080915887a312448ec800f04ba001c061908b064208c48db81c70172016c02980650f2a1e443dc889703c20b4c1e8812101f604043b9808b22b11246007825d000e030c8458321046246dc0e380b900c20194203811f024a00ac08082d307ce45640ef844101161ee424f4321807a02e42038087003a047a061c00f000e097405c8407092246dc0e3879723b2425c190900301120a140619315010e476c010840b2aad030eaac91df017201840328407047a54e48e791dd05ae54ec0ef93c101850c86aac91df0172101c0258c452a72477420591db07820fac30c8320aa73165422d85410c3a12c23cbc00f000e0a4caac91df0172101c20484112a82476c8ee85952a8a1e5c98a87fd847a0eea3cbc01907fe181c2a0449f8f2a02b2248c0b9080e013c11880870032425c20491db08a7178c1ff431daa9a4422007d32723c610548ec83c1083247740ea955923be02e420383eb07ce19d42e386fd0a7a13e4278910923c2069ca1b9002800f0754aac91df0172101c00391e3264e106420a91dd23b20f041f583e70cea127c2e386fd0a81001e007908b000e476420891dd01d6400c044840923b601f412e955923be02e40308407063a0f6405687950f221ee4229800d01fa225c88482d709f2473c3a1853c863b001c8ec841123ba03ac801808904ba018402d805300ca0c740f084910f6a1ee407d87730f2a0f3c056431d800e476420491db00fa0c72248c41123ba0974030806503c21ee43ca80ad079e0452007c00723b210448ee80eb001e400a229c40923b6016c02983d10ee60c760e281c7236e178c106400f8172047c07f8101221206648ac400989ae14e2003c07d04ba02e40328407001e001c00480890116400c8ac80eb23ba102c8ed83c107d616b40f087b50f6e1e6c3fe831d077b040408f431daab2477c031806521160c74aaf8321880e0f041f3955923be02e42a78540863b55648ef80b900c6101c16982d7239e1d0c1af853d05f6135c27c812b221102fe18e83130dc9003e007825d2ab2477c05c806300c2019420383eb07de00ac1e0844123b602b4205879523ba1ffc24f85410e5a1d0c8e7834105a60b5ca9c400f80fa097403080650b5a16f405f8441015a1e543cb87b9107a07840e2800d001e071c8db83210ae2127c8ee953b0d3e1242190d55923be02e42038e9908a614e488484ef2ac102fe20383e70782476c05f840b200603ac8ee40bf880e16b41f383c5077a00b401585bd00fa028c149955923be02e474c80bf01f255748848115038e46dcab095650a7a13ec37283212689559629587390272558e19086e4aac314e42a084fb0c0a1b94190820e822b0974aac91df0172018c02d805300ca101c0f087b50f6e1dcc3fe811f211604542ca85412abf1cb43a18341239d55762d6825d00ca55740f087b50172016c029840707ce00ac1de811f0ee603f4845555d8526028c05f80f900fa55648ef81c5001a003c0e391b708a6163caae4453aab2477c05c806300ca101c29c854109ae1cb43a1860508a6473c10787fb05f60cfaaaec1a723c1556e2e083eaaab3104c8ec8407081a476c1e084172aaf4774aaac45b07cd554e04880b6817302e48ef841323b210348ed83c1080e0f9c05c91df0826476420b953caaa30264063554f838e080aa9fc50d0c2212c2229c06300b6014c3cd87730256071c17d820f236d02e62298407261a477405c91d9082a10248f191db0806553c03d953f0b2a12baa9fc49d2a7d553e0b3807b03ca12aa05cc453261a47740b0908b02ce473c03d840728824c9caa784ab0d2e1abca9691c123560b5c05c554f88a64c34a9ec45b23b94c36203840b0822476ca2091d888a701ec203852d08a612a48ee840b0822476c8ec879f87820f9a229d30d23b2135c0ad910902c2422c07e8167239e018c032840708a64774205841923b6478c1e0933d07d6178c2d685c1236e46ac18081c705ae04ac0f187bd0f3d114e98691d90a5a059c0ad807b0102101c229845d095e079499384f707824cf41f5953d0d2617a4aa781d100da01d404086d70b8e4d1416582bf005e09440f7554f83a20cb49a2554d834e400a986c52d02ce01ec20384150822478c8ee84af03cb1abc1dd40b9880e0fbc1f385ad004e079412c825d01723d7a0f2c06100ca) (q (ReplayFast.packedGroup 6 0x1acab34c897026d599e18f83270dc9599621083fcacc7023c07280b6acc303fc09b430f862e0c3c372565f846e4c52b2ec09f02e5596e0809622acb3005400e8086acaf004c00d8086ac9b593408f5655820a047ab29c07b00fe1502b28d3eb10ea4e1ab27c1212c9b4ccc082564b88ce0f9ab24c049077e51da172c2e503e5591e11e8624ac8b0bb498e40958126025432956438856056c27a8538a6db149c9b68340ac8317041f4555b8852556aacec22b2b39573633895ccac7f056ca7f563d81ca4c3ab1dc03b01da021ab1cc409077e0fd41efc3df102a206ab1bc3c507d958d612e80acac6701ec04184af0cde12a26adc21b1ab54b6e21185e325b558c62c681c2ac5f16fc99d562d8f0e200c19e562b8f8a080ab14c07f00fa0fac01681f2ac4f13f40858136ac4b041c9ae562382c2047a972c07f25c9207e10b81c703c5000640f939300020fd297cc0f725f158861068025018d587e01c841327255556212955485e70bccadf561d89ba39e2b0dcf030aee3c12b0cc09726e9585e74585811d1157861a295e0ac07013402795349dcb3b942bb8ee2ac03034c71c4db59c8a05347504d5b85fa0cf26acc5a71ab236d41ee8d5f0be6356a6acc5f90bea35641ee8db29de3580477884111dfd2a1eb018a871d6558560a881491cb9584e04780c6ac234e4c39a88010681583e0b08540ac1b038c06a8e38ac17109c1f5560982aa03fc08f560786022feab02c463016d580e111821d1d4d580620c84151dd54f2e0e393caabff03640708e1aab9f119c1f641bd837a575a6b2c6d90dbe14147228e9f1d3a3a84ae78d651d4557f617895e09d6b3ad476582191d813ad6113821d1d6957eeafd8ea11d4615cc74f55fbabf63bec2bb8efcabf716042bd8f00abf339742c08e58abef059c2108540abeb3a6c0ba8e84abe73a7c0ba8e88abe3224c40583689acb11bc26c8d64abdf132473055ed9ca2132476d55eb82ba0492af4c17d2bcf1eac4064db58b4a169c6dc8daf0be636d2af2c1010245578e0689392abc316942d595ac9bc357846ec85f91bc157862fa85f71bb5577e25687e49da73b4c76884471c21577620b95d6abb7008c05b55d98b5e3a6aaebc0df27d9366602480451ce1365e2d285a71b3217d46cb55d58db21b7c2d385a907fe142aae4d5c90e5e1cc476a55c99db21ccc78155c7ab8e5722ad9c6d90dc256caae9c5a50b5608dc0f955d1846e0a02a1dc66107ba50eaae7ce9b09923a82ae6c2a90d6d572e2d285a907d5572674f857f1d41571e2c185851df5571622d842507d1570e1808e66ab833acc73182d71db156fe0af8124ab7b231c9608364ab7716942d3807100de188aadccea90b5e3b42adbd467053156d677f869f1d9556ce099832eab6303c425453d18db21b4c21693d0a8eb1b643699474ab5f15ac6b955ad846a07ca15bc6f70b5e0b62122cef71e02137473b41fd845a08320e4c24503fa076415b81c8ab5711c446a55a98b4a169cad3c0830102188aad2c0f7095d07b638281ec8f171e2c29055a38cee4b4aad0c3c107d5567e117820eaac74cdcab18134ab3b072c0f7559b81de4c3aaccc2c70e4e0cb2acbc1f3267608dc2f455958bde4e942f355938b9a08dc969559182c20472ac7c0ef01ee11aaa36c0f528d956368069113034a4782ac5c0e72889562635686a70ca54de63719378ab0f19441298255255556162ce81bf0382560430d95838d720ee43a65581a5fa021c30e874caaff0f74aa455798a561c84abc84a509464bf43a4874d0daa181c96d8504aaf31924321859d0d6e1ac40df9578aafb1a4c30386b0aaf71c8c19655798c364ee2abbd5770e9a14cc29a86bba7721ae635d863f0d7155de252858f09464bf43a655758cde127435848ad8b4222b2ab9c157026d55c60949112aadf056409d556d90e622d29bcc54d087e4de2ab5c4bb0a0955a639194f4a897512c27255678c0e429aab2c20d065555863c987daaabf1c942f3555d8c061a4c358555991121f1aaabc893104955362958748a9bf1c8ca6f55498b621124aa3c82d10dd4b1e1f78429258d551611b81f6aa8710a41f755418c0a1d2aa9ec66b0c22171c178874caa770cd42888748aa730afc37254bb84860d8aa0bc56d0a0950163918345266907b633b81ec90fb0e2c6f047f9933607fc43e87f906194f06993815b026e4d74277831f18894c9e084810b18894c3607a9404988b1cf439c86e4825f00a4011812f282d077e16b81de827304e444bc10b02121b923fec63f0c9211aa3dac623297618a222cc46908b2194a3d0c15d023d1e7e0ac822f06320d7a3cbc6a90d46194a3c8c743085e18942e6849f8e860ca433586248923165435b44658e0a173222fc8230f41115e024804522910a6e3c387e10535080610087b487b303c425743d18846100a1e7c08500fa12ba198c5f307c10ca63a1862686430afca9840fb88ae119432940b986621b741944007800e470407d80f723ba03a4801840b23b655648ef80b90b120c8205cc007238203ec07b91dd0816476caac91df0172101c1e784f10a710f3e00391c101f603dc8ee80e92006102c8ed955923be0c868f09549261903ee00391c1080e03ec8ec84150822478c8ee86af095e153c07d91d9082a478c00391c108224774357955923be101c2ca84b081f7001c8e080b90082) (ReplayFast.packedGroup 6 0x7a60f49756af4f039c06257a588665dcabd1c06b005d1c3e25a870eaf43072c140579f82ea45eabcec133097e0442a6ec5a129b950663949418af37025405d5799ace24b4abcbc64d0dc95e1e15d86f12f0d5e5637884b52ec15e4e31c86cb06c55e1e25a9786aa5714ac390952aaf2316bc1f0578f826e0cb2bc6c6fd2e4d57b620c87889dc757b4771578b88265a82bc4c71f0bcd213e3328691109d5e1e38e92f4af0b05d426757838ca20a02bc0c08504191a160ff8684aeff00d401c84d2aec31684bb055db80f6576abbec1050245502e015802d28155dee2438448aef30bdc0b957778cc616c2bbac4cb108e2232bb9c5a10d12224abb8c4bb0dc95dbe2b6956aaedb1a24444576b805a0f8cb935769859600baa53c4b5294d5d9e011811e862f0c5c28f5765879a134abb1c5151ba95d8638c889e80231ef4008575f884e0f9abaed201201e069c88a575788ca5d5c2e3575ba5820d9abacc027005605caa54c195204d1c3e38794a8aeaf10a41f3531b8cde4c6aa74c71129d15d56392920a84cb02ac3348264aea710cc2275751a16645d40bc8f7eae9f19a4449574d9f62069c82e510ba00a069c885574ba222069c805574988de2352b85d70b23aa441c0d39000ae175c2c89c81951fa55d1e8ab91d5033a441aba2d05d2126069c7d84f359ed23c2c0d38f34ae8706547e857419bf25cfe6f885f51be917e62fc8df6ae7b16843d9573b812a02dab9cc0ef01790f0e1e183ec83d307a40175737ae4e5cac1f3573580a20fec0175733845e083293bc0f12d5949be0ad8136a26f49dc89b84e124dd5cc6b3892d30846564ab97d59d0bc2171a998d33126ba143ab96c6270b8d564eac9862725a55caeb938085085207bc2e357298cba099295dc5c7257617329bcd58726f20deab93c5cd2b2607bab92c09101755c8e15386710d6d5c869a787f6ae3f1d743af8db8ae3b0a4c35c45b38cbe1bbc2d9571b8412074a9b8c43926e15c66330859f03ba090444487c725854ea60ff93a92e2f17d44cd41af8d1e15ac06081af0eb5556614a82412ab20992b8ac74d0b361ae29f0c4a327c15c4e15a93b4ae1b0ad4a5d56518dee202c40493fb0fd216cc39882d8ac931684b28536d82a64db2a9fc42f2a7d4f6e2d093daaa7b1024b24400180920002a97c1512a5d20be378882e840b087410254ab8dfe54f2097c075025d1e4611e87908ff31c6c3fc52a98e3a52aa93cd279255122e632088b8adb70aecb8653cf809a4f3ab1ac0db2c6907262cf81c8ac4303a4b1041df8442077a24fc42f093d0ca611e83288a77156429d51018ac24402b54c75f292d5a2611b968888a7108c229566188465b6a007c237001d590e21d96a885cb08d4172415582aa59822c7c58f2c855a1611e9684ac8310a4b20568384625a0ab25c4272c950c861a28320915b1a24456555d8cd65572aa5c0d12a9509d61198274aa53035ca94552781c6549a18ac15906295136389944ca93b1964a4e54af8ad652ba451c7131145228638988a091171c8c445563d811e58f2b88c15d077955460749550ab431074ad0570f884e572a64ac7051929510620e9440a85f072ca17533d883a4cf2995c03f26555c36121839506c55c2e0c6819120715b6616296d8ae1312b41b143e58c260f92b83d6710bcd5c16b838b4b0cce19a4b828da8ae0f0e246d486591b4a0a9c3328d352e0e36843ae8da70c224ffc22d86b8ae0f198c32f8b4b071236a2b82c5531a695c0e1c48b4aae03072c10656ff8c221bf485356fd88c61adab7dc7270bdd5be60608691074615ac3ad88cb269e20d4148863b09014ef62178540847308e49de56f5846607ba291d3eb0fe60c2228fc15f2de9018e28f80630a455bde07880bcad1310a4b4456f585e659522f6c7250bd95bce10e85af038e0782b78c6fd0b8d5bbe0759444aa5b10a4a9656ed8ce21ad2b75c0ef2d595ba607a81c2adcf03c42319552adcb05940e1530d82ca4c32b4dc1612d36047ab71c1f1005a556ab70c3c307cd5b7e390850ea5f308ec97c409f813e027432956dd81ee08ec35782ae896303d425856db8bb60ffab6cc2c3005d5b5e01681f0adab03ac25456d3a5565b460b7802ea79f055c9e756cf81d20312224c433089152364ab82b329195b3636a86db0e915b2e28387210bb21412b64c5a90b4e1b7c36c85052d8f107c1ff56c58d8618f2b55c7232d555b0e9609480ad830ddc32956bfa0ae137482756bd874603047dd56bb8ec637a2b5cc6070e995ade16383a52d5506be0d787b111995ad61a19334ad671b5c19656b181820e8c82056af81da5ab6048930ead570d2c19656a981625a9e12880a0a53f415c9518471253d5a9634985e6ad470fcc2fa8850ad434e4c42c8524ad3f19ac2e342f7821e0bda102c28904095a7601c841127255a6e00e801502c210ac04356998842021ab4bc72125c95a5634b84a6ac0b03c4b0242058ba20812b49c59703855a4616b8340ad1f008c063568d8b2e05942a0479b8f3604aa22fc12b08be0fdab45c1652c755a262e08624ad0f008c987568582ce1d0c1af56838bc6083ab40c41f07f959fe21483eaacfb108c20055a383de568c0f9567b8d321262b3cc467016d59de0b38743085e14f2b3ac0ed016d59ce076930eace30f0420e83e6acdf109c29c566d847a021ab35c6110cd6))) (q (ReplayFast.packedGroup 6 0x40ec29184b51a8236fc5ab866106d5148e19c872d0a1a0aec37585231b7e2f7428a824725e5148e15d86930b3e1b3c29185f103f21ac4c08c5eb083e12a281dcc49186212d481d55578aa66002367c59f0f661b3c4338c6126ce5c34599503b97062c046298c21048e198c2cf84332aad0a3e39288a9072a1a4c2d398010cda0e1c095872d2f6a154cc0797bf2fd60a4c15382ab2d9e07dc1478c311afe2cfc19c81dd07664852147c39520760e54a5788cb118e4d3c960970d15d60304147503b9706314c61080c107ba40eabf5c6930d661adc304860b2fd612a2c06c257301300a40b957f382361eccbf957eb80f603d41af83baa5530e8463a48a9825631d41d088a92fd549962b492a8915360044548d09174a04ac63a8387181e0acc19c87110dd607fc18487f30fce530a770c0ab02363c9a454c12b18ea60043368387181e0acc19c87110dd61cb434998090a1a33f425a85151dc249949f588a90e6e17c49e1580982566024c06580f8cda1c04b83580d98ea602ea578ce4b0131c940958c7530020e1c60782b306721c4437588cb11924fec9ef830903f2482c2f886031a0e4d9c2a98cd4b00f225c09e556daada266ac02c4bb2ff35fe42a6580182566004c01c75d19755ffe38897feb0035fdc3ae82bb0e2256f46c257ff83fe266c3988308affb4b043bc94d506c55fee9ec899aaff310e42ab57f78eba343aa5bc241296d5f7e33597dea92f1cb43b494969d9b0ecc76657f5848e5f72bf9c7e505b55fc6121974f88665d3abf7c3392985514e3759452afdb08c410857eb8ec6342a12fc25b04be224abf4c15d03855ee60e597b882571d8c09554078cae0a54a76940726055f9e0489674afc70ad416f48c383ba53b4271d35305bd04ae09584e30712230c09597e3070e0e0460797e596421dec66a57e38aa604aa461c12b071204ac4618b63070e315c3bd85531a9d56f6346816d073615acade875a918704ac2a986eb2fc6046c15a88c316660f741cd9713101620249fd88430fd24d9c26a873505b5230e08d82b50dd6077416f88c30fc95f8e0958553070e1bac5808c2104865c74bf0c80b25995c7605583dd0cc65c72bc2c39b2e195c769fd882b282a4d9c2288265286b17c4241971c89c704ac1c08389070e138c6858b6318ae046c2a98d4f109302ac72d44e38e1604ac1c3838907021bac33684e31a0e2c84607811b0aa63354055978519fa12d428a84cf107e212442587ad0302060c2b49434af0b2c8409587010aa633540558669181e046c2d286eb0e5212ec37282b105925c9c1e68ce50866113c41488430fd2135439982da89c704ac1c383890702154c3aa84e316be314c6a695e7815653c608d8e5b82da4b34457d5e70301138e095866d0e161bac39694f10a1a5e1428a84e302360ad49a58e5b024600ac014973689c725f458084e31841171e05586eb099e21144248847282a1eb445792c304ca060c0ea8293036a171c1dd85f1066a1cdabc2c12b0cda312408d88d317a953c6095866d2eae1694385872909765c1c37282cb05925cdc0108027087a05cc955855929e2046c46997b525da2baaa78cb0118aa1a1c97648d3856a1bac1cc92bf1012210c3f482db05be1ccc0ea94f109a9138e33480ab048612d40b692cd0ad2202c404880d25da20aca0a884327661eac31a868d089a4b0c13284cf09c605fc071821f0292234abadc4bb29614f3604f8172a6971bac25a85150f3b1ecc9e647758cc60dae15a970d03ba594215ec4ad10cd04ae17d875d0e161d8c3ba838f074a343c5f2824702da04ac6e285692a225d6c463412b82da2f94123868f09ae3614be5934b018206bca8892ed115606dc0dc88c7119a086414f92c10f621f741b581b30f3a0af4095534b9b0a5f2ca49934b2a211dd63ae87751a1e0df45f28c5b02361c2c375872d07465f842868dc5096a14542b490cf2a225794af588c9231e477c4219784afc32f941d1837f16ce0df43b18de9154a2a8c39684bb2fc25f8cadf8e5129621c1cbf286b9286e5af46c257e5874642cc2df909d04ba361479395372d795f8e39683bb2bd64e3c85f968d0e66433abf0c3b305561ca41be82c70e5a0cb4195960902624e0485f93b929621cc4383861321a51dd63ae87631bd21c2c3758361073605b4bf08c5b056a046cb898775054e0e32bf0c39b070a2d9c9668c61119e3614be5868d0eb55f7e30186b2afbb1a442198888a5e73b849794775901220343f487ab05b605f419a81b5077510d63ba8434afaf046cbeb57db8ce20a02becc6e32ed210f42a657d79176210c267576d8b425db2beac5f529d94e1e3439386ae5b5e5445d572b83de5cacb965621845a5882be9c22d055d5f46be88c20aed30b24bb45637878658dc2a6537d88661a449be57d198ae121c61857cfadee5ce435b57cda7424b22be5c56b1b0907a6bab81e8af930b9c37257c780fe0f9abe2c6cd09a55f0e3668362af834704894818d204d5c1e34986032e0e4b4abdfd54307de109435857bd8d1a4bb2bd6d2c12f595eee393920aaf7308ac10655af8ad256babdac68f2f695ede08d80c11f615ed63468bc0af67022406880acaf63109c2a057af82e205bc9ba54e998b653a465d55dfabbe5c4aa8ec16d2a395eb6bc993eaaf5710941f757a9884e0fba971d2e308915d5e020803f0b99) (q (ReplayFast.packedGroup 6 0x534637a94d0a70f1c4c9c3552b8ada54aa9b3c6f526cd5c6e164971aa9db198ca764329885e0ca2172c1cf05c95236379948cb00701f431453f58cc653b40ee93f4afff19bc35954818fea5202a6ec66129b9171e15d85c71d995fbe39286930d661ac42f382ad07f212a2befc42b09515dd60dd816d0ac2220c3d792feaeaf158497f572f893a1adaa62c08329895c1e5f88d910376594606085612019577e3399756a9bb0f74a6e55618c0617223c1c7832585542e03d84a8aa130fbc1e552e388664b8aa6ec4850891531603d84aaa81b0aec1c993b4a7e7225c09a4ecd85765032709c24d26890f061e083e89afb14646cf4d358d1a5d3a5aed561053121ae2448d60909b167c330874f8d1e091c4494711a9e64b0a008c01103c1127e11e849e85df4b149b04201890e35c20f6c75d03da0bbc38882bb2b7a35c20f1c1c70402078a177c76503da0e1c17786ed0e6f154461e42ef87121d8c3b281ed0e6e1b243a783870eca07b415d866d0aa230f45a582432db60bbc4058da10e02154c69a950b0cfa5d3c6b347378ec61d940f687370e9f15446d24737870e1d940f683950e220aec2a88c3d16960ce4b6d82ef1012368444f94dd0e6e4d346d1473787563b32177c1dd0cc659420f6c2ef0eca07b2177c75d0aa20bba19dc68d0aca1d6a177c7110dd60bbc19d83850e6e0e543a7433b85de1bac1ca871105761d3c3f397ad096a0cec62847b786c20e323a7c8c7109a1c449d1875b0d1a49946be4737872a0aec96097ad2db612d45ae42ef85de0e5438882bb0e6e577c19d4737ab7a30ea19dc6eb05765fba177d3f30a9e0e1417783ad2a2e1c4415d87370f6e168c375839505765b6c05595091016202470993a72fe24f7cb8342ef870a1c44177854f05260aec39b87b704865dd4b6d42efa7e621ac1c2854f0ada0eec17782e311a61c4415d87370e9e0cea435c3612fc91edeade8b468e6f56f469845a38d1e5cba19dc39505760cec5798b47048e10cc9b0880b10124e9c9ef97ff16e61a4cbef94c516dd0cee16986970dd60e5438882bb04865b6c05586692a12202c4048c61105650549a793a727be21ac46792c304ca1d6c01b821f2e0e10ccbf8844f089a168c1eb848301c611cc0f186b90b3a1edc2f885110fb61cdc14e833b0522011c3c257079792362cbff866b0e0a36343929706a7e70e54c0187630dd60aec9f98c6cb0070e143b18b772db631844679801a95e3642bf5c6430c921aca9cdd39b10195f9617d83a6af3301f403d835eaeeb1e0c132572f8d1a2f22b94c49d0d715c5e30487250d260fe42f3555f8b3e0f74bba54fd852a53f2642c7250a110a3e060856b208504ae095828f071e07b4aaf838107120e1c63a8b1117fe5c3408d880d0f56154c64280ab02da0602b5dc241052a0992aafc1ed0256600a0f4c66b0e0a07a2aabc24701560a541b187832e51542eb6d8243015619a4405882b282a0994961829303aa1adc2e68483079a1142a84d6db04865c7440547f18dd61fc2a4bc247101d07b60f68381292d098e120829504c5234e2d388d2a9d35c4c62b53f38672046caef82daa69712b4b894d53afca341a0f6d371051e0e3c09586eb27e61d746a98be50d1e4d2c6c297cb295e030421988cb11924fec41a93a727be12041f894e91bbe54246f285a12ffe07b44cd55098d261c9430185e6a9d31bacb8b93671bca17c4349955ea98b167c3308892a7e71c44147838f02561bac9f9875d17ca377c9a594c52f963794a8885a1119623249d393df2ffe266c6c281ed8d9a17c4a5b94e903da2d9aa62c5a50d261c94301931b1b0a482c11f81f911614fce14794970e221d745f297cb2a22232c9d397171bca169c349836f26354d2e3888dc5269615a49d993f2a92f0a3c09583a6a8d3042409e53a98ce21aca9a6c6932fbd4d2e9328dc486d7091c575428f82560a3c1b5875d070232ea1b5c28f07020daa90ac07b055d1fc619c950886d70a3c90a937126961c44375875d18b62f9419c82b302360e7c16d87eb0fca4e9c3f897ff061237940fc86930c06482c9a686d106d54dc6a4b96baa69b19d421c85a50d26180caae931b2fbe094c22d934ca42b4d2c90a52f3a5e6255a90ac711051e1d743b18ddf18b637a419c82b302362f941cf93a91bca169c349855718b6377c9b8931b16ce094c0ee81f5242a56fc84e538382c6070a9a5c37d051d0dae335860306d54bcea8588baa07715042854dbfa5a659c49c146cf8b4251a2147c28f02561b3c3b18cb691a712eca6248a98236230a367c28f1152600437582bb0ec60e241c38b6318ae5b6c19c8dbf10110a3e095980107120a3c336838711521bac3678bff196a2c4415a811b207632cc38088d3172940ee2fa866311851b3e4548395057660041c4828f0dd61b3c19c8dbf10125c3495f8aea9b7f1fa4a6146cf8aa60e241c38c5518422c042d085eb8d0e090cb6d880b2e9e30c22e3c1ff10124f7c184428f915204acc00866d070e0a3c5ff82b50e1617ac65384b50a2a154c642811b2696167c31c8cb307121d542e38b108bd70e1c5ff8725172a0e642a98389301e2c443ba8cb28a4723243ad436baf3217aa147c28f0d2660043368387115204ac39695572fd60a9c156836b0e02180cc07955d2e5e60421b5c72d02565facbda82ad054e0e5415d870b0dd6) (ReplayFast.packedGroup 6 0x90437f41b384b61d74381825b146a15ac0d987631b2106cec12837d2b0a06ccbee83dd0cc228d412d85630256153c2b5859f0e0a1c0c3688ced148a291c2d18bc903da091c64c8f8d086219241e1888910ce4d9ca2985f10e621cbc6c685e707f249aa7c6ca350ad61c0c12d837d19da07b464c83432b0a158c09581b32fba0f742ac86d50a9e1c142a6975907da60cc40593fb26ce0e143988b472e4a02ac7c65833946a15ac381837d19da2f242ac86d50a9a05acc15c2472761609651a870327455f763818a3504b656142b1812b0a9e15ac69856a38ab63412935d7550686081c935852d27c21aeab1bc5f11a2131e60fc8c78ab0b096c3ae8703146a15ac6b8547d99e207b464e539584ce036c1304d1d99da07b464c4a5b8a3a04aa100c2011a7d28d612d87032b0a296c3b18a3506fa348251ad39504b628d4095854f14b61c0cac2837d272a096c51a812b19da1a3438581b30e0a1b5466f83dd28fa3474682856d0a9a58dc21f8baf019a03048244d1d8e06337c12d81b30da23472a3ec37d0e06296cac28cdf272a096c51a812b19da1a3438581b30da25f742b68d051a3b145425a96a31a3a1a4ca3e57dd94b61c0cac2837d272a337c0d983dd0e0a5d641f697dd070a2caabeec25901565c947d052dd8cc64b72b7cc6932eaa179c23ec1f908f9505e36a86d1282d561612d875d0736096c38587032b0a168c3ad5585ab0a231c96092cd0e060e14579558584b61c2cabbc68f2a37091c1cc875b118e4b0432b54d5836a05b40d6484d886621329cac25b0eba0df412d870b0e0633ec1c28b5525da1a3c5e94daf8ec636ea52dc75d04b528d63b2825a88fb0fc4b7c425b88fa1d8412d488f8376060a1b3c39706cd1bfea81971d1179096e12d86ff0a9e360c37f825b0a9e2f8c37f8daf04b60e142a786e708fa06cc32f856b16ca1a341be8d0d04860e643ad86c7101d096e0d9847d0cbe1bfc373825b06fa0e1467c888f16a5096e0d9847d0cbe1b9c12d8a5a8c7b2e6c1ca8bac84b720ac9fd81b308fa197c31e86e7146a0f74a68939504b65c729cac3850dfe2bc41d194d503664e5423e54d586fa2ca212dc63b04b550d60779552946b06cc23e86ff0dce0df466e865f073628d45dc53b187360d9a6d7c8c70ef206cc23e865f0dce1d4a684c12917351f4e1ee866129a911f637f870317e611f41cc8dae88fb1c0c37f8daf0e061bfc684847d17e605b42a78deb1b26158c0dd951a88fb1bfc3818bf31a1236f431e81b31ac611f46c9478f8c4a1ae223ec6610d1e167c06084332fba15ac3c792b710ce4ec43e9936708fa50d4a4954e58d1a10cc449880b119653941b154d5890a4b8a684c6ff0e0636bc38186ff1a1118f637f870329aa0df46918d090c7a219c37f870329aa12b41be8d230736195e0b683668c7b18f437f94d50e0637e40d995770ece37ac9b395848c7b1bfca6a87031bf20df469181b30ece37ac1cd86810cae167c34d8bf3048e364ca4987810c7a10ccac257cd906e03045f947bb8f762002a40c3952901428615d90a126c153563af86ff17de53540d9865f0dce3462b8fc5131bad56162a78d62aaef5c7c6de54d586fa347a9cac65f0dce28d29b4cd1917dd36be1be8d229a3703dc2554d19872e28d2688d82b26cd34261238bf299ff4b043bc94d506cd2ea6a81816d2f9906ce37f8ba90e0a36bc0d9838506fa2db468a897792ee540a67ac6ab0ca5339e0248047270d336601a803909a931e6149936897531d740d94b2589ea1432455c42b2b4906ce38187051b162fa438286ff0e0637cc385837d1a2e0e6c346856b0eb623343d8816d03da330c36b86d1018222ac0d981f9024e0d0c19749e78ec637c22fbc5f70be637ca4f2cc131a3a3464224cc131a3a60f467a89e519fe11246888c131a3a1bc43ae8d1b164a5bfc63c8ce707424e5419d49e5889234446098d1d304a1d7468d8721261111266098d1d307e60cc6098d1d0cbe33d43788753089231e438b8ba88893304c68e87611a12197c67a86f113ca279c1a584492aee17c4c158c131a3a1d846848cf526ce153c66c4449982634741a587611a12197c67a89e513ce610cac2874d093a11242f88cd9307620a2c21cc131a3a1d846848cf50de214ac67f87150ea62ea65d488b530834ac4a88583f8eba346ac1ec7611a1160ee40b9366b057205c45d8752889333d4241849d19ce3364c158448964b304c68e86650cce197c66c8b251a2260e624e9837854e609e30886b89a331d7c68c425b84b6113a609c55319b260dc6888cf5070e0e24c138c12b06f154468498370eca346ac1bc5511a1260dc3b38d18b06f336467a861130564dbc0ea838707125bfc6098b2518f21be408d92e905661fa416f58359196505413358338ad6339aa21c097288560c62108400b05f025c0b953af8cd61844b35930928921ac49d78746b05b008c09b566d885a59b2c15c3cd07ba4ffc688582986961c8c3a458278ef62c92c12c52b1a3615443ae8d1cb04708b4c10c1d12689607e41a8480a797085c9e5581d84e65672c0dc13b026a1c8444b58198e8213bc372581784ee5baac0ac15d0239604e167837aa5d302ac33492e8b023008c03d8120ae5f19bcb97580fa6de56742f441e3842e078abeac6632fa95e4620a9790aed719d4bb5412f80da04ba19dc7150675))))) (q (q (q (ReplayFast.packedGroup 6 0x12a26dccdb913f6370e2c4876113b536e64f1858913b61564010804b009a01c4288855313a20fac4e3848529ba0f74823882b228a0634430c8610b0d36263039788968700fcb2f40a981522a7e81d856b0aa2364251dc1272a562dd2054cdb91bd640ec3ac837d015128e602680510a1d02a62a7856b0152156461b8d6d023634b451c8a3b06fe0e945a1937901565794b928f268fe307e444540a98ab21fc454f80a9097615340b787212a56404c09a4a9f8fe20f242b5854f097619346b68d2d153e30dc88c82c0953f1bc46e147f1879206cc2b58c370ad635b42b5854f1a5a0acc373856b304a22f445d93fb0fd21fc4a618a9f066a14ac37e950726ce362288cc721015140ee2b1856b1b013b861ba97709bd737ac2b485631b8137ae6f58db89bf315a42b58d789bd70df42a785691a8e366c626982502360dfc45f8b5b0f5602ac0c1818b0301378e36e93309b87609415988bb0fd21fc4a618a9f066a1c84aa641d993362792054c75d16e9029e08d9825117e1eac0c080a7015205f445d8843117a4fec378866507ba3444a68947f09aa088c20d81d9096e12e40a891189b7315ac67442c98e520b243724da78eca2dd26c7c57323b9360e1cd9511258a4d7a0d7c3a3035d357e05b80bd0ce202526a8c0ff2941347e028969897c704d481d4b9b87420e8c5cd4b7596ea2f8c68f4d0d81564e6c9644c6b82363cba5f7c2252bad2dd65658bef0aa6357c6dc838718d60e2408d884916e933269ce9721052132e611293e698b31ebc0d64be395961d845f14bef8ec237e216cc15929fd098646392c111921fa4465941527f6198c12182b50dee0774a76936104c20b649ca82df0b6a1054113886c97c70e046fc4acb9596018a566d4d912ad2b2e2a88df90a9e357c332948f15964da468f4acb8a9e14ec5f78acb199215446fc8db91abe1c5c566837f16e92b36a8180ab116a22fc95887ab159a046c1be8c6a959b06040c1818b17c52b2e6dc8d5f159a2b2c1d2837d06fe4de463595e516ea5c947704bef87462fba5f1d51117dd2d961ca9786953f15ac6c74883830e410a364c76100c516ce457836880c7018c2d985531bd5018e3648d5116ca02ac0318d0d1b4e220ca788c58910716cc65c46c98b661b22200c41f08011f0e15a86f3101d16ce5f180631a1a05b4c158c61119e202c9a793fb048e220cb8d8b65307a2a7c3d8875f2d521a3c1538d83067603043ea856b29264bfc6e182910e2606e40fc82191bc60a7cbaa934d0fba17c46ee87c32a9e16ca441c0631a1a05b44418be2ae37018c686983d1752369aa97c71926c92a66bcb854c9107018c686888318c2233c54c45c78e36171a365d70d258a0cea364c3891bd5114636486bd0d861b2c97a444b88a218bc22554bb8b4e16943125439917a50669fd94eca66f129c7954cb9870e37aa54fcbe300c634341cc880d117e2a7c5b2970d297631643608387289e37aa54fc0631a1a2a7c15a838518b12a7e0318d0d0732203444e4a9d8e2a15a43ad4a9b846e07c2031ca9b116a4ac4031489191221e1a54dc3811bd60dfcc1f8b6480c72f8c031983d153e2a6c54e8cb91bc64cdc9804cb9953e2a6ca978cb9058e018c9c28be30d1e50e46e19419070237acb54837f16ca0904333837d18b260f46c18957117a4d3ca498293269a1c1aa1cca9d00c660f454f8a9b0e2a50e2a97c06317c61a3c54e983d153e2a6c38b94398eb64cde2ac93789bcf0b34129837a953b0e9465c8a99a95e360a1f1cf8b02ee473a031c371070237ac1bf8b6500c60df462c83e302d660f46d395e52a06046c45f909d0f56151c0c090d104ba065485994471f75018e1be81d506fe2d9462c8063066a0e046f58da70de6540c08d88bb0fd20b82031c37f2b3a316403182c7307a2d9419587090e521c9c6e18de30ad21a1c3ad88c707021de44d08dea87c7018c163816f06fe2a641be83b507c6567419580b902ae4cda1f1c3e306ee018c0b5983d2e362f8c6f18713035e360a1f1c37d18b22a641da837f2d5e2a7421c938f283e018c1638a9b153e05bc0b8983d16ca00bc0f783e31bba07746c1945917c6030480a43e3aed60f8c33a86d108d64f3c1964a9d82d60dfc5b28d5101560e041be8deb2872316254cd83d06fa31646d395e50236422a031ccb902de60f41bf8b65153a2a64c2184d7070237ac6f398470cce3544b92984501560df497781352c4a3164793813f02ae05647cc8547304a046c7af8f8b00c63e6c3af88bd03720cdc42c856b105654bcb0f8450b08f05acc1e837f16ca37ac6f38d512e4a02ac2a3837d1f3631640c89439a87260926f3cdeb06fe2d9454d8a9f02de05c49ba83770ebe379c98d86931b062f8ca5b8de2b08b60f41bf8b651aa25c940558f3ab08732e4c1e8dc3271615a4094856f22814d963449364b07f540c6d3583d87462f8a842d085210e0a147d858338df2046c16f58258cca255abeec091005d1f561cd87d4adfb06cc01f803d05f1566e2bd92868fa7167c3e95585ab0a32c2acacccb03da3482ac2c1ed1a094f2e02393caa8a7197c68852dd8d265652935c42307fd3e362cf92dc9b1b06ec2c34a35887219bcb9186b708d6024cacd470582da60aa1b3c24102da0d9a381c1cd04ad1bfe0b6836887f3192c3378093016a5bf2136c26d2b350f0e1be83a684b7) (q (ReplayFast.packedGroup 6 0x3824afe8e10ac33038406f96012c323b1a6cbc6d90da6365c3a28d9c81ff013407f48c38dee230ac31c0df01b2383ac30c049008e3af2c2fc1512c3b053c76a560181c2580277cc12b18793b3e74781851cf13ade781961d1df139b675b8e6d1d9d39be22083ec959703f473795c5159539be07e8e6f01fa16942d4854f07d9617634c95b4b0b70eb4a98584d8ebe32eabeec57f00c537866f08062aecf055c0e14edb8b263b6aa12c5a50b4e1abca1255f58632567aa5ec4b509a53bde35b861e95975c3c5654debab9237aa77ac5a52b413bce07e85a50b52573a777c3b71d8d39c632385a50c82169c30f97550d6d08be1178efd08e23bda122c2451dde136426d8e709ddf3bd42708e749dd7055ca7f4e9b809a041cb234e8581ea5b92737d38f2b952b2eae584291d4a3a8474f86d90c8e190436995c71595394e08095cb0106047a117c47308f23bca07ec0fd1ca65824a5e8e85045e3bac74d858d1dde067473754bd9dd63a6c07e97111ca52b2e3a286b10e5e1a645654e358db21b7c02680510a15296e02594bc845f03f47298eeb1d36057411785471d0a070c07680e714b638d40cc8e6ea8ff03b40e14eeb81fa394cb048eeaa803118c2ab533182562f32776c9e51a060fcc6754eeb9cde03f47298185031a3a147568e349db70574b744de18b4a169c6f040ff81fe4dd2768d767261d3b1623196f69d771b8436986d90dbe2a62756c04b309910062d385a90801385e5ab80ab1a81356eb2d8a98845f03f4729822f1d36356cb888e849ab71b6436f86e10da605ac54c4a5b82ba00f402680ff2802220607381c2845f3bbc117818b1d091e6e2908a5b0a4908be07e8e53007a06440ca8e6f1c6a013499840fd81fa08bcbee83bb01fa3a6cafa985b1c2e22042a3810728fd03f607e97dd1d8a08bc76886d90c8e19043698eea81fb616c70b80ed1d5a5f74762822f1da2052c36c86e1075a3b6ca0f81c32702055c0b28ebb065639bc776828305fa356c07e8b93172a1fec289879ab0b705ec74d83ad02f23a1476d87590a8e3bba775c5990b2e3bac77687490d6e1a7c3998b74afbb5f7470b817b076e3a6abeec3b7302e57d2756c22f1da216942d582d305ae3ab413d81f4ac8f16ac2d4803b2fb951fe77781911cdd4dc62d285ab28fd08be11793711d350ebe3309548845f08bc07a83af1db64e0c2c987591ddd4dc69b8822f02f65b9c70b53719d0a4dc40bc8e16a6e30ed474d8e852a6e061c71a422f806a08bc75d804730b60ecc7628219076a3a6c0a49647050a38d4a9b985d076a4dc2c2ec3b31d8a08bc75d8035008e616c10c83b51d360524b23828528b238d2b23ceeb0d3e591ca2a585b9dd6038c06b80dd1d8a38d4b0c8e16ac8f101cb23422f845e4e02b23c5a50b4e3bac20b8ef11dda1d0cb235859811e033c0635619811e02d2a03c0d301be38c26f9c6470c825864a0386b29bbb37745ba87651bb537763b187671bb9279e81d89e71be5615e1a5959ea5ab1b6436992d50e8d61562fa85f316e9613ec278185030e389a736c3071cd9614e36c86d30e8e1d240b089c6a6d31b642d285a70da64da43a358518b4e16ac116820eab87570c74b584f9cce0664715584d807a16ac2d48097020200bac25c2bb3093090c4075535938e54d2c23c231041d61167358e790ba239c2ae1d5c31d25610ec218e9caa4b549420d84191df55496a928f02ab8b16942d495c4b0873a4c2e88ea4ab3f169c2d5959e9dd31374b504eaf9dd216bc757583f9c2e387c2648e00b07b0bb4adf57a38992398abcbd4f11d49514e37a9452aba7393474a81751d014f5611e86d90b4a169c369946b27aa574a15ed4ed057a5c32bc4c42f2ea9504ea09978782f605dc721576b847a1dbabaac23b29755cfe2d285ab27355c86323864107661ada748ce071d2a0974748571b8b5616a403997a29ccb3994714818d1cf5504ea098e44ad5308b49c05699874a0eeab0cc5a70b565862b2fc23104195866155820caba7191c32086b6a8ff51fcae955d9844a037c14f554f9d4e16bc75d554d8db21b84155938107560caaa9ac6470c821aca9e1c6470c824f0aa83c5a70b5607f4a9a54f1abb23a42a6cd6e715311ed611b8b43085e1ed2a50c1071101523e1c281f0a8ff0e1454d540784624e029f3c5a50b4e01fc03e8622a4d7169c2d4926aa77f16942d58273273708cc0f853719d36385c0bb8e84a6d31d242179424a6bf57245ba5331820e586296ac6d90b4a169c369861f04624b52970c42f0c454b5696a8622a5a3594c8a2c42b095d37de12094068edf10b4a5d476b8ed62dd43b685f71bed1dae3b5876f2e7d4466322864b0d6540ee3ae875f16e936be6d78dbc9b87370c6f5c0630ece2dd26e1c76526e136e63b2812b0eba36a24f7c42b27c215024f1c42b277d2756095806293a3046c5c54209805a08241ff49cbaed24b424e3c61b0c3a021a47ac9c711ea15444ed49c791ea276c2a789fb138e1d7c4f749c7938e23d44ed8db900a2013c010807113961d744fa852b281e27441f389d513ca4ffc2b283f313c60f7494948f58ae236e4035801b00e2272c2af876113f60e2447a930f0aa6271c254848525c136e64e5858900da01c42a08db90b12276c3b089fb003e01bc3b389ef0c220e241c381ef26dd36e66e189fb00e201ac2c48db90aa6) (ReplayFast.packedGroup 6 0x6164715405d807616ac2d48a5a801b058c0fe800d01b6071c74a80cf2fd2036c0688e31019e39340bc94451d0100362fe8239063210040b180d1038e033c07e83cd0b4a169c7218203001a0becc2883b91cce38ac7508ea530863a7426e8dc729e25114afe9412801b5aa410185fd1c8608e418c8401038e0174030805f01fa0ec41dc8ea11d26610c74e83bf09ba0fdc22f8821001a58aa1d8c203038e0ee473342038bfa08e40fe81c70406541cc2886d91c861b4c3a5831908024efcae485a50b4e33046638caf1ca63ada101d50730a21b6472186d30e960c6420095c30f8a080cb9f95c900c6148418082ff07623ae2290c3890b4a169c73c82a70ed5080e36c86d30e9616942d387351cea39e4c22852104051cd636c86d30e961cd43de47c5aa0e61441d88e6c8e6b03f41e685a506023af4760954f09ba1cd46e543198db21b7c18c850a8f7b3b541808ebe8bfb058c06d80dd1d8e071c1db8e9e8473058c06e8239038e3a7c06d8eee847307f406796e50471148607e83cd0b5e553cadc83011cd108e6215816301b603440e380cf01fa0f342d285a71c563a540258e491c865aa474998430a4208e401f9797155114867528e670db2169c3698e972a0e1d1c1808731198d07f60b181fd0b2a036c06e81c71d3e3b1c2c88efd0eb20ec476f42759c92143a0fec16301ba071c36c86df03fa142c2848e490b1a3a7a0fec163038e07f413a854f0bfa14842cc8e668bfb166475045218ae2036c0e3805d00c203f42d285a70b323a5474e8e432d520efc26e984307ee35146e3881907ba2154290427582c6034406e81c71d3e39cc71c858d1dfa033c0ce94451d1107f62d385a90809058e0e38e0702c6386413a85fd1c36035c0fe8dfc8bfb166c2fe41fd9c06058c70c827503fa071c703859701fa0f347108e030db21b7c2d385a91c3e142426d967d1c4606747028ead307e365a0fec1c71c0e033c2c98e1b01ae37f4a2281fd1c0917f62008319883e575213ac1631c32071c70385a70b524e3c1ff41fd819e06640658dfc82c7380c0b181fd04ea069c6fe4275838e562c70341fd833a38120b1c1fd038e381c71082751c36038c70796a91c16058c2c6831882c7380470180fd079a1b84369816302ca4efc7089507307e382417c82d72c0d0c660e38e07019e070a13ace21038e381c06785932dca0fc436c86df0a1615ba0fece0303fa138413a8e2083fb380c0fe8e1b01ae37f47568e0504ea06747104275838e381c067815d2c6107f60e38e07019e09d46fe80d51c1e07f47218e231bfa00f41f880fd0db21b7c2d285a70ab211e42878d75145635dc2d785f30bea61946bc8d7b066a614a13ac1c71c0e380c7568e05033a07f676d8e20838f03640e380d31bfa50dcaff41c7ac3216ac18c85a703fa034cc2c81c71c7a392471b80fd0632390c72085ab0b4a09d471685af0db2169c3698e2f0ba217f43a28dec8bfb390c3978e4084071cd46f641c781a661647248e3701fa0c647218e410b56169413a8e2d0b5e00ec06785a70856071c7138e5d1c5e174455582392a0e38cc1808cbc838f10ac07e80d330b2392471b83bf0632390c72085ab0b4a09d471685af0076018406785a7009a056c11c80871c6608b471785d11b0e071c2c788211c7e15941fb41c7838e018402f87c50f7a2174101881f067217f272ec04f30a208e4a834e559c7e06447134e5381fa0f3475785d12a9d39262d385a92d8d390e216942495970efc1fa4319a80e54dcc3140fd81fa5c3c07e85a50b5259fc07e85a50b52573c18c4a818b4a16ac75a8275150d0c667218e53043a0c645408acb1c92390c10a93809c93392475a8e6b030a39fc0c694471c5d3926afa8e4902f6382a18cce4315022b2cafe815f150e0ef4acf83191d9e57f4543959f0632088c73481851cf9390e54080fd159616942d48e431caa573c0af8e1f077a05dc7454e559c8603f42d285a91cba0fb423396171c3d390e07e95c5159606d4ae380fd0b4a16a473780fd2b8a2b2c73180fd2b8a54945408e531dea3b2c7478acb02a20cd4afc8ef31d863b64033883d02ee390c72a96451d0d390eae28e4302be59ecc354e439cb2390c24c84710d3a3894a238e4c9db33a3c5658151066a3b0c033883d1db157e607e95c52a4a2a047298ef51d1e2b2c0a885a50b5200d4033883d2c2e573c76cc0fd2b8a59ec70d4ecb9d1e2b2c0a8833501fa57142d285a92b960fb404184672bfe3b0c033883d0926386c0bb817b30d53b0e01a8037006661947004e8fb0c257d46cc4e63819e5804aff808f2cf1394e7798e531c452a0607e85a50b523a3c7318a812b9e388a540c0fd1d1e398c36c86d30e962b2cc2f95c52a4a16942d483ed2b4211042338e191c3e386c70880490e6a16040708a812c12380401a986c950338640248e1f0db21b7c2858e0309ba2a04b504e8f9d1e089c11482231d864efc7544e8f9db208941108ecb277e3aca731d5f91ca72b2c07e817b02ee398c7298e8eabf357e4565985f01fa5714a9296171596036401980fd0b4a05dcad095c50b4a16a4ae583ed01061104c35986d00923664b048e54b0db019c41e967ab0d739641de8e88ac2f05ec56555f9959603f4ae2961702f657e277acef501f9585e56580fd2b8a572c04183bd02ee585ac34c73300c5619e25093e6b0cb))) (q (ReplayFast.packedGroup 6 0x1d3436b85110a5620bc2ff87c313a517fe03a8015074a5e3a2e5c9af11de382c4b545c9a7ee382c9fc4449927e24d21eac1190ea20324338866f0c8a01049ff899d142238444b981dd0ea200f401f8e0f07aa0e343ac83a521390f563a8803d007e383c852838d0a8e4e1208cc7510232115c3ae8cbd13220f542a78a2087ab257c33283d5158216842e48ab30cd6112449582412a0622f469a8a3e8893257c01d803f054e093c14089f1047e11222e4c3d5007600fc03b80790b5a382c312892b0ce20a9c7ab43d58cca1bc434982b91566382c4958671054e58dc35942b98cd6386208cc75d137500c62e488b5095a22ec3f488bd282a4fec4ad868f051626dc47186f10062005c03b845713161f0c4f5837f124a199c12085cb0b3e0774a7692bd2606224c1339395044e0f6c1ea808d20761cb4445820d0b9e17fc43f888700ce046416f81d705721dca2e5c28b136e115c4c585cb143640ea2e5c5c9116a12b44ad828b136e1f0c4f5837f124a382c556903b002e00fc02080771116083437e86050b951f0e1cc92be8b931bc4a56903b051626dc786898b1436197c2e49503124917264ad837f13d6091c224c3990f850a2e145903b0516256c347839f0e2e112445a92b1095a1d6c05482bb1139112614586f12a061d4c492865f10422ab2145c75d0ec20a2c1cf86f10ea2172422482bb048e243c65e854f14421994407490f848e1bc43a880c90caa203a224c077002e0bec9a28751007601044f889d927fe503c064854f13be112433889c507ba07fc47980ab1ef117263ae876105161d4401d803f049e0df44878cbd132224ac2a78a21134222f49d385c91c162aca2e4c03f008219ac2e48e190be2266c560490f8ec201dc00b82fb268a01d400a804127fe04d4487891915522a2c4c2952b056629ccb9689a0921f1d44064866f0ec21c5c378859f121e28344b9952b0566281c5e289b2921f1d743b0828b0d1e1c5c1ee890f27ee365c9fc490f87ba01dc00b82fb268a1bc4020952b1c360acc6cb890f124212d40ff96492abe13748904e1b8de224fe12d88ea85171bc43a8804112be25449ff80c90a9e254c32a867112860f744738d971b9624d4145893e9c3300fc02095609c2319bc33888f8955301049ff940f1551296e1598a5a9c1f046c4b94e0b87ba365a6f6c6fd0b95286e5568a1b0dfa37b2454c6f90cc622a2704c3550e8d380ea76936712e537f6497845d123137b601f80410cea1732410c03f008220826e5c3953095365e4d093f125792a8e3349396952b2a8c3af876115292a8e551876715a135e60fc940e9aeb010455b93ff15a12486492940f1241331e38b90a0856f0adc95e4cbd997a1d743b28aa2997b018c3b08ad8955719ac2e64a5b8b3e4f7250ed0911ece05e48b04a13834206648894927a01a06747e5485da2b2543488448558aba55c2410c6fd1371207e33c828090231a6c85a47c587ba02ac7c047bf829e430a3dec9df08ba27e23cac66730911dae37a943a8e970ffc2874521856a1be433285208e031ca40d982bf2ee117961a583ba8a431fd41b2445f8eba299222ec7012bbd115e15f83432df9107629594de878315a42b58a2a8017036c12e96f30f7e1ee440887952f22002c0564009877e019c411800907e90ee6023804308ae449c7ef85210e963d043b583c10cde19d49958735223a4544074912d04ba249c48d83b90b5e452c22e914681d303a4be943c18a42115c20e866b0bca0f048a58047224e1dac290841d0cd64cac88e874b1e82111c47d8a1304ba16bc89686ab22a10f0602391270ed6148420e866b265644743a58f4108ae107c35686a9078244b48a8914704ba16bc48d441d80863f7c22b841d229603ac22f441d883a45441dc87bc883b10743b5874b1e8214840218fdf008e449c11885b90b76451c88e844711f6097489680e9055d1ef63b5874b1e82249c0558a1c883b1dac3a58f41008e449c22b932b0e6a44748a883b9155e28742d7841d0782451a3b5c74b1e821484023912708ae19e433886770e6a45443b5841f083a452c1dc8a1c8ed7148433b86710cf2010c7ef84570782451c3b5914b01d612aa3b5c457008e449c29086710cee1cd48a886790e963d041dc844714391d2e02195371fbd1cd611884230bc6188a20ec41f083a452c22391468bfb0dfc0b945e5a28e10741e0452180863f7c29080eb229603947a080e9225a01f4023912708ae17f49a28211285e07442f285e3223a0a048a886b504ba0ee449345fd80863f7c290807d00fe011c89384570bfa010c2e28fde8bfb0824106932d01360332290c0431fbe011c893852108ad0ee61dc869d225914860638027004a026404d932d2f020ffa1dcc0431fbe011c89384571cee0ee434b8047224e010c7ef822d01d20abc22b86790d32452c22fc41f09550ee6b1085e52d9d0ec601980432bc508e614282988407527c0d9965482c71984abf405f80be4a5c238929280bf11e4239928e801b017c0b18599001a058c762838902c65004006416380be0edc0b141fd81fa0f3477187592bde3c020b1c00d019e584c030d60d1c62035c763405f838e003402f8061019e008c0b18e9501aa031c7154163804602d2030c1c71cf6003402e984e80bf071c006805f1c560354c0b8e9480bf071c02f96ef1d3d017e00681c701ae) (q (ReplayFast.packedGroup 6 0x5184118874c932f1b7c36d86d5300d2646009842b2759262e3258a34930b1c84c0c497f873a532a11cc0d5047125ee3338dca87ab090c1ea4073856a01ca4b9d03b1b5d25be3718de292d700dc9e54965825651f24afc6f11a31230e33188c290230274408445f890e117a4adc3b32a99254e241985c859316ac16447d58d1a1f52375c6eb294d171e1c885c6925f1be44974887832e221a4a8c40915950b2e165979c858306cc160470783661c1a1dcc0450771003e0d9800e9293057c0b0874c92871bd4b8e493f8dea557a49cd2e52a7d24d637b93f4851f0e8c147492f856a530a495c6f92985249601c953c9243356407e49198cb65dea489c2f53039243e0d9962e920f53d4bbc48f98df24372479c75f154923be3b1806291d7064c0d2910e91cf0864a33823891c7014402684bb0e42142a462c11b2d7922de028804d113312ecb6f4893a29211c48a548878096013443fc193031e3f7a417c051009620868fc900d08e247ca408c01304a65b42403c31f0dc91f160b0960f0f8a1c8429c47c582c25934b0742f983660be23dec4f528f10f1e0ac9627017e04d409d8503112d07a63378075281e169ca04957d03d2608c1e395888f1b182c9fe478380264bf23bbc0132cd91afe0a582d706791a8622396348cab00cc06e87868bff00cc06887768b9701fc03e86268b9302e4a6d832c89ab1ba437988b6899b43447dd81a720c911b601a80331e39080e0b0820288cb004cbd7977088bf10cc341847a88bb21c425687cf06d205e413344578cf2094405882808893123c2438ce4888b3e7cb9c924e88871bec2f885f30e8a1c7c60942b989aa1afc266428b8cd61844b78424f802601349eb41e98cde1a4c24d81198c121ac2064c039088e1044a3b40799ffe0a248d940779e66063478440738de6525a034c65108d5017e8198285245501060c981a5220900fe16b91a6807b00f42bf8583211d00f686f8585212100ee0bd81751e8d00c637b94d2802f017c823904908de411200ac66d0d6d004e00a8013002e2894535803108662912018c015002601a4568803d002e28944b2868f007600fc020866100e624bc1278031070a27e4930899680e700540098017144a01041ee866100d22b4401e89650d1e0904449878d1016205c95e899708ae0df44df96db13f1010600a8013002e28944b28041125e090433480768083004c00a803f008201a45688ab70cd611944cb8d7512ca00ec127803113f24afc63088cf00e501de00a806900262b446ba803d12ca1a3c44988cb00e700540098ad90e1625949b19510807b167c2d08ab705722b1a00bc015002601a4568866f0192153c65e401380d2004c00b83890aa623e200bc01300ee0e2400b892b0eca046200bc015071237f41c388eb0dee0e044798399056a4afc405880927f6210c3f4890726ce530c2f88335287e2312009c45d03d2004c2a98a10802707a400985531409004e03b81e90026154c4ff4013870e1bd4347855100261fac2a9828a80270e1c331859f04824fec4498553002601cc063803d007e01e470789730952380c0ee90a308da005a145ce0f12e60e040ee82df056a27120f4c0770482117401e803b015607a41cc828b14ae0e1c4c2970d0236202c6ff8d3514610a2e1ea838705150f560ee87832e190a2e055803d007601044bd898b0dea0f74b8e8f291f26202c1d692c902ea3d820f4c015070e07a4145838112dd0a2e3bd8381139d07a61c087bc80ef0e1c49a838911ce252422e89530ef6154c4a14069802a1d9c034896512a211741c483870aaa254c473893512921dec4a140698ec61a5c00a807300ee01a456c81e9055e20840188ab7051628941d583b7212e0f74535428b8a9e2a520f4c0150d2e2a540f4854f1449096e8598f7f02f647020f4c01503d2265c3b18ad9007a010412d892f104200c455b837f13f24afc40593fb14d6046c1ee881126cd096e00a89970cb61d8c56c8681007600fc02082952d7602ac3e78f6f1c1a3e04aac889903ba110c3508ab70be237b20f4c0150ec62b6422b837d100e26fc4fc82b1073e0e14aab892e80d307a41c3806883d31a5c039807707120aba034c76700d20e243b381198aa2244a034c45d007a00fc14a8069151625fc0ee90990236293a034c45d007601042aa8069023207744bd87c512e5046601e803b130a295c508811b01563c8a034c03d007600fc7b790990156383c5024031802a0e641bf89f880330b5c7c540158ebe005200bc03d007e01047d985af1f79005600b8a5f0062199422080170ea21d7400c801514ca295c78680c906fa1bbc4d28671139e372c48340198eba00c433280170ea201044a4897b14ca1a3c9ff80c914ae19c42cf89070482077403492bd134222f4a0a8019112501a640b88bb134100662228266802b01a400a8013003207a203ac6931b1100c600b845f002e1d4452f80c90cde281200bc28b0062046400b8751019219c4337804127fe1bc47868939135e267412d88ee802f1d84018828b02321d44064867100824ffc03a8073002e01dc03c83d50b961c8c1a584491232254c4c28a8d134222d425687c313be0b1c44585ff041a14acb5c4449823201049ff8751019219c41ea85cb0de2172422483dd06961c8c3a880c90ce219543788e0b11ce1d4c68888bb116a17c442184ad214e) (ReplayFast.packedGroup 6 0x16042254383806e00e432f8a64851b03c425541eb812205ca02cc037006a0a3202ad7c505bd00061c182630aa2000402a8ab50e261a1c02c8a8503d60f942f8851114d212d4521844f8d0e0fcc2b2885087cb29a425a85110dfa429c4de830b8ad204a49c48a1485bb03bc15741eb84c6154402a838300022ad402c8a850d0e1c4c37e82dd214e1d344de833506aa07ac4ca42dd80b22a1437e85f105ba1d2439189bd0d0e285446593a71336258a16ec6870e260cd41aa834b132a26f40f5c2b3074204a41858a1480b31bf42958721298e1d244ca8335069626f402c88c9295e290a02cc2b3006e00d43f482dd00af1be453440558706000402a8a2f00ae01642b48a290e424c240f540598a5615a4514405784c600041c18055145e1a1c38988dd00ae27f402c81eb8ebe28da02cc6fd0c225ca41f289cf0a6a2a2a02bc8dd006600dc332875f146e5bfc0f5899f11fe25141cf8241306a1d6a02ac3830002098c02a856b089e01644d694af1192295438986f100ae1a1c3898037006a1fa443b85d30be21d3419a83551282260a02cc56b00b2113e1f883f314e2016e29584de80b30d2c52a86f10d0e1c4c02b874d29ae17c44c185d310ea1de43f389b113ba0dfca81891680af00e401a85110a5629c425a935b2982134202ac2630706113c3af805511c25bfc46c84d311ad01563af82630706113c2b283f30dfa1c4c02a85f10c2222b443d885300ae26d41a587230e9214449ad8a5c80af22b443b88c907420cea02ac75f04c60e0c22786fd214e01544da875f09a6256202ac3830dfa429c3af8263089e00042b881eb0aca1c4c02a9511295e24da02ac56507e61a1c38985a100aa016c02c88cb119220d49d393b30ba6180440e88651072216402b812911da24dc12080c11a6a126423f405780ae016c27584e9096a149a269c39f135d113e22788df0ebe29ecb7f81eb13522434a5b894a889f1bf42958721298e1d24984833506961d7c01b8035136a262437982b305ba1f9495894ae8707098c343855115ae16842a78a1f0cca28f42198383104e20ac44488bd304a263c4aa838512510e0e3328a728003098c2a883830cc2134c56b86ef14d621bc42380010fe2298a000c6610aa22b5c535886f108e20b443388730dde15c4019803914c6113c2258a730c6a000226fc7212edd134e1c1826309be16d44d1866114d621bc41688171176211c43388730dde15c40198039089e112c539863500022924a63982512f1000602a805700b6016401c803519b2134c29286c510b220ec00084970be6174a4d1c6ef0cc229ac43788470fe2268c131866114d6219c9588a238d0e28562b492fa8fe300e401a94bc8b6b137c377866114d621bc41688470e2621c43f7886710e600e401a85b5297a1bbc34387f1142a07e49b28a26942b1c8c1a5803901fa222c4e689b112f206cc15f8321214e4f0419747f18696535c3f845b58e260d2c2b885b514921a1c29594c70fe31d344bc85f1136217543f889cc8b6b015402b805b00b200cc01c844f14e6336431a85110a4a1d3442c85f10002174a26fc7130aa2288c4de84df0dea29a226fc661006e00e42da886f108e137c50a8a6889bf198401c80370b6a219c958868709be156497d44df92c621c43f7886710e64ac49fd85a103fe0e7c4cd9387260217c426f874d06aa2652511c551006e29a4a6886f510ce21bc9588873108e28541a5874d0be21c8c3a4855112c622841f89429282e2a1250ac039006a144429584d1096a2a121c1c5510706153c51144df87e200dc01a86f70566209416e84df066a2a1429596ca8707153c1c1494185660b721c1c9410cbe29ac40b88bb1406540c4af895711ee270c1c18970936300dc01a97e292bb197c53588171176236a4aac24112b9247e1c089e484c7098c562891f0aa22a3a48fc263158a247c2a98a14923f25543d4891e92ab00cc01c882b08961214519491f84c62b140198037007200d40c18389123e4ba44218a8d25861f34416844b0b020ae452c47d1806e00e437b85b48ed3551c95e428d90861fa4bbf86cd05bd098e1318761151d098e5198a5f157619643b48abf12aa098c54a891e84c703043418241052a098c3e387d129fa0a341ce839703f226c444589e4952b2554457837f13c922be019803502da22bc3824a73806600e4ba94a5f94e6297a546c24112a907ae153828b0c2207ac35c88b314362a2e1ae874c94e7197c3338665154e247c50a875d30722afa52fca73117a22d49fd92b114d62a9c52f875d157d297e51996ff14bd29ce3a986f114b129ae01b803914cb1bbc2da4263806600dc1314a5fa95e26c252bc02d07fd004e009953481ff004c07f49e38026278a527c01327a927be00989ee938f004c4e34a458026347a4e5c013139528fe0099378946b004c9d746bb80261aea518c0132ed1289600997d89443004cb9a4a1b80264f82508c013279d283600996d8940f004cb694a058026561a4ffc01325f127e6009958093e3004cabc48b9802622e24f5c0132835277e0099420869b004c1a649d98026405a459c0131165274e0098f36939f004c9dc49c580264dea4dfc01326e926ee00992aa936f004c98a402f802600ba043c013010d26ce36e8748935f07fc4d240098812002231ec63d073e0e6463e49a5aa5e4ddc19d499d8422)))) (q (q (ReplayFast.packedGroup 6 0x23741d494272d2e1d3246ed207236e48ec91990ab203a088c2d784150292010ca9048d981060214215812504221d341d492372466132485547cd8aa615441c383890f9a4dbcbd483ef0e9a1094416c3b30d711f363e683b32dea1d34016975e8f9b1ae421283e7095200b403e81ee89a30e042f989e500aa0e2437d88d92dfe0a2c308937f03aa0f346398b1d174609040ff88dd19e2154c66880ab258613443e688cb105a4c042bc844a91bb500c67089a519dd23661c085f313ca0e1c1c48687181a2c746798ba311b2154c66848d9ae3210cc67048d798e20acc60447c396fa07fc5fa405587020e1c2f983890df60e3c02a94df0e460d2c8538e152dfe10bc2f885c9009a404c4e389cf077603d400a8647267e0e6c09b85d9188a0ac43e183a317451f0e46b87c307462b8a46bc3a316f91f0e1d1847d91522e9a02ac39b07020e1c1c483a1161a2fd463986f90236113c2a98c710ef631dc145937f03aa0f3497488430fd20152227c38118e60e1c5fa8389161a184463b877b0aa631c216dc5f11185092639185c880230b6c1248b2306e200445af824916460b6c48e844f16de1d7c3ae8b6b16da0e945768b130e2e12cc5ac8b4109a62da4a07847d00e912ce25d856d13e21532227c24907022c8a008c76116de092459182db074a2c4c3b28b6d002212ca124c24916be113c259c76716d5113e1248b5f089e1d945b6444f84922d7c2b1876116de0e1c2f98b0316d20ad4389816d1b062bb2124c8d7123a12cc3ae8b6d04960b6c1c7824916260d2c576868f089e06cc58187c318c2233c54e8b592a5614ac2b681310e9a167430e8a1a889f2d34391834b2ace429c3a48b690be214442958b59096a113c5a0424985b60e3c12444b396d612cc46392c105b60e3c3af8b6f2e260e1c58144b38d020b6c1c7876316da2a745ac852b09661d8c5b6868125f61d7c58994df16dd0b6e46e8b2307360b6c1c38b032e2620343d5816d0aa22d34a328b5e85b7237446c82db071a5014190d609064123665b688d916da1c2c46e8b23070e2c0c15a95bd1681237616d891d11ba2db41c08b6f0ec21d7c5af8b6b11160d2c1258df3077608b415689d92d721d3410686a50d56094c6f3854b0ca523761c088d98eba2dba190c321265621ea16dcb1305b62db40f6875d16460e045b742db85b62dac3b3875f16be235e2a88b6e896715ac5a042db962624740088b6f0ec22d7c12583a105b5092e0e081bf0496271c299859b0d750b6e589891d05b60eec15582ad15da27640f2859d2d721d342ac8b690be2526a16dcb1300222dbc5a686f1066a0d5458182b302364bcc332854f1669092e0e081bf13f2271c251958283cb1294251878303ca1d32124cb4d057600445b78717123a1bc4124855916ca4bd45ac84b3298e153c4f88b03166a15340b5852084931c5c12488c70fa22bb2124c6f105765ff2008c717122e246c2f9838716d22c0c1c085a10d0e2c8c1ca855116be2d3408d85630df21d6c15987171192231c3f4889f25820b6c16f84b709724d8419b824904960042457c0cd0196009403e9344911f06cc1a28746880b16a42028edc90f70afc1a282f890cb1cc49a14859846e08f417c43c588520f141f548518066036c9c9479b828e103426e879a903b169437e86e4902f19644af47f1a5821c123f3c1612cdd1f461cc950e8f8f1c7c30286fd0e8d1e9e20f96d48e23305459394ed1a2517ce33685f28c6b1d846de460187020e1c60a45f38e3e181ca0483b3284d16d634392ce8b6720fc3f286f9023624bca9d84ce8acb054cb1645278d2619b43294207840e182cbdd44e9939e1ada271c5e12615137e055882b282a1c4422544d18cd2505441580ab25cd10de21b83ca87cb02ec05e8383804653ba02cc033006e00e401a8f1f08ce427a02bc26300020f9401b803500ae0dfc1be838315422654496805909be26f415984d1156a1f4437b84e289bf00e40198037006a0d2c39182c711160e94ace832d25de3c7c84f84670aad134649684d10ece2b3a268c033006e00d4b7f8713137a1a1c4b18241073e099c3e387cd25621eac3ad857d0305016631586630cba2ad456796ff0e2626f45348a4312c61be402c855f073e148a1c1c3830cce1d844884383870625f4379895711760164526438387061eb446089570ea61bc44bc4383806600d4447405787ca137c274838500ae0e0c4b686f309a2255c45d80591399134632f865913ba13444f4438387ca13a41c2805702da0e0a268d83708b64ffa1c1c033006a06043d487a70f461eb49fd87e9095a23041c184d11306159429392b50d8225a43a996ff0cb226222b2c2471265015e0198037006a27dc4ca82b502da06043d387e900ae0b7a293c033006a16ca274c3e509d227dc457896289d313a42938667006600dc1339415117a540c3b08a4c8a4f090c120893c89d323c445788e489bf0f942ab44d18de626c21f2c389070e0e042a983e5006e29345018905139a090c96187cd105a4e6451343e5871200dc01c83e5138625b447886f900b24ba21f2c389006e00e401a84d10df20ad402c82df0fda211c15c88290f4e00cc01c80350306137c48883e511ed137e01a80330f4e060c01b803925d2160c50544d1806600dc01c803512e223a44be92e90486210c96182b90f9a1eac416818307cb) (q (ReplayFast.packedGroup 6 0x175e1c482e5070e1344a6f8af50be62c1438d85511602029402a86fb0e9a1d242f8872115fe1a1c2ad875b11964fec9b38afc85cb1344052859f011a01541c486fb056a1bdc15b882705ca175c1d4874d0e9217c4384936710ce12b43d992bf096a2ba22ebc2e5014a209c1ee8055011a134415b85510aa616b42f983890bae1d342f8861b2a860d8c201927d0afe49ec5b08b5707e62cfa2ebc0a5104e0f7402a808d09a20adc2a885530b5a0e241da87cd0be2550c2eb836323b249f42c089148f9b02942d6838707120d6c0fb83b3076a134402a872d0be6015c34b88d90f9a011c94091d924fa490c90c822308360544aeb45d7814a16b41c3838906b607dc1d983b506ba209c1ee8055011a134415b85530e5a17cc02b86970be2550c4e383630bae476493e92432432033c20b8151043e4fb2172c0a5104e0f7407e855300aa023426882b70b5a1cb42f980570d2e0e2437d87212ee21d143a492c705ca17c41da83a90766476493e921906c6175c921815103b65772413c055011a029426882b70aa217cc1c48b4b169e1e962b185b50caf1a2446342b7856a0af4b8685f1101620243a693fb0fd20cd415b44d18aa60294046805507121e942f8861d0c361ce441380cf0cae0af443488fd13b21342434c7a50be2029402a808d0cae0af42f9838910e6222440546578f4a17c42f9838700aa029432b808c904f1e9405283870be217cc02a808d10d2195e46f88270cad238633184332ee63e345c2465791be023412187a50be2154c02a83870be6306c6128657101631849d388cf115a307c2958c210abe16d232bc08d00aa195a413c2430a22209c61689430ed6202cbe148278866209c62093672a8e2a8a413c4330cc6090cbb68867104e4d9c9cc873691bf1e942f88389070e02942a9859f011a2be457d866115fa4d9c43397f515bd21a6439880d0f5620243f48843101621a443a83890be6015404680a50aa61e942f885d7057a0ad4288872d00ae222459b8ae5165e266c08d82b9306624bc1ed81db255e23760b6817c91134fec3309367167a2b9c5a78433048e5dca439c0552e260232434c055011a1a2696097128baf0af402480471202248c47d86890bae21d4434936712111f0e2b195ae8f4b154c3d280a50b5a0e1c1c482ab03ee5ce41d583b700aa5ea4a4f87c3235642740bd8f708f9f1654bef47a5871217cc1c38055014a154c3d294270e421ae42ca92e511c91e962d697a9293e1cb402b869706b60d2cb4283b507520ecc0fb86b928c25bdc2ca88e5019e03ac46e87a50f871f3c3e191e30b5e47623e7d0d30b5e43223e1c7c30b5e3db23e1c17b1f391e96023921f235642749089219202a10541138149050a515200cc0191ee11dce8e791ab05ae422a1b1c6f7056a19849b383dd10ce5524256863b06c513462a980a50b3e023402a85f307121bec26882b5057a1bdc47e8b37010e14c45978b31096a1c643d985b289a3154c04683870be60e246108af9184a25d40438531183e1c6434384b98ab64bb225bc47d0b061614943447da3be15fc8ee444fa46e160c8db4435805600b416842d582f63e42133c14b02a6439212fc185230d075e87e818d1fed0726346875b067616d438b8caa830747848a0818523210296052861111c20a2a052c0a50306154c69b41838be601540468389002202941c38dab187e1684343970d10165fc46b440a5811a0e240088055070e17cc2a880a518ba37642a9970d1aaa202c41593991b0d02962f9838700aa02341c480110aa21cb402b80a50aa65f840088c230d0e1684bf88c32814b1a1c38985a1056a5c3437c811b101620244068c61274e1fa444f87ab119e339c16f81d7096e12e42da81c90afa157ca678183014a10d412f41c98aa621246a6408d870e1f0c3088381011a3044268811b071200442f989e500aa07242a88d06839306ec2b185b5118e1e94a67855319ad02363e185f109a20e042f989e500aa0e1c0468551181e158c2da88cb27f64d9c2a98c08811b237c3e1861107120e1caa285f109a20e042f989e50e5a015c22794df0a22023408d855316364d9c1ee886f108e0ae2046c6870e261bd42f885a10e5a53b433181dd10ce21bc4388873108e1f3c67388a303f20b5436684b7097224d4461847d289a052c12081c9067e222413387fb011a1dca16ac51106961c8c3d984cf05620b54195832f1d524f0246fc3810be62794343871b0f8617c426880550712237c08d85510aa62c8458d936707ba219c43792b1108e1d6c2ba82b891bf0acc3e185f1115213423e1c66d0df6429c26883810be6279402a838707121f3496988e111be1f0c47888ed2b7e0ea447b81dd161a07fc57148ed870217cc4f286fb214e19b426887cd25a6238446f88f1070e1f0c2a9855100aa509c3a68721293e4b9447283ab11da23de08d909c91db23b42d790d491e331dc0ff8ba691db434c16b926891d316bc20a952091cb5f7c35c48e18cda1bec3e692d30aa20e1c1c48a7703ee021403e808106b627e429c8721284d237e33686fb09a21f349698553214e015439685f300ae0e0434b838911b25ce41d983b707564c1c9159207236e48ec7bb9233045203640a785af082a2784a9048d98f9a1bec2a98551214e015439685f300ae0e1c34b86b911b212a403e807b019e03ac07a8211024a) (ReplayFast.packedGroup 6 0x161e3b38b51188632846d682e5872a0f52052c0a507020b9402a836999ee0d9e2a8866085cb161c12182e5015619a41c3838102da197495687a90f4620ac25692d906d20ad41b3465d85ca161c052838700aa154461e8da5056a2f341cb955689bf1a7c26f4587814a01541c485870aa22d2a2c3c76716a1112e0b681bb1a1911263b38c3c85cb15441728553014a02341c08cd1072e2eca222c04d009e02e221ac3990d110b9605283870aa63072052c3870702154c22482e5014a302460d88f116fd029617284490aa60294390838700aa0e2437d8435258e161c2b884a70cba123c05583dd08961114414869b307519762b884a707ba03f43008c370156090c24287d31f3e19f405d8757012910d622482e50ae2154c0528721070e0e0402a83890df6169433994492efa12ecbb8843529be0b2428897372f1a009c21e83cd120e02ec2a684a70ab21bfc61b84850cb91bfe247865d8156112c7a78f2b105605d4430458788920b941c380550ece317a172c44905ca0ad4052824302360ada172c11b0892161c052838100aa1974224855305c919763bd87671a25161e22485710aa61c841c3838100aa0e2437d85a50ce65124bbe84bb2ee210d4a6f82c90a2223d4b9b978d004e5d641e68a250572156427a871b094e210c834907b10be06142c344498aa602943908387070201541c486fb0cba154466a8c0f1a16354c055811b0b4a19cca24977d09765dc421a82c92e6e009c05d8449266d19762a8865c8d071f9433fc4ad0dfd19761c388ff0aa6308405288fd0cba090c02a867f18a6167c1ee8c2118625f4434192e28cff12ec1c388ff130223f42a980a50e420e041c486fb0ce6512432b881d18aa10d433f82c92e6e1c4c013843d2eb226ec2ac92ec91ff046c15a80a50486154c0b686ff101a1eac0c080ab0736023247ec553014a0e1c02a8c572bce353a47bc2b318e913461f892de898b013c118808686cf302c1b38b80883b60f43a442b7837605b4af486fe814b154c26282b711ee046c20e838909a20044390838700aa1bec96380a507ba03f4bbe88fd16c62c441ca90c9075642d434d869f06c523f615b872109a21bec96388f7014a046c1c4801107ba0e1c07e977d098a107402a88fd162a0e541c386fb07ba03f4bbe90c907520eb4a13908d0be216141b148fd87ba123c25390d6898b0adc1c08389164201543b38b26856f10741c484d1002223dc39083810df61554a01852b258e17c43a48335075260f415b8b0d16360acc9b3935312550ade08d859f0df20ad449787eb0fca4fec9b38b0f056e1c5c86790c9098a1eca20ec8f70df60e242688011083a429c2f888fd108a4fec9b388fe91fb23dc08d838909a2004420e94df0a2223f447fc553014923f61ee82b891f7154c58d44d1870201541c484d1164e15443b38b2089a3154c47b84d10aa20296052808c89a3195c33987212892169447b8387070201541c486fb0aa212ecbb8843529be0b24288978d2e6e0f340108027120e28942ac811b0572211441f882b256213443b38b71073616d2268cb6312322cfa21ac4352e6e0f9c26848f7870e0e2447b8551160123de1c3838907022bdc56f8afb11e31584476c1bb2a3923963b38c0e91c31d9c58848df8ece2d2a46cc767160122260fb954506b61d32439c1cf03e91da6a6e83dd0ed121a60608836904f16142c192a28f9b354c67842b7856e2c3a39bc07f010a0aba38dc44929f6342a224c44919aa122466746cb8d961a7c34d919e8d9745e434c917e8d130e545c946858d36496a330c76719e117ae1d083a316f5175e01c803700663dca2e3d2a907320e545ca445d87422e321c8c1dd180a53b422e88c2814b02941c4839715c90ade1c88ae4811b02344638689011a232442182b70d9a1b04159838118e2537c28892d719a102961c480a4856f0e24052808d11921fa442188cb27f61bec15b94df214e0e0428885f129da335c33985c719a10ade2f5891f0702023446582b7269e31c434285d6856f015415b45eb8bd6195e38f86fb0ce61f1c302834b1b7d17ae2f5838119ad17ae38f808d25621bec1c543098e2e0c222ebc381173d171e08d983329e60ae2268c1cf0b990e2e331945a811b0e2c694808d00aa353c1c08cd504865c345da880b052a4d3ca49438b871601543b38d2c8717023402a82e50df61b2c346855f0ece1d6c2da8d470e2e0e2c64488d3214e52142f882bd1aad0b9602a8767056f0e0466d408d87122ccc04680a587022c6a046c2b507122cb41c48ae5113a20343d8816d03765d5a02ac3890be60e1c02a808d014a154c26894df0aa20b942e382b7166e2ccc2eb85b50abe2cb22ebc5f305ca154c1c48055011a13441c394df0aa2195c2e3caf9184a2fdc61096db258a16d42af8c1a85cb02342eb824305ca154426894df014a01541c385f30df6171c3a687490e4217ac60096db1016250c62045eb8be20e1c38d85b50bd62ffc2ad8bfc8bd717c41c396db10164fec9b387370be21c6c2b185b48b8f175c17280a50cc2154426894df0b3e023402a83870be60cd43e685eb0486171c5fc855f29c9171e12185c72db62e04bd2880a8bd717ac5ff47cd84863004b6d8c3511c2202a38dc3871196231c9fd92c126ce5b6c5fd45d785ca1344a6f808d070e17cc1c48b0515ea175c19a85c715bd))) (q (ReplayFast.packedGroup 6 0x3f0202ac55100aa09941b486f9023602943b38553096a0d9c046838107121f343e389e507165d8415882e50dfd0e2e1b383810712154c02a876719aa2c843e496bb174902961c08367014a212c02a43678aa20da415a82650df2015404683890df61a041b384b50e2a1d9c1c583d50f66227c46483910b650f562cf85a100221f1c5b043918e462854588438b80aa1a040f1836786d2099408d80a507120e2c1b385531c2e396a1c5c055014a0e24367436986ce02941c383690aa231221b4c0550d020d9c2a8838707020e2458081e3181d0d9e3b3805485b75c4c9628a9c84cb01541c0836700aa0e2432b8055014a099434081e38e2a15a49764055811a02941c3805507121bec0f182db06d232846cd8c4316a21c8c85387150be20e2c6d687c71b661a1c2a884b91b490e2e12182b50cc60e421b4c2db03c602941c380550df60da46018c4d29be429c25a85110be20e2c3b58553184d0e2e1c3805518be01541c3808d0f8e319434380a5189a1c541c48b070aa212e462b436985b6078c04680a500aa0e2437d82b50df20da41c58b1516b600443918715096a1f1c2d9973d16e10e2e02a83690df20b6c15a81e3011a02941c58cad197e1c5425a87c7198a15442d08cb7120222321c5c2db04861bec02a836902360ad405283870712537c39190a7293e0e2c25a867f0b650e2e2178dc90aa615446a389390a724b946e080ab02ca02f479585851e390da616d82b503c6029402a83890df60e2c85385f106d10e2e2d6855328dd0da608d859f0df2230c5ad84b50e2a209444693fb108e4d9c47c8b390aaa2d8a16dc1e3011a02941c3838100aa0e2437d8cf718f618046808b27214e17c416d87c71a261c443bd886f19b6211c2aa88f91a150b6e37d90a729be10bc288805507020294680871519ee12d430086f902360e2459389e50b420b6c15882e51a26569c3bd85390aaa336a172c6fb214e17c4a6f85110e4602342d284cf108a4e9c45181f9065e4f04a9842db8df21e720f1c08d014a0e1c1c0805507121beca4481e319ee18046808b270e2e046c37c84b505b627942d087b30fca20fcc1981d503ba344c33997650b990b6e38f87c7284e0b6c68941e3870e015404680a50712078c6218b07189a0e5412196db096a318446782e518ca1f1ca758c5f0b3e331a172c5b50ab6154462b41e387020e1c02a9489011a02941c486fb03c60b945ad863902360e544048c6110861fa4467983303aa07746e486730f8e17346e783cd0b6a0ae42ba85511b810b9638e838900aa02940468381070e52240f184b50df20e54bd688c705ca288c2a8887c85cb1c7437c84b50e3e1f1ca1385f105ca00442cf87b30aa6219c9b38b3885cb12d437d96db095a16ca0f1c6fb16a25b6c63084ad119e078c6d9871f0f8e0e2c6d641e39446366a046c0a5070e01541c4833506960da404683d505760b9426f8b07189a0e5438b82432db612d4405880918c250549ef88cf0aa2154c1848c57184e144c2ad92c3127e1f442da81e285cb0da41c48055070e029419a834b011a0f546cd8b512db60e5463088cf0aa20b946d2887d0ab616d226fc92f0fca12b426f8639adb62d6a26fc6f9057612d438e863887ab32846568c03125e1fb442388f9284502361b4834b066a02941c4808d07aa137c341855111c11a0e34185510d9f1d9c5ab4683856a1be425a871d0c721f944974639895a1ecc31c936089bf0f541c383890aa22362224c4b50e3a528a1eac369048602341a58335070e0f54224892f056a1a0a224c5510ece2ffa1eac369011a0cd405283870d021d9cb6d880918c21fa4467892f0aa22854624408d86d20d2c04683950aa21d9c64e42658ece15446ca408d8d9e0da43ab83870df615442a9808d0892090cb8683d510165054132876709be3682367c3890caf154446f4443a0ee45640bd8f4a85cb0e1c1c480a506961d5c221836900aa15442a982e50119110e37d865686d30e0402a844306d1195e30292df28824b4a221c3870702015447f88d70882110c1a58335014a0e1c1c080550df21fac6898c7b1a02522432b8717096a24ac36789e48fd702941c087eb1097154447d47eb888660f41d983a906960cd41c087eb0aa2212a46bc05507020e1c052834b11ca110c19a88d718f63404a448cdb125615543f68d0b1203211c47c48d7814a0e0446b8cd30aaa23ee3b38cfc91af60f41d983a906960cd41c383810fd6235c2aa884b8ece1bfa3f5c715096a046c37c892b0fca212c3d987670b42393c72589e50eb21a7ca3d8e5f1cae162c6834443869602941c3838100aa0e2422187eb11cb302460a855511c91fae1c4805507020e1c05283350696110c1ad85ad03ee1bd42cf983d07661fac63d8d0129121c5c25a97f28fd71bd408d88fb03ba4264170869b28321faa221c901163e2c9c5868af7096a1c54159844292031dec47fcc150ece154460744438dea167c49f87b30a22219c221936691fb5c9407c408d870e023460e48f7a01246e414291c690c33e44223927490bf461c83f82d722d920a601481208fa71c5c389871519551c6e8cd858522c11bfe15a88f68d1305e40bb908a8cd3066c88946618cc2474c2bf91d08cc316142c192728cbb197479580e11e39197606e80d9211d161e7978f9105ae3dd2172c587169630f464e82e51b41) (q (ReplayFast.packedGroup 6 0x2412488c679049a0a0242ec85d12212ad6709942f05012a16110920292132a1455a818712112ad67f981851fb52ace53990f91fe62ab60d2918c94e72ab45398fda955b067c0cc913c94f7403c8b28199222925c649686cb030a25c44a1c69f128525c649689710d3629ea49fd3110e21235e49f869b11ad2a8634d914c8a7f01c4036853e91cb0eac388489f91ca1a6c44f4a8d816e09fc04a4a8b87664da24d4c1b305da1d1a23ac4751352061c0c28fd6921b02945508a8b151a2432554c9df07192a9e13b973894f729ec3654aa58d2e169c2d292e112a52a8e02a855695431a7c0524a95a05a1a6c82a4a8f8d3e409a546c187030a1a7c7ed4a8b8d3e2a12052c0a51516061c0c28fd095173ffc0cc9104950b443c804819922bd29ee0c2914c8d3b239434e889e94ef57cc72c4a718d9624b453881750d36438a539c19b207d183e307808692a756d44a9869b1d8d29c68bc90b702ea471a496d1fb12590b9e173948294d74774887819b22bd297e7cb817b219924d601489349203240452f8fe080d31914034443b88760282524d23d22520c049114a3d947a29ac840403b949200ec0bb8f2294d705ec7aa4a6982ea05ec7a74a6584aa00ba531c40b13c65a740c69044920f01144834427884e5b8252fc19120b109e6042827894bb0b0c17c4a59809201148864a5580fe01ec29e4279810214f2135c27904d5059e0b3835e949300ec8394a439e9205ec83a4925844a249251ec17502ee3cc251bd4131c0e5e1c70081751c0928d692d902d034e44aa4eec14f2681050e0a189dc946742547b5817922c928be210840284fb09bc13e4a2982f23d92513c0f92cad288e12195f080bf017c91e4a1f859e00ba50ac6432f05284e8c69289034240fa244c48900c5103e20a840f251d282e4fb908e807f421c01f91be940747e4804847923dd27f685b923f05ae484a2fcc773152206ac86d8ffa8bef17dc2fc8dee93ef474416b91ac93e301240238043203d273601a803900663ca24c1d5a30186260a005c00b1e15036606c89cc93d3063c0c6903e920f012448349e3881610448a149e1844a087c84d49dd92aa41740a2908893ab27540c48185225127568ba818f21dd036606f80d8939b036407180db1ec9270e01a803700663c7a4dec18f21a126d6bcb8e91002126c682e908b034a3ec24d7c9af24c644f41809234935f26bc89a82fd224926be17f830724591dae17f830723691c463b58710927b24f480449ad8b52502a4bcc04512f126a67f7818d21e925f60ca8fc891d73f6c475913c926701144be485d81be24ca388c85d0e223f8c0d290ea934b0bf48814911922224ca4d1c185031e06448c8499fa272062c87841438292050a4cac21f044a46a2488c0e31221263e4c792530812495a4c7c415081e49324c4c87303ea260e2d586e492fb0124023912292f3011c0218fce92d301144b44975809e08b40434971a38e45e40c2912a92db25b48ba81a521dd25b60cf81992251252e2c2858324b1209e2be8826922b252c48a496980863f2a470c22911c11efe1c887be92c743ec0c7918e91e71d9c47949599e9e3e5c0cf8f1492ab052c0a48141220d252e4a58187030a3eb24a5d05d03323ec23b5c7110ed6064c0c78fc8928b05340a08f3e81a3034406e902c92871a648974941a05a1a64818493f9f121a647c140d9927e03640708f82927f3d6c06e91c6924f249c7ff80d11eb5034e0698941127d24e649c90089283037406b8f0a927f3d94068900881a7036407080d31e29223e391888e927b443c0d391f8927323ac8ee4937831a06448174143829e050c831493583e20be2072c04b01ca021a499d5292a4e40b2496d1c70d324732472d0bd0d3242da46fc8e511be3eb2494cfff220a069c8e5492781b2034c788491f923e1d8c56e49238fa61d6a48fc6972075247616182c5141a28841e5491ba11e41ec0c38fc0922f516407c48f9829223e248acfaf20de063482d491181aa4022486cff31213063487c490780863f62482c0d501b63c2a480c195031a454247fc195031a41b247dc18d1e8123e60a68141222123be0a1815120d523960c6819320c902267e380891e61238620d961091bf063c7dd48d985060a1c7da48d78d3e3e92451c76711dd227e34f90e2911b1bf4969484b8ece369a422c6410c9a11aa41fc04700863ff2412c825107e089c10c9230907f2094910821d2481209610d8229044a48a2403c2292bd91fde11096908fdb12d4185c71506151fae167896e8f9b0e8c1d08b8e891f27546d2448996ea123c2448d2e8f931c9428547b38d3643fa3cec69b1ff11dae8799159031a3fb2388c711033e06240cd8fca8e2321740c381851fa91b3e277880686cf1a441b3818503163f7a348c69106ce249a348cfe321d6069c8b1400b9ffe3fec8078ffd00164012341cf111f6e05e47f4467f9efa42c40bc91728ce73c547e081791fe5137e0ff856707e6137a32bc61f08464cf4ac946398dfa28d20f2c1e509461294459878305560eea300c1b30b4e1c9ca9c45b383665f2226fc0c10d224e7466487f70c76607a25cc04b13c50f560e681ee872305340a8815321110e2e2e096d72c8103de07b86af085a12aa1b4c1650a710d9e0c38a1285cb020490a4265856a046c12382b6814b3fa48aa818d21dd0236834908f031a) (ReplayFast.packedGroup 6 0x3e0c0bc90b68bf75d4434f843ba31a3e5c0bc90cc811300240728165277a1c8457a9805011213d4b748b6b075a10ec34f85cd92da2d0221dc67314e62ab487c406980d651b403483cb0cf210ec50f45b3923a234a072c0e5114513b67e582852205118621f8a2481cb2a8c004873d0e8614c4390842f0d2e13b407284610b9a188c2fd854701be027c2ed85b28bf70f84004842f0a62039427686970b9a188c2e784b90e422bd422d83d90e86135c23a80a503ae13c448a814300ee1f64a0e819922ba3d0c8ab8409077e08942ff881907ed17360728697079d16ce2e6889886cf0a5c7f8818d21ed0a5e0c381851fb1075e1b3869103ae06444be40e580121cf42988721085e17ec14b83e1001210bc2fd85310b66039448645b38bf61c84004873d15ea14c421785b28bf71c84004873d15ea08dc2fd84ef0d9e037cb1294cd08ae21ec3c2c55307191b3e1f085fb80121c8439e85fb0d9e54dc48646cf8122037a2fdc0090e421cf457a85fb0a8e037c2fec097124e1a7c04645fb8e422bd453444ed80121cf43a185310e4213b42e6c6cf077513b633a80090e7a1c84276854701be009c04f966126a913b602a8697001217ec30c86750e7a116c2e684550c0a1c84c0284ed0d2a09f203bc17500ed0a5e06f8091052d17ee00486190e7a14c4390842f09762bd42d980e5164624322d9c29714d113b627683f5aee216cca4143e189ea13bc02a97f8852f037c04b8a2681bf0bdc77081728013037c34b800925a1037e14b83e116d60024b298b69020e037cb5643e1852e0024b0496532dca2b1a198c1790d950a5e14b80092ca65b942a38b68852f002434289432ca65b940c8892c81bf02442fe40098a620024b7480090112037c27a8685052e25041d681ab24961a6492242978d361a7c54a81ab075a4a2a06fc9430012022405680df1282151c0cc86ca81bf002404480ad0d361a7c2a38928815b250c34280ad146a1a6457240ad8d3e2b8a044c5311101002629887210a5e135c3ce84f509f2022455189a90d2e24b41ec846d0882116c99180ad120a037c8e69087239647148e18fff077e11e41fa9639103620541f081170bf6002206fc7b30d3647d48f6900f1596254440d88130f261e64bd982952a9502b606f892c81132a8c34b852f126e0f643ce84f909ea1c844d484d70882118422d888d139a02244c780ad01be24144c2874703662a843c2829724be06548184297852e0cc23c2c149029e42c2198c0490f0a019c40a882306612a86928819520510a5e1118229104a4cec90740df8d2e2c1a056d255032a2c1c8154089939a13e427a85310a5e1a5c26b869b15422b145838b6f015a0224056817b0ad643a2044c0df12a2002440d82970f260222056cfab032a3c6a044c0ad02f602225b7d29d032a412a562c149029e26148634aa1a54206545839050801301240044331877e0cc41fb49378f3a13d439089a90d0a2da40ca8197158a54dca508a8f15291e7634b879d154224dc4964aa18f3a1a5c55089378a8e2c1c49b4aa18f3a250c0c885470d091e7634b879d125a2a8434d8b6e95432c1c53d47b38d363daa3cec69716d22dbc3d98185031a2c1c3ce47b38d2e2dbc3d981870d362a825b7cb0701492a865838fe0935326a4a4f494392862a825b6cd85051e2f925b5c0ed2dc92da649686cb12e2062c27a868496c32c1c1ec843b094d2d7e518832c8d9f225c36781348f7f05243df436782d60d9a3f5c2c70fd51fde0a587f6880b169c20240578e5a015a2ffc0430bfd1afe11086be8473086411c4375821a0dd2207c419081d2d660ae947e91df0524477438b846e0e2a293c5a70a4d257636d8202814f257405348e7808e239a5abc7252df1032606e80c8969f1bcc9794b4da14a09747974b41a04e3f440cd8fe8967f1d9c3af8da8966f0dc41dd4b1d963a527a59ac76730992cc638083a680835f040208fd1031e3ffa596c3a3073611724c2c7410a622614189981a96471b9417b8374963f55a4c0d4a0d810e283442c4a71963e492204ac09514e12c7ea5491c0963b0e147684b1b8ece1d7c5f24b15a37e052c84344bdac16568425e850e9627521cb38850e962310ac586c0f5095d25964b28062960f03ac8a24b05850a3dda581c42f0e7214f2538ca71261d1a169ab8685254d26564ca91a7044246fa57fc27b262601f40f84afdab3a520c1954ad181f22b4257dc37f08ee0dea1bcc379074d287e506838d1bce287a436c03510d92be62178af7ab26187a57ac1612c992bb6217934895d30dfcb564ae7a3ae0b5c84a4ae58d3e4d5c4a081a7225d2b8e0d38a9495bf009c1f54ad985020e32565d201201e11e48fa4937924e1a6c480c9012eb91ece3d990ee925341548a68199233d034606d80d080ef05ec03b4927926e24a2482c905124d24de49b97432259290e521817702ea3c92534ca290d3e00ea514ca2920f629a48af4a29945229a40bb8f2a945328a4847408d811a24f40bd8aca95a3574404343d587aa194a565cf3d031a3c52563cac512592a86550912a958b235c0bd889e95830dfc1c2945c81af037407180d71e212afe166802e89bf0e7426f437581220dd40b94a5f94be477255dc71107562432538c67904e2194a01dc03b28211a7649686cb14e205d434e49eb8da61b8436f89ea956f613c732490581be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d4466877f1b190ac61778c6884cb1d1ca668b1f07521c42034c0730e7a18c43a181bd0c2217c4337940906fe0df4390820300aa14c428884bb08725dc4a6682b106da15341dd855909e25ba4b7280ed01ce01a41e6826516162bcc4628b4684cb09941b58d8b17d252dc661436b8dea5ddc433886f10e24ac442387ef0b6a133c2f5426598d222a46f74073954606f40398265070a19bca04836b169633c45e697051b46359c12183990e261c043668c9c86d71d840de872100e609940d983550e8e18441c2866f281201545aa8cfb1ae236dc6d882430e26198c3808bd3194a10d436642658cde50241328761187a33c46d182d1897a359a132c66f281201546d48c4719f635c46db82b50abe1c4c3d68bd281bf4b143e8407384ca06f4390807303660d543a386110be20e14378866f28121c043b085c701be1cdc3ca836b0f2a1e8c40740df93ca2c8463a8ba52ada540a039c265037a19bca0487210a6214bc06f86b9094201cc3a0835b06961e0cb2c801f05a25dc2039c7210e8e1bf4b7283bb071e1d843cc807317822f7c25e8b8280e71bc40398c530cbe257a039c2b500e65ff432f88c71afe37642b585b48f3327946728d070ad6236c9a885b481bf01541c68265037a1c8410185310e7a1e64026804b003601acb7280df0ec21df64c082ef82362452132c1bd0cde5024390820300aa14c417783850efa1e6435c84a100aa0e14b7294370f66099462d8d0f1bca12f46c247b3975e2e2c5e484bd17d909963d9826511e230ea3d9cced183206ecbdb47ad87321f44962889c8efb291c4cc8ac911ea12f615a87132b790bbe0de866f281201541c684bd16562dcc5b38b470e26157c3808af31632091c17787d0897b06f43908055071a06cc1aa87470c2217c433794090efa1c0425e8d171bde330c5f497fb2db512f633784a10d6e19f432487210e8e18442f880550a62144433186f530360e9c1dd946d079a12f42d8855910ce21bc958884709961b143ad827584ea4f4a3bec531138e22dc5238ac911ea156438997bc8d9b07fc3be96da899f046c0ee84cf0d9a60ca3d1c65f00211e7601298088f3319c430889c7094202ccb9187fd0c961b3eb1482808c631c84b5b84ef296106f65518721001214440de837d06fe080c0ed876118ae36945b186f31342046c45d88430fd20ae426783cd0d9a60cc0ea87992a0117a61a5969888af0acc49541db86fe0df402a8721001237a46368dbb16ee046c0ed83ad076a507c5b5856307b60e8466596b715fa13d45a690ba87b714ec86841db80aa36ec08d8de90376158c29d9092837b00240de838503b6538ca738761072b25dc5b141db837a0e1402a80091a422ddc9668c61119e1c04c008cca837b00240de81db29ce06d4a7194c9023605b40be41db837a0024a738009037a532400481bd29c60ad40ed83bb066a0d2c3b08cb7023624ac1ca8b4f0fca18c4b8441db87520e3c00481bd29c61c843b081db0e8e1bf46ed86cf11b5076e288800900aa06f4a71838f0ec2046c15a838d0e7a5c4c4048c6110861fa446082b93066236c1e681d51372376a0dec055001237a46368dbb037a06d408d80551a42076c40687ab11b9076e02a8d21079e5c4a0dec0551b7631b408d8d21056a2b541c68259293e1c84297851108ae06f41dd833506961e0c49585e901661f948458f27095a05dc1b241bd82361be415a8055159e2b4c1d4879d0e8e202437e88430fd237c415c82df07b6076c2d78ae7037a42f222bc0551b76046c37c82b50e421cf43a183bb0f3a20243f482df03aa115c06f81bb02da41ba3cec38f2e251e6633a94e08e6f0ac4bb8417d856a05f43d187ad095a230456646cfa69622d2348c3a3175519cea2980108bd334841ca8cca879f34841cc8bf085cf2a5c3b08ad481cb3b3c75240098012039434b83b326d2228a119c23305cd039607280090d2e0e2402a83ce88bb17a43a543f588e611bc80343cf8e6e0f3a072c00907560ecc07283d9a68e032a072c0e50a5e228a072c0e509e613d400483b707b2080c55d981700120eac1db88a311e60f843908531163603041fa839d166a5ad4b5b8aa887eb3c4c7dd817b2005039600483ab01c90f863b3875f1b090f6634b88ab00110f3e172854086530684801427587260e7c22e40898856193c2578b612e350026004808912a60ca41e786d90dbe151c13a43cf8da6228c853962486530ca434b80090112254c5838b11156d0ca600486d90dbe1b8436984f5153103963af876716d9022634b80092e1e1b4c32085a715f256a421793e7098a169432387b52b76021c19485f10db21b7c32786e100aa0224b2d854710b2155c232838d08ae0a044df8e9b2b66143c1f887670ebe2cd46878de5281a4f6445040898d2e0024b8786d30c82169c57c80550aae1a5c004970f085e56a49f395bb010e022458e83cf10890226004970f0d2e4f9cb7280890dbe1b8408880e5108a017602e8ab681cb10bcadd86d907b22c1c4f540898d2e0024b8786d30c82169c1f08af8801303940048165277a02242a387210e7a2bd43a18055075a155c25d84392ee20bdca6696e92dca507c06f9759004a19cc1fa838d10f6606c4b79683166a2c6c4d7839d0d3e2922339c67908ae556ca3645ff8bfe45e20f3c1e71221022600480e502ca4ef402a80888bff) (ReplayFast.packedGroup 6 0x45640d490ea937f23bc47c9090937b0a9c9d449a983662054c03498f91ba422a422c0fd079a211228ec98f0a3a5c7a4d3c2350171263e6be8dbc931311141968b5f0dc610da4c2c23503dd25f6041807b095d063e0c78a6a91bb3ec40cf906e833723748b091df033644424bbc97d12ee44fc0cc904092ef066c0cf8fdc904f209c4c248fb92ee25b40cd8fde91d3160c4744827904e23ea4c2c82723fa15e48fb46158eca1d845bc46138c2a184c0434981839a4e6a46cc8d923be23648b0819f201525f67fa918f034a43ea4bbc19f12d923860248043209d19a6470866892db410c8c881992281258e303965e8a371c8c40a45178a36145c5a449518e461d2436b832e9283051c0a6815320c524de06d80d51e25045608a80272d0124ae0238043204924a614182192b6d24764d381291495220e48e8189110524768c881931fed238647089a321fa065c87949118cb252fa2e8c73f0e761b92131c0330ba2098a47dc57f0aea47e2478c19d03464422474c57f22bd063e0c78189030a44f20c7d18d031e43e2470c189030a450246ed49112c5236646c918f030e410246cc18903263fd2462c8ff1f89230e7b488fb1e3122ae8219141031a4782454cdb900c5123e0318763091d22663ae8be4911b1d343a486fd2a85220639196b690f3316c3af8c5690e32cfc6d240fb81e25bdc23b80fa8cd319a48b1486f8ec21d946eb4867a03644740c691b08ba33d642e88f6a908f10e4253482381e2554a40dc07f300520661d083c8902b06cca9c48139f1e3cfc1808f7a8ba317447b1451982a62382289c5190a3a144c5ec451997a214645e546ef8de21bbc3798c3e901f0d2c3a647e59ae21f945e947a38cce1e8a3f2cd9f194a134c6db47d186920d1c04347b599be358c0f68c8c8f670e6c1d18bae86b31d74031407386b201ca250c4a10936021a3d6c0832a15088e11188e88f330934017479582024f323bfd0d124ce0b5c90e4741a01a069488945b3836612ec2d94737a17605ec7c346cd8166128403446c58e4a4b7225ec4bd21263da40bc91628d230e6c34846359f4643840bc919c8abf157c2f44631844e087c10c920c8bd317a414182871e1d17a65828f128abf132c0bc84cf899e0a0c1438fe6899f3fb414291708997236485582851f7512f625e907f02ee3cba25ec17b02ea3d4a25cc6752e4d11960888de714ca0dea21ac0890f1d0f6e3b28634872b191c3208e710d61076e8788feb031a455a0dec9bd20d90226217842b0d7101a633781bc8027015404480690dc21b4c298872103b61d1c30e8013072a13d4323864f0dc219042a3837b07560eb435b84b9156d0e5639088b708ca6012009c0890e4201a436981db0e8e191c32085310a5e10d435b96e907760e9cb01801330ce155a0edc7432785022604480690dbe1694369872100120df41bf8989293e076c6d28c572a02046c72341db80d202241be949f15161d840ed408980d2169400480891b4a37a46ed8d0b07362ea446d8b63116a0e1425694e8811314bc03495cb0dbe1b842ab8395070a527c1ed84f50a8e0444044884516d654dc55b43db8a5e01a45458557072a0e1445b84bd300a169c004887d0da61c843a383db27ce5b9225ec35b0f0602cc45c43db82d62a2c36f864f0dc21904369872125aa1d1c1dd85f126e20e3c14094a10a1e0cbc1f883c911421d8443a96c31a410e562ab80690a5e1b4c2988721071a0d543a395cb0dc24f9c9b884af05f22c74422406980aa01a4298852f097a0e521e7c5470e210e561ca83cf00121c8425d82c118ae0d840548da500d20eac1018be102360f6a1cac3cf001237a46d280690a6214bc6858a9713be0e521e7c52f0a6201a41e784bd939e012c45b83b70a8e013447243cf80aa01a41e783b709790f6e1d183da897b0024988853b0ec25c1a1e7c3cf00d214c42978435876e0eac4e7804d0096006c00e81730e210a8e15182a9010d0f3e02a80090a5e01a41db83ab086a13c4ad293110ec20f3c5f88d91018221e42c2903e886b0024034876107560edc1e78563037647821b5c0cd0e210d5e32186490d6d0bbe324843f142a581435b42b188aa1ada0dec7fd0d6d01ce1ab808680d301542ab81bd05de1ae4337807306fe01a415894090a625ba42f487611696368c6b38c9d296e2f32177c0730e7a1d0c0de861106fe01a4158866f06fa1c8421c977106da0eecb72946d079a1d845a58c3d1b2e3682158c66f281201542988b551b6e35c415886b917a60154b7494b70bd23292158c0551ae219bca048db70e7a18c465294b717a501a60de82b12ffe19f435c84a10cde5fac034940900e60dfc39085310a5e116c25d93ff2dd250dc2f48265116a4ac43b082ef07761d041ad824f299a1c42177c38f06e215342ac85b50eb61c5c65a42b180e60dfc03481bd0c22099445a92b11176210c28887210e7a1d0c1be866f0c621d8437884bb08725dc4a66836d0a9a5ed41dd85592dca51b41e682b90996046c36285eb0eb50996a8188db002101a60de866f281201cc1bf837d00aa14c40348b6718b637946c2811b04ca1ae45f280552dd252dc2f48cba84cb01542f886110e7a377c31888c3056632ea034c531037a01cc1be866f281201a4bf586b909061c8410180550a2212ecb74943704ca1d041dd838f06e215342ac84f50562)) (q (ReplayFast.packedGroup 6 0x2d84677803d02861e24044948b09e215048f28435086e01b42d6802f038a07844548b490b0a0f6c08d90a2807b21741c88789134a22a45e5803c96c30134b33813111e500fe01f88a88c1f290c1c88a1d0e660cfa002c29f27da1f743dc8049008600145b0860f1f7d27864ca822513c2087c0ba916699df011402180051f5a3f340ef8fd2997b1324b1c48f9af3e42e23c9d5eb0f251f6e5ba876511f11e4e3c9812525de048c014808102060eec2b78cbd0eaa234a3c9ccef0aad000e2eb80d9053a51543ed8793000533be67785531b8533be2b792ef2bd6048c0928553077600a4081808119de4d3438388d299e704040f54cef997a15ba673c9770afe2aca670c0f32fd133668e981771f1d334e39891a31f5205dc8ff4ccfa86e1c42664c0cb0e21331e3b385c6998b173434f8ab2997b0e9c1068729065d308685c917b02f23e125cfc733173e3082656c3c70e2132ae0769382986f212c2474c05986e1ccc6024ca18712370a644c137027600a4084956498fb29142844c7ba07635822f4c287050617a2639cc73029205448734c73a3fe053484a4c71829a05448454bc5a1a205ec8f04b5f8e422f12249c417278e2d7a238c471092531a68e4857f238d319604485409133300444c8062988331045144c5d8e5e28ca624cc490b8d314e142900298931d9431e4c418afe171a61fd0bf1f1605e48c04c37a1861cbc8634c358aaa5c92619d2ef2bca527c09280831781309635c86b708461a4c1ff48f38c261c1a173c8f305cd2fe65fc84bc96fb3d3483c817b22b928765be8a1c90533b1441342138422084c0408828947b30a460b8c6f1712114461c4a33947a28ca610d1c90e6646fa60fcb7520765652609ca5f0b0a15e48f04c11af6211aa606c7212d9a142a605c17b1f4d27f63498c0313f93026514857f0b0a2872602c73121cd1e363c69344980719149784c018eca1d845f94bfd9f32491c12e921a97f72fec35b4ab58ce22ad25fdc6b90d265fb258ad06702ea43da439cb1510e527f635c867100d25a24140403f969227f42c2803e97f315f42ba8a1c97ef0a143ec4ab583a22ad43c6c78d04252f2e2c2858302ea466a5e2c5490a1107460e897a087ef049409183df80f65a1a1dfc3bf08120f7c1fb45e98bd23ff25e0c4bb0a0e142439288a6976b474c8c2817521850c1e83190a9060e42fa16ac2d521892e9e17e91268b931ca42e44ba3843e089410c9204973f45ec0bb8f8496e308945b8457b8af615cc50e4b7380862dca5c6c5070a121c941ff4b85843208949174b818822102c94848ef9f4205ec86c46a191de1a8210bd31f2366085c8d34b7f82f641925b9c28728a919a6326866894072dcc8a9427184e209fc32949bf8da21b5428448f9825636923dfc06302562934528878a806f00d401b908287eb0fd450146a191f226fc0a3905c88371efc20d92a5082a4a52001c047008a000c88b8f39224a1a848904b7d96fa3cb40bb907c96fb05ec0ba8f5096e72dcc790817720e12dce0bd81751e892dc610c916e934b25ac8fb841323cd25ae20b841123d121ce8d991a7007e25aa3dfc41710e50e463df839113492dbe0418120934b474c0a5814f212121ce20884192535215e2068413251d183e0ef9018843b087411392248837104c20d92988927105c249885716bd14be298852f010d1836306860e8973269488341cf90e6073c25c4b6d846e07ba5b5c5db0d292da677c806285ab0b548ea4b618092010c81a478b882e1e2a097c1250246527c0974b5f882e1492473c0d511cd2d562f888ad18cd0f56aa282370cea0f525a7c15d2c9d2d3608d90b890d70beca184485890a21aa5a4c7610eca31ba588c7670ec23752411c76118d9189605d80bd2dee2a9cbe78027004a01fc03e86b90d265cdc31247f38176604405e4523aaa6208c52a859c89c32c44221439f9bae0ce4658430d83fe0e7c34385a105661c5429193eb2c921fcc270830c960b1c545824a5b8e3a296a5a0cd610ec6358a291c68f073e0acca4c85228c5b22fc3164b2badba1d32591c0a302f653dc1404b058e2e2c12587cb3b03da2c3a590d5851bad2c7615f82f88bef17dcba04b118eb212f2585cbf10ec62fca583c1b300e61d22582c70b195d1ba637886e919f12bf660381ed18dd2be66de81ed19492b9e4568d5c95cb34746c94a958eba325a38cc3991529139e04389cf0f190c1625a83f30e3222f445d93a727665e54456952f060a17c4a1f84e6875f0f742198487075d2b8e6c887631b250c86a02838506412b3e9988062959b1c74a4649858c220a2c4c2874c8deb5ccc19941638dea058a565c055091d2b1634987270c125bb420f96a4955b1c7c37e95409487290c556484f88b202f2228c451109d037e1cc80df257d2aee3af8d0a8cb31964a284a95952a0cea344cea31cc205ec710444388861a247af81751e4d2ab68448f5d02f2455a550c73723952a5e7d190e102f647e254ad2c53055235e365892d02ee235a166c253059a074a546d267151a45022f4c4cb02f617a2546c30124712a2e1438289244d29ce32186490d6129ae944869f249129961c08dc294931b743a34a358daa1b6c3a34a27944e2a3405e4a2788d2025244fc42f06d10cc644f833111ad28961bd838c943f157cba846698c86192421c973a830719a40c149eb91e2) (q (ReplayFast.packedGroup 6 0x193c1bd83ad146e4bbc0588ab686bf0d7c17f82fd1e7243b40bb910286bf088c1808f77236e05dc8b841e181621c42005c00b03c10d2666c9184863719acb9342c9882e4fb20a2c14502a64442111d1091e7605dc87940bf87c64602024c049008a2c5452c400b8a8e005400580bf076e0b240ae81212dd20b3c11142c9802a151c00580bf271e507c1db83b505920d241c0831a869328440ab8c03302604d218dd41f2a26379c44c934505e7157c2e642c99bce4e141028a11180502fe00a8381001602fc2a3856f04c64bbca3182f30e22008cbad9799018d098e28984428447300c1bd40bf80160eec00a83810a8e226405f83a30885084e2e2837a817f4bbc49f400b802a0e041bf83a506da0dbc1d483ad07560b24a4f92ef0a8615142a388990ade02c405281db06921c9427f8213115206ec276800b017e24240cc824d2015002e97781db014a06ec2768145120e2414a4f86970f2e0c6c1318a7b0246155c09280290882116c04081ef001611d4142822323490d26a4f92ef0dca142c0918707024a00ac9a6808307fd076e0ed8349200206648834349830e06147e9431b8e66334a164c547148622642a182c90dca0c6c279850c8593151c44c8a4305920c6e50e824d0e6628a403181bb286e1f6406083118ec2364a164c89900761c1cb29948b11524d3410881bb1406032c5fb421d8dea0cb2105c0f5262d081605c959904190786532801480f301e48e740bf91d21c6a03cc301236d00fe20f803c802b00fc977801500f20494091802300f60edc1d580c70e2101e6af2803f807e0edc00a403f802a00fc1c680790aa62a9a03ccc37002a0eac2a384431892005401f838d0a8e1d5c98887550aa60eac22183b3148601e4514824d143a2c94388407985f64c4415682ab0a86290c3578a330e6208a4031807905925fbc25487cf041a101c20f8391143a183c50185830ff620043ec87c10762067c1028f4c80f314342448a1c807f0a9c650401583c2005465595bf03c2005401f979900f21e1405e40798712370c0f08389002a0ea401f80792f32151ca0086b9047a54dc127871080f3020c042835e807f07842a380791d8a00fc105838c807f078401f8079994200540f08547062201e42a18349068e1ae41c497210ade4ef405f80b30aad02fe39486b9136e142c02688f3017d023e2678175099501e61a4834701e25814012801b011e595c3bb84070856107c2128ac52e6627c434b825904f60e2424a8899043a0c6c22780790b0623e2227c4cf09960a0c14381751ff90c6e227831b248e160c8e0431b899e132c14281752005087603185c906361cbc92391df043a433c0a495d68637492c8f18c730c62575a188c3a90029078661b8015076a0054adf83110a8e005451b803b0a8a150c1d4838d08861d541e3831b01b228a460186b90a4e15bc0f08c412d0a28720f0c4d7047a0d2416493bd041a28743508a030432078218dc0150a8e28dc188838d0eaa0f1c1d48cce86230054adf86710a8e005451b803b0a860ea41c4889908860a0c6248a0306220c6c0e886e52e664d3438345c99132018c1cb97f68a270e8c44c44a7a636155a165c413081a4112058c0cd3022032a01ec4632b61005661b803d0a8e02c400a427d9f860a1485740b180b203b4bb395372dca4e3ca0f83ad06ae0e54513863f0d2615bc2e48bfb00be0e242a9951680bf25dc44c8c4900be093455940158162151c34b803d271e507c3c983ad094e00541ca856f0d26544c25d87552d1a144c0ab97670a02140c44b9563019e2f8c17d827d059619fc12685fe85970b2c2af8629159e15fc81b819f230518a6399815319710b2e61f824d087509f64f88c2104fa0b2c2af8b85033e0a7483e91971ea2466c8c287e10296102c32a45138b92339c4b244a7816200f4b7485530f5912261d18512886b066478942cba31e3e640bc90ce84fb3fd478b81791f85093639997dc8163151c01e941f0f260eb41c688b90a8a093413e86930ade544c058938f283e2844b7485c902ca2ad421a424da83e22e4338938f0502192c128824d1806284407a80c50aae116c2b782cb09122262165c2cb0e521724510898889132ad46248a1e886b312461f97510abe25dc600986883cf594cb72403d8a8e1e4c01e81e71b86154c24784a714521d9424441e7807a079c23184a683cf00f43c981e70712082e3ab85530eaa02ec05e8027004a01fc03e97370c521a743ed41e79b8600f61dd856f09761e4c01e8545086a079c2a987550f5a319401d8a43044a28dc2b784bb0722287439980630b060e9c17d87292cce183ca1b850b283a25a440089050fb259c4b0f820a8b5b140c9f941e78076290c1128a370d2e15bc1c6855704b2126c22d83a7286e0bec16589052d4e0a7c3ee87ff0c1e13c42a0843700da272c01781e70e0d10d63c9803d0076290c1128545146e1a5c1dd856f0976135c60180d914521ae405883890eaa149c1d396670592050cb2f8b6d1406270c0f08a1d2ca613c4065843500ee245221ac047044a1f64a0e828503325154205915c83c315fc3df40b1871a155c4fe9722807b00f402cd40107123b1201ec03d007f0e3433685530eaa189201ec56f09761ae4a9b885d0d2e0eec3c98259071209ecb9185570c8e1a4c23380b3016201641d382cb007e278414f87dd0f72) (ReplayFast.packedGroup 6 0x1b4c11a82eb1305129ebd18f02838f071c74f80e31d29107607e85a51412292c1ee8a74849f093cb0e8ea0845f03f420884131df507f6b0a8db482bf132c1c6406182be07f403080130db21b4c1da889f0e8d057e0af86d90da610743a38355045d10760fe8061085e057c0b0853903fa0184009415f83fa057c030841d0d12004c3e1441d83fa057c03080132a6e1f0c71f8ea31cc205d47468e9b083908f60098538845f527c0fe415f83fa0184009815e83fb1b64369874903fa089e1aa95be83fb1b64369874903fa089c03f806b01ea293c9dd422780c21b6436993830e9107f602a86d90da61d143a4822f27a208f411380610aae619c0fe422f845e018407e83cd0c9a19042358aa2845f129c11380610db21b7c2d385a900b23a6c284822f2cfa4eea117c6df0db23a6c28495fb01fa0f346b282452a6e35cc1178e54894f3aec113c061044e016425444899c5238ac0ba8e24844f151c02a95c70da61b643a4806101fa0f3432786e107520d2cb90837b0b8e3b8c438415f8ade018636c86df0dc21b4c03082271ab6122411386d90b4a169c36987450e924f4411e815f28d61294b2c94a50241122624484a6849f054c0a88e96844f01540308227049e165c34486d90c8e14ac2ca8641146e1b4c1e085ad0bfe1ac43a38df90766254a2ffc5330a6a1d0c2ff89cf26d117fe2ca85970c8e193c37085a50c82169c24893e70c46511442c8ad1071916b632685ab0b5205c4503424f8912129c03086d90b4a169c36987450e924f4411e946b094a07f6b648e49049e091436986d90e920ea43c181fd1495118eb3181d6844f018423182272cb658242cb84f08b233ac43ac8eaa844f153c113441d831a39da113c5a70b52118c2959831083a3a6c6cc800d0db2191c03085950b2e03f401c83cd0b4a1b4caa994352e4a01f4ae68259154a4b846fc87471de23a8c7648e61044e05249f644f1aa6e075a231c6d90da6118c20e96e7094f01842ce42279d6a089c10f959f2bc23aca20ec6d30db21b8436f8a9900c3129c030841c8953151c51b40618b1212a432780610dc21b4c36c874909970ea41bd44a98122581436986d90e8a01843238641302e1adc9f38ae880c31b4c36c85890e9212a436986d90b121d241d986d90da616243a2858b0996191c32086b700c24f9c2aa83890179018636986d90b121d242d287450b4e191c2c586410d6e51aca3a8e8f080e129c2a395d3099615c407e803930ae52949b883a9071a54dc12c806109e2164474f8e451c563a74750869f029a56aa2c8c0fd0072585404795b689e3087c10c8ea68997129c20ec5470b1228dc36986d9083912a6a5295be894f1644244c6d30db2118e1da874888a7041c0f542f3803a0bca0a2c0a503b611d4112814500725152131c15f06a2596408f405f8996017c320800b04c6114c0ae83b70c8e5ba435b4453876e191c3708641076a0be49b886b2858b01c403794ba84c7002c244805f058a098c005845305861b844ad93bf1aa20be2229c05f0db2098c2b786470dbe190422982c30d625e24935850a88a7017c005856f070a0c642a3842b1d8a583c51b42f380da047a162d7212ed64f0a161c6470c821acc1dd976b0d6d098e005805f0dc2190432383ab0d661adc3b78859085a020413196090a820c62131c05f0dc2190432383ab0d66002c35b876f10b2020403e815501960ef455b41cf857e4cd423180b880bf098ca8984cb0ade098c00581b30e02017c0ab85ac80bf15bc00581cf04c60e1c1be83ad076e0ed438082c3283e0844162800b0e020bcc2a3805e85e703d4bf485471d8a0bca162c1e704c50b0e2b781cf04c6002c1c3837d075a0edc25d870103661c94349977105860b14174901109e21f241fd84531806129a229d011271e03d4b7484a92c6603ecbff93cd08a60bce179889889e313c436245c98bbe187a0f8c85902d20be430981f08a271b7417c43e39e7e44440bb90fa84c7002c131854705da0f8c28983ba8b07011c021883f2042160481145278d4a33d2289d609127d13fe2eb8145173e1ccc1128f51233643ec8c9916b22c21044022825d2bad13ce1d383ba89db00d4b1644cb8912002a23eccad0775098e0e7826300160df41c384cb0756605cb1e8ec50ade002c38089650e2206ec27a851308f9132e0e782632c7a132c1d48547001606cc65644cb87c60eea244c3871b85118e393970105f1098e005854707c60e1c13142b18cde0ac43294459882e215a227c4a1180510963b087651999102657c8cfa87f3192c322879484af1c0c52e825687ef089414e93e506790f8e005837d00162cc42b7436788ea104c204836723e105160a78144843b20043ef829c839f0e14005401588224fb2005c0150702073c1f1800b0c9e1b8400a821d06f60eac32386411d8a1adc6e1421d8db21b842d385ab1d360dc4c0b96af2d5a0eec10e979887c70dfc00a41cf839e0e0400a43b1a3ee466c0ba90de839f370c1f1801506fe002c2ab846308ce151c1fc845906f61a4c36b81cf15560ec49c7941f076e1e3a1d8c00b0aae119c2a3801507c60fe41bd837f0dae073c9c288a907ee54dc1d883b307b62d240dd811b11ba1dca1f1c01506fe0e941d683ab1b860ec62ab800b08d2118ca9b8bfb07ee22a444c83db169206ec08d90848017002c3708547002a)))) (q (q (ReplayFast.packedGroup 6 0xbb616e8d4b19be018461542dd8ebe355c5db8c27129a336a16dd6630752098c38842c5954e1514127864b0a8e598c9c282c384e60aa609d95db027909ce486853a84d30c14a814263801a1cfc1e3424f801a09c4bcd424584c656fa119d3390f1907f62ac83f483cb05ac47d41c7821a2b020afc24b03c904460c588f081fb0aa436640e584d22602064c273046501960328a6280cf159c224406187360b6a02ec75d1a7d0036006806b00da0174b49806700c2003471a805d00a201342c6855508390186030806780ba1c6c006406180ba003403880610b32019a02ec00d0192017403082c500a2013c02686d90dbe16942d38a390a7e09145418a6f14ea29e42fa961b3085017602e80c98aa201840068051009a1b6436f80c9147203942ca824515061d7454440e5801a032436f86d9147201b4038806128550326030800d00e216242c58067872a019c030891e80cf38d403082c500a201342d285a714fe2ac455e98551d6d003603383b700c2019c1d980e5049e032400680fd2b92018c3b38b7507560e044ad863d02bd03f603095c900c607f41d5895b1736057a072c0671c860324030975508461b6412786df0a0a00341db83b32bf6018c3e182dc80cf03f4033824f001a018432386410d660ed46f540678222019c12780fd01ca032400680610db2191c32086b3070e4bbc0978401048a212c03187631b81019e00680610c82191c07e86b50192093cafd8de100ce0ea40e3424f81ca032400680610db21b7c286960f08425824287411181fa003412740fd80c2191c2d385a50c3e190435b876f0102032417680e582220edc08880c9001a018407e86470b4a19042d582c3071203943598387075a07d42c881c70b5e3772161c00d049e0396088800d00c20394a0f876e82bf3b9474c4111822203240af80c902221b8436986df0db2605c54c41118c82191c08886b3001a0c5407e83cd0b4a16ac02c824f07120e1c0fa89b50192003403086890afa123a127c6410c8e1acc0fe411180c2169c2d2861f05860e3c00680c9062a1dbc370885902220e241c08ec50d12093c3b2812b16d233c46d087751695093e030856300c5044603085a70b4a187c161800d01920c543b782372ed61b7c127811106e25fe218ac0610c8e169432085a70d6e187c4a985ab03fa0e242d2838703ea169c43e806116ea187c6ee876530aa5404759424f801a01620fec0611b85044632786e10c821bd2064c00d00bb018402f400d822201740648e430b1616542cc8571277e0ecc12795c92c12390c03080fd0072169c00683192a0e1004c2885ff048a2a1c6e8978b2a450446064805d1c8604442c586472aea1664553815e8193018402e80c903fa190432386b3094652ec040858b05db193436f83bd0a990b7678087331dad07f62a7858b0c9a1b7c2a694c50779032602e858b00c2191c32786e10c82044425186b32976216411b80c9050201742c585510c9a1b7c1c685ad0a9904462ca855100c240ec2d385a50c3e03f44b985f7094d032636c86df0dc21b4ca6c405d80ba032437086d30dbe162436c8d5a8193044402e81fd019108be81d8b4083fb16242cb815f8756057a0e3cf050eb23b9a064c1110c8e01742c485970c8212440e380610b4e169430f8953077616ac0fe8631042a03241c4838703e90326030903b0b4e169430f884501fa0f344f38c7b0bee2b4c76983dd07a63a9477f8e23029e03220fec64f0dc2190414082f9146e0dc42a8838c838f0ea40afc6890eb2131a088c05d0b12018436c86df0b4e16a408881612c12527c1c28ed100fe1d2c52a41118c9e1b8408893bf154e605c13b83ab07660be42aa8a248223017432385970dc2169432085ab092203944a9815f0776071c0888c3501220dc457f82f90719071e03085a50b4e0e2413d8385207617dcae08c6c82bf017407289530c8e190424886d90b12165c03086df0b4e16ac2d483a902be5ccc0e38e9b2d5a01fc22e8a54838f193c370837b0d223a6472881751d05057e02e80e512a6191c320849100c20e241bf81112c8e307c1d486d90b4e0d1c40241118dc21b4c36f805d0b121b6454c40ffa076279c4b983dd1681039603086470b4a19042d38ef681431d743d9405d8aa201741da83b700cd01762ce854700c20174088815f014203941ca807f0106047c01180c7156d039607281108143193432780ff26220282072c0610b4e169430f88452c12039449089e682bf193c370864100ce57f417696450502057a088c4a90b390176030805d307a019c13b80ef1da2020c040839505b9019e03086470b4a19042d386b70c3e254c9af405d8b3a0c542a3864f0dc201749df827707660be4307405d888207f4117857100c203f41e686470b4a19042d386b70c3e254c5ba95c909960174afa8a8100ce011c557954f1d81019e03085a70b4a191c32086b70c3e254c0e380fd0072019c41e849914ed017636f86e10222017218ac1fd0b3a15c403080fd0072191c2d286410b4e2a9cb3186b70a8e15b430f895316ea57242448a772ba62adc29d95f5062a2a0434895ab08091c6e036806b03851076122841c8e07311c61583dd18c51bd617c8ad8802714ac009467f84f63b12318c0fd079a1b6436f85a50b561b4ca4789828c1f0e341d5837a8bff5aa4c3044cb81fa0f3436c86df0b4a) (q (ReplayFast.packedGroup 6 0x330c0338dee8393014c2ce855927fe151c0e485f50c1e19c4abe8631054e5c8c33e85f706960eec1c7864111b622d495885b5153a3512320cd4319ae018461145f7874e2cb42fb83ba8c6319949ff86ef0ea622d495884ad0ce255f415397230cfa18c41a583bb071e16d454e89e52e26312a318cb2d1245183e2ce8547039217fe1c685f5870a17d22fbd83d2ade147a2fad4d727fe52941aa86dd0e9a16ac1d3800d07761c4435286ab2d9d07262ce854706fa07222f5c915099211d20e4c5df06fe07222efc88b06960e943a68de712c507262f0859d0ab24ffc2ef86ef0f9a0c340e488c70ef2236ca278010861b349460d8bb11902349c69584b50619177e2ef85e18c0e20b4b5c45df8b3a156433293ff0dde1d4c45a92b10b6f1f4ca8885b70d1a1a1c5e145b78fa6544449192fb0bd62e4c570877b172d16ae00681b32c12606cab7813d010224d2254c2b311b607fc12087d688374d44a2743afa58a5032138c8c52e89014e1388053075e106c254859c89db582409281232bca01ec01180c703ad12a65ba85470ada14ec254903b1b765654690853f068605b48d144a9ac120494091807b0046031c254441b875e09c4029841b0b391226244974b032a06447ee4489a29e47f220dc5472c121d7c1178ae312e2121c9888908875f014c1388227844e1d32138c48900a6106c2d5827116ea16742a38543075e14ec60f43af801a16bcb3181b305a60bec1a18815154e0e441dd885d2cce0c944bc8825180a13b40ed4271891216ac0298b750b3a151c2b685450b5e14ec1d78271183d16be62e8a1c84e30e9413845ad83a208322d5c0530b4d16a61d083a31739169e2ce854701c1122602984888b4b15a44314521858a12f2271c569015231346ea8d9b1a8e0e6c29044898b3a15b424440e18d3a03845538a328913151c3a6834b2ade138c24488190b230e9c28fc4432cc61c42271c5470a7612261d9869c81c31a6434e8aa71451014e0708053091216742b685430a8e156428f84e28aab0becb16451fa0762b8c346851e8a7f5d8c5ba451f801a40ec0d982e9070a1b9438485130ec6375c5bc81e31a45144e5bb92ed1a41138eb048125024656fc041807b027e00ac01183fd016e031c48380d309970d9c0ed84750072131e388838d07560964052890d2a3112a681d822f15c62424346848707e9014e02980e08223060c08889eb134643ca111c18313d6268c0cb822282ef43f47a081772225014e2ce85472c1254ac24480530206535c1c283a707a60eea134c4a7079209a45bb8d912f7a3482134c26902da0aecade94810de235b2134cd01164e2794674826919ed129e340875f1246232446393b32582123ca0689e51a0a33b40338cfa891f31fc9658b188917241c0a24103801a1cec28f4053ac12049409195bf00f6008c063805311ca13ca029c00d2c12048cadf8125027e00ac04183fd004601ec06380b701a6040c39682fb0e4655ec02985d7120e0eac0ed836728620292244c59d04e70df42a39609024a048c03d8023018e09cc1bf82e481c30384230c56d0b39117664c8c3b0672364a224c18b2a6e12f4221856b07423262210c8ab2a6e08020dec1bd212510762b585691921101608d856901563cba200c56b0ad22efa194c56b1af5093e0cb89ea8317062c12781a3032e06ac7f1424f8316220c8b1819f2019062e127818b065245620c5c18b032a3fb2127c88323c10386070859d0a8e150c127837d070a100460f8763080a273450e8a29082e1a7c01d83ab0766110c1c88a43083a03a4501804704360bf49a1848b192d107600684431452105c16980d30e2226a439585e10bbe280c4f8821b05fa1592202caa7062910061c28343057e180442c85cb017a28745148a430e662dd434f82af00750c56b3182a91219093e12785470a8a0c541d7c271075d0c562a3854507520e4413889cd143a28a45218417062909c6006838d2cc609c433e822f20762c2c57180c107ea1d8c2438d2302da3fca1facdd51a420184636424f8a8a151c1bf824f05860eac1e9c2e5262204ec38842c38a7629a4b3182c2849f4e141d286450c96093c1d7c44320760e8c5854395801a599c08387070b6e4f32162d6630552075a070c2c501c21672182c4610a9908065e28f9a81c315c42b68547139a1cb450e8a29082e0c141c882db1486080416994d7294a0be42718a03008e086c9b683411002200c9c9865501c219742648f60840300342a38a29060a290c2a289cd0e5a0c541dd844304020e3413593110d2a2dac06985dd13e2280c17e93ee84030dfc6f3837b0c8a5e3429d875f04020e8c5f48b8b15e61dec5dd43158a8e28a41c783ab01b200ec34f82250a760e3412c93ed14c22b4c4f68a7d131a0ad497b430586960ea41d9844300761a7c40c42db8dae26ca162c2c50b3a00342b6863f0c86598c5538271144e02ec33d807b004616ec09b82db071a52941aa851285b7151c13942c58b3a15b42a2824f0a8e15642f88aa7058a0b6c18283ba828b21744848475121a10440a24305871e19f41d3869529ae1c8c3e387490dce0bb6176830506320c54690431982da0c641ca8705101631849fd88cf26ce2a746e64395971601845ed43199ae2367c38c8bd2862b345c67d83af19d90c16332875f0ea622d495884ad0eb62a7436393b51a01) (ReplayFast.packedGroup 6 0x149c31841c98246049401581c88073151c1be875d059e0e940f082a900710b3e2a3854306fa0b0c1f6954307de009c01586b900fe59e409183ab0bc10b0e006837d2aba1cac5cd86e52efa0b3c09e836d0a3d06162a3800302060dfc0c295430b6d06161be9827130a0eac6f341038b3a000c081856d030a15641e682c3062a2dd46dd8d211baa3644385839b0dd61a34420875a862b15b41e686810ec608bc5718d231bae24641cd935915390b0e00181030ada15640c2831704ea0b0c6908dd5079205b438a82bb1b062fc2161c003062e150c2b685470ab20c5411384292a860f9c302802b02460e1425341858006040c0c2859c84e736f46b18dd718de10145bc42199b7a375c6668c6f0ad204a408d906c830b151c2b6853b030a09cc2d3842907ce009c1178ae3090e08620c2c317030a0b0c1d5837f07a5040e081859c8693041c5cc956b026d072604183e6820740ec00181c90206150c2b68547062e0c5440c83490e9a55bc1d4851e86930c5c21483e7005604f42c8429d86aa0a743a6431580060c5c2d384292a8654b414e83e70b7a16e418a431786961c8c4464315805626b41c6813d0e7605a44ef890d062a171414041038ada151c2ac9609044e10a4aa1810307ce1814446802700561c243918123023e01ec1c280c7293a1c441c78268853b52941aa86dd070a0e2c17c41c98392167210cca2906fe02ea0e4c75f0a750616113842907ce00ac1be812282a340cc80e83011fa9014eb9280528227348cb6d8b788143003464c87011875000e230800280a7598c05d80bd03ae008c03d81368007072402985710b3a151c001404987765ce4023ca1d0e66290a001c003054e1ae4b91869307a2192c33882590d2e0dfc089838500920eec023966304f61c4442e88d90f3e11644f88151014205320a8c495028a054463893ec82a3086410f9206829b0e6c1d18bac828b4704813818722e9011e12c8a1d139a0a0406c803b08861164bdc8a03008e24a40a681510d42225446e4049870a09641d383a905f60e440a2966304f6217424a818508b2012419189f1053a21cc1a48733062d0d2624a83492686086c5424349a37e0c5e8b98175216101261c8804903b5061624a885d07520e441d88bb500920c8c5c08391030a0a765b88004830b23e4439404980920d9c26341458722096450e89cd0502036401d84592f722dc4501804727d9044e00682a72c120cdc1d38317070a0494058813f10ba241c265400380060e340d9800302260cdc1ec8a1d08860e6c1d18bad0eba1ccc20483431485044e00182d30d2e044c0c283ab07520e440a29663017602f442e8027004601fc03d83fd026e241c1b38915014a076c01a82250aaa17da0c2c38f05a61d741d583a907220614b3180bb017a2174013802300fe01ec1fe8137120e0d9c48a80a503b600d443583a6830b0e4450e8a29139a036401d8a43082e089432083410de2200441d87df2726125c24c829d08a227ca089c38f03661a5c089960907ca0eac1d482f50d722aac2f8848b088e0e0c1f1834909fe05b40c28cfb1a2e47a41ee8cde8707582439981db019a0e0c065440996421454204448b8eba122c66e8b3b175234f2245c48b0156396c67c94531a29122e3398b52888f348c6b1884916f10f6600696632e7211f219bd6090e2260f41ec400386fa000c0f082a9143a110c1d183a1066e2fcc3998a430766300c9c28ca50a2a32c219bc75d00710aa6b9c86308073110c1d184d517362f1c5c48bd115e22ee49c2811b289e02ac11f88bd1bfe34d2001c5590d2e0e3c1d28b050006168c3ad88cb00720eac1d486b907220514b3180bb017a0aa4484885d03b6245423a80a5004e009403f845d006a104411283fd16da0124245800527261e24060824111a220e43b884990e6638ec69a41458722287451489cd1486036401d84170e66089456d88910ee100e61d296090fe6049409195bf0162020c040813f005600a4069890903b611d49a283fd08ba00e4208897907560294245822527261e249f688d1107209043b884992e9e1ccc2238e1c80070e9458285590d2e13543ae814507560ea435c83910006598c05d80bd0552242442e80a503b6245423a8027004a01fc112803508220ff45b6848b000a106ca884003872213545828a1d1452273406c803b1486105c11286410006225409e813b005600a404183fd274a2db44f88a03000a0cdca2a93c5050a199ca2780ab048237ec9be400380760894514841701b227342f580cd115e00945018b6d008e000c19b951126a25412320ca672791051626a83a52c121fcc09281232b7e02c423a8081027e00a4069890903b600e4208934512f20cdc3328753075622d4c208144866f30a424c8c8b10720cdc3c4463198060eec9c2956f2f3233220f0d60903c1183e011939e8bff0afc19745e188860c663ae8b9a839316742b680530b3a15649ff81c90bc2151c18c85fe8beb0aa438843198ce255f415397230d7219f41c285f10bee0d2c1dd838f069e1d6c46593fb274e0c646a58ae71a610c6618c85f51a0a22b467645ff8b3a151c2ff45e186fe17822facdb726ce37ba2f0c05303920df42ce85470bc2177c2ac93ff09be019c2f885b7905a1d3226fcd4b191a34c45dd8d5d18560acc26f40678fca16dc46588c927f64ecc9b38dcd1b16))) (q (ReplayFast.packedGroup 6 0x52bc58b4265992e35bc67586f12901081e001849d2dce01cc25d84a3094a162c15482cb06fe0df419a824528e6040c28389bf0a1259c439283ff005a0c6c3ae84d5040e513c1328b52840f22ec3f4856b192e35bc22b8c38813b12ec25187292ad614241ff8131040d01ce25184a50f065ae4259805b0e9a0ffc3578b372eb101261d1886880030124039800304d2127425184a50b161f44000943705de1d740c5838f03ae582419484bd2dee0e1433f84d5147a2a4442f8175030e3f12000c003094612943e8858b2dce152c2a482cb0eba128cbac83fd0652128c24e975907ce5bbc25287d105f61a5c470800107220b544e6809d071a09641538905154207c611293e3067d02763ce87d103660afc1c281f1020e122c0b983bb013a0d4a0f8c2d302d207c424489cf06310006b77960909da0fe4244970b05a61804006835300020c62023c34d2c12011a1a6d43706190bbe5029384809301cc0018269093a128c252858b05de091402496e70eba0ca4081c3a902050b2e59b86a70d5a0b2a177c0730eba0bbc194c56906510bbe0018269093a162c17780030946162cb73854b0a924e2c1dc834d2bca05a44e783bb166e0e9a1a6d38b2dde1274251837d2eb20ff41f3834d02d2273c279434d85a64e2cb858489077a0fe417a82dd06a6175c18cc901120a1462186c4890e665c2a177c177024e50dc0eb410386320802039c07304d2000c25184a502060d34162c74d0c0e100c16242cb8a9613fa162c72d0006128c252834d0e9a181c00089c7027e127435183d90d521abcb6682db0e461d2444682fb0d2e162c0af83a5018a0e3448282c50a9a0bbc487895113e25824521803b143a280c3149431050a0b2a162d5e508b204b42aa410380e609a4001849d094612942c5878313f2057cb5c874d2d9a100c2f886a90d461844bdf83d905ba152c1d3837f133a040c0ffc4ed0ad612f2081c6ef061a13b408184bd1406514c2008569083a07fc6e34073800609a425284a300e61d3458386dd29ae162c16242dd8a9a00341e5938b10220fe40b442c5894a271c30886a30d52128c0398385018a0df42d5816903ae040422c42698a9e40ec13484bb0006162c02d952b0e42107cb0494c509560a3468d807d29660b141a582db0e9a1d241dd881d0be21b9c1c783a50ebe0b743328753117a22d425685a728a6317cb898d128b4f35b46d68cf7109a2f3a162d0ad026a0ec42a684bd00521bf432186510ebe07cc14087b7015109a62a7903b0006162c39694c50ebe37e413482fb29ae1c8c1a584ed0e921d341c886e70dfa17c421680f7051a12ac1dd84bd05aa033c0758371071e53fc49382ed0d1e32e2134c75f1bf2531409d83c9074209a4276852108420dc41d342698ebe0f241d08717298a04ec6fc8355296a5b342b282c5070a52741344591874e10822b2c54d276e075a2aac32f02d21312293c0232a6501261d480488a3f23bc8f542c58e9a0df4af2816913fe2cda0bbc2c50a4205540bb400d801a1e5a28dc00d0a4d0ac600682b08a2b0034bd343f9801a0fe21eac00d07a913fe00696c0899700345a744c7801a515a254c00d144d125e006884e892b00342e8448b801a599a23ec00d0a3503ee00680fa88c3003440a4459801a4f3204ac00d0129114600694cc888f003458f4405801a59a2135c00d04d50fde006979a8273003409c43c7801a0f1a1f6c00d15e90f96006895c87c700343e243dd801a1c02101c00d04050f660068d5e87a70034bb843b1801a606a1c5c00d2eb5027e006809e8707003498d42c1801a0b021b9c00d2c9d0bde00682f686d70034b2a4367801a59321a9c00d2b110d460068896866f0034993432d801a4f02192c00d1889031600680c4820b00340824317801a4c8218ac00d0ca50c3e00686e4840f081c50d42cf86a20d4c50d42a9858e0e943e8872907760cac196813112e90a5e0bd8f18844f2e845e381ed1721088e0bd8f9483931c5ca579511178d040e6478c2d1ad22ef46b584a91679000e2a7800281b31a043438df480930b140c58223007304f409d802300f6031a013d6630be9000e001859c800b009c016843d1375000e08180030072151c2a1856d2ce21a5c02482590ce25c8c153864b0d7210a4aa1952d0b7a0f9c1c28281004e00ac0e49663016e21740f0807b026e0ea435089151212029401a89e1000a105c205932f052e465a024c56d0ab2036402480bb017a009cbe34049ace228a450e838d082e0b4c0d9818505f60afc1a1860100920be452186b90b5e28ccbdc9311000208a406989f10ac9036600683e5066e07241d382fb102a0d0c3008709064a0aa4b04967112660cdc1c7822703920b4c34b867d0eb6232c46393a725820eac35c80d90be210a41f380270056033408f8909014a076c09f822507ee0cf4382880113ca22842ea840b1dda0a1442883831e2d0aa61d586b90d6e16e4aa142278392089ca55954283c3003423e4185874e2cb422140398206000c2b681850071012600684292a5a0f9c17c8027078e0c3c1b5403986fe151c01c86d70e0e16f42e186b90d620eaca7c40398a8e0df40e4803903c20e9431882a90766110c02482c387462fca0f0c5470a860df40e4854503c20fb4aa1802700561ae49cf813d11c90786006837d0cd6557416186250e5616bc372836d06e6) (q (ReplayFast.packedGroup 6 0x1ae4b3b8b3682271d7408880470226153c2c48511025e06f46458bb91a921a3c3f6412f973651e40c18ca31b3a04a42b4812e837b044402386f10cca1d4c45a92b1160a14440de8caf295e35ea0dec8b5256222ec9d98569096a1394a888d088227153c0238589022251e43ae863d074e060c0898c8b19ba2d946a44183994616946ce4113aa0a044c45a8d0317b212b438241138c7a541445a92b10676325c19481c882231d7c089834b00d2011c29a852b0b1204441d2888106fe222c1dd94ff01d2062a088c069008e14ac088817799ee366c5e787150ad255da088c069008e14d408987230a561624288854f0406060c38a84b502ee049c20281b30dfa04446fc944a830734046a38bd70cca257a0bbc7150d2205dc66d8bb70ad22ea406f818282ef12d43328177037a152423e8c1512be2e1a0dec56903ae598c25e41138ebe044a0bbc6f12fae6092097c37102ed044e03480470b1204bc1b0852b0a9e02a41e494790742044c6cd812902ee0dc48a041138de20f2438b81bd1a8e2f5c3329511118e1de44ab944f022631320dec3c90a2212d40de8bb70d1e0c2a0dec3c9096a1c5c33281bd0c661a3ca4681ff86fa2e1a0dec4b506160f220c1cb39070a309a097c75f0ea201a40238589103214aca3c83a7014205acb2d84210a9e15a405484e31b362ea4089c38516b5044637787530cca197c6ab406980d2181c02385950a6614d435d40ff8dae0caa07bc72303661014a0240a18306093c0884069808e162429a85330a5616544e786bb304e17c439e87430e720eec1f680a1027203dc59b837f06fa0db419283c501fe13c403440ff8f461bbc3a988bd274e014c25e84010ad210742b5899b1aed03de02385350a66273c2ca86bb0e8613cc050c0470b2a14cc29a89cf0d761d0c39c83bb07da0e9419680a1057e21ec06cd7b9065d028629a89c70c3a1654c138c030b121d441c68671014202cc36780fc81431ce43a18103013a0c9419785492676118c140409d9462030c0578280813719c418b4073a51a49fc26490d080cf0f1c3a4404981360c52023c5510003153c0008067008e01cc001858b00921294251809d0006162c0008067008e01cc02484a5097602842b58d7115ca0df4276845d1876046c06c854d048a112206cc4ed2dde0b2ca39974d06e2237a050c0030b160004033804700e6012425284bb014213b406c854d0cd212f206cd6e701b209d41d3820081b30dc42d48200814312942c5837d059e0e1493c8ec50d521a8c062830d2c1212f408384588093120ca6280490e520f74ab5812507e2107c25580eb01421c2c5718763045e25cc346843308f631b441a811b1196424c7e281930eb5012602480a18ad62b8a024c049298a081c27690ad026a149c25e40738006162c2418d631b26028425284a3013a01ca050cd631b2610cc2b5868d15b636f456b8483298a2dd432d807305f61ca41ee956b024a31bc1f8841f2ce21be408d845f0956346c146851f01fe3cbc8498e5f217620cc41880cf07ae02ac0db92b70fd22de4a18823f0cee2c8a039c4330ad6333438b83a12f9901261be87632b29011e2a7807300ce0004001858b0142129425187d1286e120c9d1804924f20c3407b86a307760f641d280470a920e52024d3a31ac6375c6c98bf30e2a10cc02440a1a98a028427680d902260bbc57187630d1a0fd2089d6ef29fe25cc3b1853f091102869d194c506fa0d0c08180a124f210b4255828d07fa03ac0238349061903665ba8dd718de1a040308d2305de0dfcb73827281432dd46eb8d230d02078c1c28b7880e7153c001858b0002019c9d1807309da14849c596ef091208640de840880e70df41c28b2104ea2b9419d88c9118e4ecc960848f281a044c9328cfa80cf1cb400080030b16120c0338721296604bc2a784bb00b654ac039841f2ce207fc17d834b02620b6c3a689ff103a17c439a83bb11160e3c0819661051a50dc1ff80d90ad635c469880a119da0d8c6c540d9897a03643ce959683ff016c20f80732a5612eca5994c50956346c14683b1215a04d403e86fd0a9a00a40f98a1503fe35c46988c3b1b161dec5a340678002000c03394d706961d3421682c500060d2c3a685f10e461d2437e86e729ae153c07b83bb071e0e942d193a305d903664e6892b0756241428f870305aa0e4454885870e6e05eca18841321c9019e00180010a9e162c06c84a5094627e40af878305b61d34b6696b90be2184420197ab05ba152c13283a706fe137c9d1806684cb162c1c285ab0ac9036600180010a9e162c06c94c5027604949d181bd04ea16420ded3a30a420dc421081bd0742329408d8c0681b35294a5a83550e121d34216837d1a360eec1c2838f01b24e8c2538512813b02741548102848b19a41d48a42840f12ec2838565083e5bbc25597990619040ebac8004800300040018269093a128c252858b090612ec0398103000a2f042a6809d2c1210c433484e1097a1d7412283a706fa0dfc10342458ad634ba103c4d50cca1d4c45e882b089a02ac0ff8b448207000c134800100e6162c0b596e7040e5d6404e875d093a09146978d3d1916337408186f112f62c3a122c4830cca0994346843302060c6435e86c10de21ba45118b528207128c25282a7074e0eec2b5824502050c663328753117a22d441592b126e6) (ReplayFast.packedGroup 6 0xdfc1d342f58ec2007a037c06f270a01bc025804d06de1c42037c06f05ea012c026871103ae15641a2875d003d0d161c7848f158616d446392c10e0a258217ac04d009601bc0b682fb003e1d4434b806d003a1cb41a28121071a24541a582a704b225540ed80a503e206e406a8fe280df007c47a875d05d627d200fc2f507020bd41bf83f515ba1c2c17a89670d1e24c4027801f009a01bc1d18397074a123c1638333088a2b24368872906862a244cc81ef153a232c9fd93a72faa2ae4b4f85f1094a174a1cbc96707460fd456e868f00a2007c4e083970d8a2a2454e88c9276649945364397938224c44b3839715910fd649882f512ce0144027807511162b244e08397a96e291a17ac39700aa0fd417a893087eb0e5c02a89fb02da0a9c1cb805512ce014403a8ac90d161c4c4b389fb003a006c0b983f5074e0d144cc80df00c2156445b8a88872f137c4fd83971262138c1c2899889c72b7438582b52b7a291a1fac04f009601341fa439789be0bd64b389c900d6006c12c930f13f6091c00e804b009a05cc0b683970e0a202c9a78a470182524c7848fed04ba0eb47f28fe305ea01dc7d744df803a006c0b984de87d31d941f444df80da01ac025804d0aa2070c26f44e1876e287a26fc05f03ad13563b08260899f014402692852282137494644a5894a291a1a2c723068912ce025804d1156221c4174345809e01341a244ad8ec228b2253c279143222b450044a587e62b221a2c3450bfd12761d28448891f014402786932df511ee25d87211039118e0868abf02e5117e2b5845da0762b8a22bd10b032a06447eb444d8dc60d0c10182f884bf5d1c4cf819104bd112e3478a9c88930334147427384e631bc2248553185111261398c6f26d614dc60b827318de10ce2a880630736112a139d03b18724e34226854f185210cc332868d0ad614dc60b839b161211245c4824704e6319c2d092b90b6909ce123868d07361c945ab82730f025b12224d38d089a153c61486651872264c2248c672e2e182c18581bc889310cc2b58537182e0e6c2d084490b69113661c8537182e0e6c9c68c4f0676232c9a793a7089a30a49d5849d1712091ca4982932e5e1ae43498b54889b199429b8c1707360cec46392c12f2610cc29b8c1707360cec224c8cb0e9e2e22210c2bb0e2e360a20fc58d022510768f59049031a451a208c93913d223aa207d191075a458a204d181226206648194401802652ca1fcc4ff08b10fd626785cc85bb0b7427d947887e317c49ed43ed90f6080ca5243e980aa0b2a1ecc10720210f5e216807b114a00344be43c5882e054c3c34395aca6004c9724369948a179a1b1d605007a008c5b7434d8bb60f4211ec23d0a810cf6390874925665b2a195c01306d10ca621684c486375d64b32431782520c5a103c207226d0c664498fde862f0acc3fc430b838206fc04342ed85da14ac125804685e315ac59e42ed8a56238a0f0c3a703c1005e00b8a1709924a7a175c34b009a013c4a8429d803e008403883e90c220a2c4c2874d05e20a7216ec35126b90b3e41382cb80c604ae0958260858b404c20242a986a204f2130c2a904c233c41bf826119e20e044548b4b179a0e8c1308cf11ace15ac06082c5193a5bfc1d2888111160d2c6d0837d25de567461e877f03ba15bc27a901528b2177a162cbcd048222c4a5b82c484c30984154c2a91b49098616587511152098461e81b3059e368c303871f1c110b3e34382cf1b2a0e6c54e88c725821c145e642cf859e098461e81b305a31c840098748859f09841aa8c3c859736a4130838718790b166bc8da284c309846ca85690e2a037c5e642698d0e0182130c39b05a2368c39282a91b4a09846d4970300aa018c169825904d21dd46d04261858a0b446d182a91b4a1a4c3928a53149a29443a888a91b7218e43038da1137a359c5a582610fa90b161688da30552369438b870b193a018c1a580132d71027e04f980c85531a5c5658b3e851b091c1cb92ff0f5e50f213cc279051a15446a5428d851a09e4504875d1a92092c0de428d8ebe351a13ccd4104f21d846a542799a8201543b28d488093171402480cc84e71a4c9058c790d6509a63498603301d099650d84e8849f1d946914245a0762c2a11fc1b30e420d54a5287470a62271a10cc2510f31081e26e84db24e106f603281bd008e0816294852d139d06f60238065037a165429685290b12153c1ab84bb0a9a5164102837f11fa0aa2102c3570976153460186b90e52040c102867115a23094229850e840b1d441ee838c837b011c2ca80650a5a14a44e783570d7616242a784bb0a9a06f459b837d2d0906f61d3810307765d7cb4282eb05c606cc4698790825f0df4a4f41138b12011a032c1112076011c2ca85890226044452a82790a9e06f41038065074a0dfc177812f00a6152ca2283b301a60bec10281432e16566405c802d04a660c40e5975f0a36241c4e189010452103c432420782b653fc09b853d0052008c2178a7313750196081975f037a09e452a82fb0ea2072429194452cca019415383ab071a0ecc0e74065920e034c4e686970d72249cb3b81432e16089403282d3071a09649f691e5011a278c205841103224a4a032c90701a62734b16833d23ca2004032808c8393032c0eb41bd82c2080c1de83e51606060e539854c825f))))) (q (q (q (ReplayFast.packedGroup 6 0x56f4692422d870201a669f8069045908c6060868b0ad20fcc456847f090217c4241863b292a1ae2034c069046233440018c83176634ec1768d3300ba34e42698d24846301a469d82ed1a66017469c839b0ad216d446392c10e0a2eca034c4d51a7d017669d823100ba30745d980691a7a1c2c26b86ed0d26173c1798d37055e17c469283a30d1e15ac060951111964fec41a94ed165e5c8c241883708fe18bc1df85b0855f01a469e870b055d0bce0348d3d0e16180c157cb571a4901760348d3d00ba34cc1c48b2f1a4a1a340f1838119a1099608c8693091e01f413241198d26128c08c42319a7608c41c38d3e846301a4116c75d1a7901a62f98d3f0ec209841258068825b12ec2b6854d0b2a0d5a079c1eb122d03be280856e81d3192c32280eb0189000e440888b06960e941bf800301d20eec11682f3165503a607a81570652203c215859b0655000e001812d03820e541a583a5000604b444581c11102582407481570e460154163874d2d9a207439a823101de0abc29d80ed01e6039c58d869f07c2030434142af81da14ec58d83a3087508c61a4817e825b222c440800302ae04b40428231101e004c2cb8538825b03a4440800302ae222c1a58723074a0b1c096837b1bce192c10684a506d2203a096c7232ece3bac02885d90e9a1d2440e8735282d03a61d2888100060b1c03a8eeb0026222c1258157271e04844b1854704120d2203ac37b076e300a001c88111160d2c39183a5077608b40968003101e004c07482ad148a01d464440e980060e941a5880f002604b4440888b07760dfc07482af0b1253fc0c542af874a0d2c001880f0026222c1dd822d06fe4b941574003825a22040018013066e04da001c34b074a0eec445837f025a129c1168003055d03be2a3834880071c8c163834b2d9a207444583a5077604b4253873511020df4977805501de12ac00197f9088614ec1d18b1a89575b3439194ff0a8e1412253c2ad051104b6445834b074a0eec440837f00f6056c096874d2fa6177c35286ab08c7152c1fc42f382b60bca15cc11b0571005e00b8462883f005c20f4113802e044a001c01700050c2e00b830a837b005c0de423f802e08fa10cc0170431027600b809c840b005c1024103802e040a034c01700d1044600b811084cb005c1324047802e011a177c01705dd019600b80648003005c0004305802e0c12002c0170009113e00b844e894b005c30644a1802e14ba247c01709cd11d600b861288cb005c2d94445802e12821fac01708c90a8e00b82a28783005c5064319802e2aa20afc01702bd092e00b824a85e7005c4c842eb802e5a2a173c0170eed0a7600b89ee8513005c4e3417f802e28fa090c0170d75021e00b8a3080f3005c50d4071802e281a037c0172c7501b600b8a0480d7005c4fc4051802e2762027c0171165013600b89c48097005c4dd402f802e00ba010c017010d007e00f876b00f1007e25c9108803b080416a82ff174d006e00d928d0b024a2200dc5772b35005e00e801700360154173401b803a017c00d401d803a006c00f85890aa204841758020803f151c00d401d8b1a006e028804d003e141c00b806d00d601c400d81c3095e0074025882714dd012e2b3855d145900760358071002e006c257806d03860144026801f0a0e11140dd8a6f053a28b200dc06d00d6007400d804b009a153c05b806f009e137c0eb404f8a9e01c400b806b095601bc0bf829d003e013c025804d075a133c1798fdf224e0a244a342f3803e014402581a52d7d0a7600f8051003a006c025804d253e0c6426e8129209e03040cc81a52332133c0b983a5127505fe0378071002e01ac2a784ab00a2013400f8507009628245158a7f090e414c060894e80df0144026801f0a0e0f0200fc01f00da01c42a088b70a71007e2a7801f00dd048600b903b123e2b52037c06d003a047c090801d0036013402581d702e60d84037806b016e005c23a8551123e02a2037c01f003601ac05b806e824301ac026804b03ae006c05b801d2c46129423a406f809a012c0eb88b705e60f0423a401f80d601b4b49401780de123c2cb801f00de01b424783f505da153c256837f0b320a749ff837d036a138c0b587a30dde1d4c45f87ab02fe22f49d3801d02420144025858d00ea13941da83b72e2a17c425380ab1216005c48144e380d601bc036848f0036153c05b84ad06fa0074090858d09ca0eb427144e5891e0fd417683c089c7012c026896d03ca07ec259c1a521f912b6247804b00de16341fa82ed05d6007400d804d02e60e9c59683c112d90fd61fa83ad00dd0fd6247806f0b1a007c1fa875d12c10fd600d844907e9123e036806b038601ba222c051009a47cc88991fd105e4fa2037c44500de007c24784a509c65b9c256801d003605cc1b884b289c7007403684df823e11d2252c5630ad628b2247c06b00a2006c2a780b705e611d42b583c100b60fd223ac01d003605cc025804d118609c40bd83712b1911162a3806e87eb1d745204397a3fa302c87242f58322400a037c06f05ea0e5c01089aa872f0bd41cb804d0096075c2ac8711071e014402f8075152616d446392c1281a276c2b784bb0e420bcc13082c10ef90e5e0378021809a012c0eb856d00d6006c01080710b12153c17983e7016e245423a8a1d00ee132448e941c868b) (q (ReplayFast.packedGroup 6 0xd6465d42af87360e8c19b42798ece1d7c6f2426f87260e7419b4221894a1d3427c85ec84370c1c10d90ab0602419210dc2ff05fa4182107c477092d03fe36880fe839b3e6c78981a71e7506e637186dd18fa25ba0dbc6170e990666073968f0f4106260e6826f1535051e11b85c12dc5051638f87250a79047e2cc96e8812b14e43908540811710ac0454067804e019c04a8145023e3d7a0a2c0271aa202540a2818d011e04046798173012e3c4a0a2cf3b023f023c67940b5816a047c0c881951e7654dc7ea411f915654dc7cd40b5a3c244247af81a72a6e400a04ac0671aa2009c3968033012a011405f965b028a478400391df034e051c26d9003016a047a0b2c50704f102d605a9645239d051601981b9036e0644455928d2c8a499c0b28145044a511c9244165882e5bbc9444145808a0514957411fad42033ca2240bf8a8e009a05ac221033246aa04ad1090a8e04048a081951faa025c0b9808f86fa5792033d711004d00f693381a72065009e165872d007a009c04790f3008a019c5ac97e919c23d2c06780f501ce45d40198ab3012a25dc0a38417016a135c39096a1099608941aa9180816b019c2b78188812b4e3c1f14067807a023c8798027271e507c165872d20ee0254a9b8cab05d6061c8c0897700ce02d48c5879b09ba216c653880306021fdc8b8942f22d102d60769537030e019c9c7941f05d632ac334874d069a12a204ac03d011e43cc83b8141006a0114013938f05961cb47a583b5076e46048ba822501b6025407396e5231e1d3405a918b017e45c41809343082e104c8c6918908b61e9a05fd6830bc6295a05ac141006a011405f4095807a3d2c0139077076e45d406d83b52302089404790f3028200d402282cb0e5a061c0338095016a05944bb874d2632462c05fc40d1dd102d601e808f21e6009c83b83b7076a460404a818700ce3fb48ba8225028200d49c782cb2dd210ec66295ab23164c6429c874c812b287c8b883011729023e165802700aa4e3ca0f96092a2a055c80881c300de0252013c03d05961cb48ac81b9036e023cb049077088600d4a9b8fed0316010c03387bd004e55bc09d813d11b2119c04080290046462405a84c908264d148ba8b712791023e8ac81b703721cb438890f32a6e3d2c2218033307a02fc08f808f080e50dc1f1818f082e066a08fc2250442086c4ea9169122645c2047c0452686277409482d32d42527c0cd403d811e00f42218d51023e33220ccc2250436470448991b6823f00f40478443059601ec6a8807d02da0d9c08f81250e3e00a41aa837d041e02fc1af8c7481bb1b7417484c6811f00f41658055011e5824a8a81572022070c04ac4bf01ce04d4bfc408f8e5a023c07397e903864e0cb72813f286e10ec04a804501ba3c9c7c58f99006a105c1db8f7f044a038c0a2886c81bb0114019817901ba433c85f83b7082e42cca188225028b04a4b504095a0ca05e479d408fa71e061c0478179076a051404a9064828b0ed40c3938f03323eec04ac15d0a860f8c99982db061e1c842b7408f886a3cea01ec16d011e03b41659537283e4e3c0378157030e0abc03386691956102409f82eb076e0b6c3a685cd15f6089467e89d718ea00f42548129156633141a68fd52b5644ea047d537055e062c388806728d255bc09d813d004e020403d8029004602d4989843908d202540a282f90c964d141bd8337181e023c3b942af9aa22d6438841899aa20284bf480e7030f25b408bc117034206747ea41179fda069c8794067822e1c4427a88d9026a0b2c0338055030e06240c98faf04c2155c26484671fdd061e02a871109ea23644c782610992155c233915b033e4012033c117059604d438884f511b2140c0c3898f00ce09842ab84c908ce47620c3c2af02ea061c7dd42af822e0b2c09a871109ea23642819077055e019e37d8066855f09842ab84c908ce462209ac11700be110c38884f509fa140ca52813500be0abc001844787420e8c5ca42af89ea017c28194a500aa0e342e3834b0262203c1dd8289094a151434a826a826b017c221805500fe01ec09a85c70632179209ac07b00fa01fc02f805508861c446f3844700061b5c37e8135268a0dec2ab802b0c8a19441f5958f0076113c2f48b1b0a75045ea0f938f05961cb4390805500260ed41db94a5055e1404bb38a1101da098426b85570882045c238811b18625ac45c14471a19e41f40cf8fc2822f0984238811702a641d47dc819f217d11c606784810d065d440cf917708e245e2240c0cf091e12044ac84a30a4a10348ca819f2099128e251918302f24302251c85b100608941d0833e891f10ec240c69f09250abe1658055076a1c8400987490e9a17c4b6683b70e5a507c26b89770a16173415785571282110424096e9041600fc1eb96b93042157c5ca8bdf07424f6a240c5cd15663314071849288ff0b2c02a8be488c3014402343f38b32011a1dfd43913410da63b38260866f0cdc1b4876517490da61b48551175d0da63ae8337975a0cdc1b48bab05da01545d7824b00c90da602a875f175d0cde5d68055175e1d845d2432b8a56011a179c17100e1048eb048203024a048c285808328e10abe36896b2845708ac4d3422d8e521182034c05d0ebe1d8c69f80551a7901761168cd100d20e1c60e82b500ba34e402a8d3d0e1a) (ReplayFast.packedGroup 6 0x6c8ef8d8f23c102beb88931d166d029606d828716ba5eca01ec03d2261027664c81af1739022e7898f3b031a3d7a043c2a32751014e02a8597022214cc29a82ed010e0a8c9d18052810f0bb42cb85950d7259dc045808700a5022e08882ed2745021e1dd802d0689014e29a85890b2a153c0438597022214cc1768053097a1524045820102421cf439c84510f65022e1b8802d074d021e10183bd07ca1ce40c14081837e07041db84750d7101ae98881d680a3171c013404faa865eac35c402d813a000c02a838d009e000c0168337013a022cb7f805517ba02045f28b830cbe05b41c789572742517a027c04f00aa092c000404f813a022c00e800306961c8c0528671005a502419b806b002602bc29a804f19120922027c09d014a01ac045802d003a19c4a048003066e004c0578051019e013c35c8357180628bc2a782590e46080c04496ff0d2e0d2c17d872d075a0fbc04340af97062f7c1348bd4814b02740018306813b06ccab3809c8117000c02a808b005a01b41c6408badfe007402a808b015e181c349888f2ffe02943b08be915e62f4c5dd87691791022e2b88081071e007433894090ec2022a040c01d0ce250241a58081077502be001809d060d029602a87611715027620080d88117015404583851715022e02a8003066e1e945f640818ce200741a5806b010100b61a5801d0ce25024035802d04960eb4040c24902ae1c8c64481c305a203b42d680fe805b01b4035801d0ce2502412c800306965bfc39182fb0d2e1cb41dd802d05da153c0408203009e0144bd48a2f18060d5c35c80cf010f034c04e832d064a050c19784c3041a03cc01280cd03b607c40524081805a0154000402d80da01ac00e834b077619c4a0480032dfe015404096cd005a040cbfc879d03e608344a894a1020e0864bed402d86960204035801d010e00b4077856f0ca25b3439181310266113c10c888d079500b61a5808100da007403580870e9a186cb6696ff0e4601542b781310a0204cc144802d03e65f6c07880b3015e0d5c44683cb005d00b601683eb01fa155a043c74d0c3619c4a048951041a03942b74081802615bc1a5806d00d6007400186712812004c044853902b61c8cb7f81030102021c197820d0f3a0e540e4408781860c141ba97da81034ca41288087065d01ae00e808500fa020430e806b0d72004c04540e584123032036c355036600741be806d0d72429c3a6801d074e0eec0af8e8480db0df4303840101b200741aa83a70776092c09a868f06fa0e142f886110c0e100406c801d06aa0e9c1dd824b00aa0e640ec80e500da32c40f18b1881cb0e6465d80e51bc907663d1876112be0982036c6070fa61a3c2f881d9133601b46e98ecd0ab64baa0ecc68f10ea21dc96088c91d9a5a8c49140d986aa06cc39182bf03b20b1406c41e9a47249241429042836306c49448575250d06c62bf8579251904d60f481b1026a1d8463a980b003a232c46393a70ef201b435c874d06aa0d6c1ae8c0f088a609466a41358d1e07a40d883a7165a007402a8d0f18fe06ec09a88cb11924e9c9ef806d0d721d3419a835506ba3064b7482b323820c24a1b8c5283d306c41d38b2d00aa004ca3c81e91a1e31fc68281bb02522bbc88441e983622cb41d3801328f21d8463a802719fa15a409485472281076639183ec83635bfc02a83a30d1e06c468381d913ca1c4c68781e90eb608a62b58ce483d3231c3bc88da83b35bfc00e86070d26223c9d497ff04c2354c60741b19546158c0dd83a306961c8c00e80550cde50244f285b5119623349a78835274e1ec43b08ced018208c40d88d05024e12ec00983f10e9904d62b192fa81cb0aec3e540d389820f2a038c3a90e9901b62f8860703b10076153805501ca0e341d58071026a0edc1568311055611842b780e5003a527c413844700cd007615382ad076e0c4415583b308c204d4190856f00e201b40f480570422110434b872d087205fc28d938b2dd6032c069897902860234b858901083208a440393431072007c00e857d093101b61bb806c80e30c8409a83b7055a0c4415583b308c215bc0f482a72dba116c22a849b146a0d4c201825304aa10dc03843158dae2922072c32103660ecc153866f07ae0e7435396dd08b611543a393ff062a1b7407282f8873b0aac1d983d706fa04d41db82ad062211842b7805508220ecc1eb837d073910461d380cb036628d43a6874728f21b74bfc82f9285a10443e185c7040110461d38b2d082215e445543d7876604d41db82ad055611842b782a7084a0f5cb4d8b2a884b01543f3874d2d9a184430d97f907d60df4bac43d78cde0ab41538439131611ac28d89491da10e7621c82a70d5e184430d851b13162b7c12b43678b160f5a103c127040d037636b80dc809b013417943058dc60c12105c59304150d7e2ca83f286b314cc023434d81aa2dca190c3b7055a0aac2308aa2826b0ecc09a41d3965a12da09ac2ab055a12843909309047e0c44153874d2d721a9435581350e9a5fb416d8889060e0ddc27f81d3009904d602a82a7055a08fc1c683ab05560ab4250874d0d5e1a94b5c82db2d9a1c8411f82ed054e0dec107817f076e55440918c0902690c461d596ff0642000c153830780aa0e3217fc2470732539217ec7650621093e3b0824e85d72cd41e442e9884a))) (q (ReplayFast.packedGroup 6 0x15b40088001055a141ca95810300d6011c1db835f028a1ae42118b8c80230004035856d06be12ec2a686490c86025c02383b70d6e0044a958144802301ac00084bb0ada15442a6835f0c92190c04b8047076e1adc1da90110212307c0ba874c8003025c2b68381002205fc1d6800080230df42b682ad012e0e0400081bf0a0e01ac1b0835f076e54ac1da81010846070426281632b1625e42a797e706fe26fcb388b43155626dc10a816f0f42273425d85090e1206d40b5857109ae0dc400880a7043626bc06b817300ba0bc40558813128a1e2a0b9c11b04e61d742b58c3a814f0e042b58a95013900464bc81e902e62e3c5bd809d1726029c008417387422a320b1c56d07020ab4a95817106e21174224824482031ae40c14097812e01ac080812f02e50406b2d856d012e01ac2a7835f0b2e0df4080816282e70d842b6854f097615340bf835f0b2e190c32483ab06fe0d5c1fb80a90979058e1e4836101520dc41bf972507420802080c52d0a5208140909685166d025e2b681030a5212ec0808163040a04b4156850f07fe15b40b18205025a0ab4080852d0a5214ac2a78265269a19b433887072e4a0bdc1e9835f0b2e05cc09080970c1603e40dc41638a5601ac0a2410182020e9c295806b028a08142cb83ba828b154460f4101965a60f41da83a909ee13ec295806b0ada058c0a2810082c70ed41d4856d014602d20a2c2010b2a154452f8c1f08de06f45724101a3b6088c86540ad83222dfa048d131239e0644933406b80d6058ca95856d0a9e06741af81010d2e598ca1a8091015904062a8854f02c654ac34b822f08ba121c035856d0406596c2cb835f02022b1c988808c820315b434b81632a5601ac0ce86430aa20d7c31f82030b2e596c2a7822f090e0adc54b89730a5a14a40a285bb0b7204042328aed04410ade04b808c84430674321869702c654ac035856d0406596c2cb852d0a52119424f85cb166e040c1e0410182025a1408d8a0b032241a20a2c7070c3e50cc46981450bde0fec00b4091ae4a024405b86771035080e035856d0d2e011cb88854f02c6141ca8f84bb190a0d7c2a8952b045e25cc11084230c4e2164080811b2b161174122848701823f020cec06b02c654ac34b856d0a9e12ec0ce8203190a26fc284850706be5cc42e48221ab160edc05642038b2e06761af806b0ada011cb2d852d0a52058ca9586970a9e15442a5819d2cc650d4b928091016e03f405682030202046c4b942038406172c64a81451625080ebd484650c3d0676035856d0aa2011c0b1952b0a9e596c34b845d045e121ca2c808c80d7058ca95856d0a9e12ec2a6835f0c8606740238529084e080c035897084071a5c10184f100d629a2101d49f040606cc3928af6833b15b425d854d0c861a5c0b1952b0b2e32144df85070cae0d7c1db868512860674365417582ae15b425d854d00b6125496d8423114e070411041638aa215b41af82b702c6000419582ed0ad6121c0ba42ed8d2e11720b1c75f0ada354434b855106be0ab425d854f056e153421f9675202204241db83310be20c1421883a105da35c40b1869f075a5d420b1c16308ba11ec6c543058ebe3264176c56b090e18d215bc54f0aa20adc3af8c8c856f153c34b85510ada0ab4093875f1a620e842b594af119a1ec415b817f045e0eb419542b78a9e1ed466f94d506550ab61ec9625008d0aae21680f5004108c639483d283d308c40f442a383ca061c2598ff6840f081c89b913909b244ca144ca71051206ac0cb8ffe851340bc0c991ca85071d7c5bc427589de08b20bac2dd036647e497790e102b642b40ba919c84e30f94bfc4269869651ca061c8290185094e1f4805480d357ac27640558aa615441c4825300aa0e1c139806300d20e0467c8cdd023606eca6787a910564e64675425380aa01a41c08b2880d30154034855100c60e1c1c4827316a60ad408d8621056d01a60348055086501a6121806900aa0e1c1398551056a046c15b806284a340e47e282d7203500461288cbf002232cc1298cc300aa1d94660425384a61d84659425384a2004465f42518ebe1d8c6618055198100460088cc105da153c64385511986094c12840118eba00441c48cc280231d746618c930d1a15ac385801125da0e0463b425387462e5a128cca919260cec46387792a0a327a124c739040508de11b802084632a2c8128283205d083614486b883b3035411281d884131a5c4be41f3882e5a842b393c483b711cc237903c83b30a1cadb4117822e06a40d581a31f9100ae015901083935424026418396ea02a493c415fa4f21a145ba4135882e239a088c56918a104063b1827281fb5d1447f8fad032209c2079cdd50ec23702072c66f08d5027e00e80cd01e6027cb2d854b01ca03f408083b7104e1ab435383f881fb0074165409f81e6152c15396eb01ca0edc00e80cd013e03f416583ab07020abc60940fd81e60a9c00e80cd2dd6511c07283ab003a0edc44c80fd00c604443ae97ca82230e8c10040fd8376594417e409f8d5a1a9c1a98377013d03ce1db801d019a03be98883ab031503961d583b7008e0814032801d019a0a9c15580d92dd658fca23965b07661544072837d2746080413883a313a22f4a072c38d039e09d49d1820081b34c440c540cd883e017a061c05f17f102ce00e83ba8037) (q (ReplayFast.packedGroup 6 0x4561d1838907360e841d1810b005a0af2085c2eb0006020a080c1cf04562c7207fcc030d260ac204cc3ad076a079c08081c32fd2055c18396cd01320b2c07f9537286e158c0c1863482030c1403d810b02021b6c183410181ce079c1da83ad02020dfc18396cd01fe0b2a080c0e700f60404085c13702160c1a080c3ad020205fc1104101875a079c1da933506fa529402880ff87e6061a04cc3ad02fd00161839537043a11042618305000a02840aa926f097a110c50e81a3032e41bc04c82710ac2157422d811522b632f45be40998db61b5416282ca800b087418394372a6e10e400284c30db61b8c36a80ff145212f4080846b013205a400e83a902be0a020b4c22107520be40afc5792ab61d1c16540998132086411083a904ad0406080821c81ff03fc27641018cde19e41838305071e00741d48c372d9a040451484bd14d215e40dc80a916c62ea41f740ff83660c1c36d836b00f6032a07bc19909d903ce00d82ca81b31ae43a6815e819300741dd40bf8dae0eec16d82d107d5019e39180ff01720b44162401d803a019c1d5805f013e020c00182eb074202fc04f8067003a020c3b3853a810705a43b38761045d0076033808301b20e6c033855907660eac1db8293003a032405980f7072a10040b692cd028a203463082eb0f62233c97d868105c603cc0dd81ac81ef090c1cd978510163184a0a88cf260616d407b876704f21f1c17b40f787da1f1c13240c980be019a00ec0d90192007415382f0819303741c280c881bb08143b3820281930e541cd82932e26202c9a780c90ece0f4c123949304a503261cd847f048e032206cc39b07660eac1db82930ec21d7c03180b317c21c14123880b269e0326a4983bc811f1d7436440838e5a017a033c09f04760eac1db808f00ce30dc06c963f010653fa033c23b011e019c1db9479027625f4413408f80ce08ec1d983ab076e30dc050808f2af6501416d80c92b220e54a23970b01fa17e416b857d10cd023e17583530376444c42a81b90eda03ca033c09f011e08ec1d583b700ce04dca7f860f0315019e04783ab076e028461b981700ce037405a8201015a4424a2382f481bb023c1d58c3704760ecc06e8447000655ec18a830881bb0df407b85c680cf0ecc1d580dd023a55ec1be85c700cd023e047815b02c2027c13083b7075602841729447070a03f408d839482d32aec15b408f813e023a077d28d24ce0934944408f986e0ecc1db83ab047603bc041938b02d2019c04785c681070ecc16d874d076e0eac059807b0106000c4e998292af61bf408395a70bba0b94b2e826a81df0edc077423b813e30dc25d83b307560edc05984010e42004c16885050e9a1bf4211823b0c461cd42ed83fb07b610e4182826b07aa088416682f283cf0fac2cb801303cd0fce1cd824e87e31dfc1ca43ef89aa07b21f6c5b510f90d4e175812906a50fae2cb8aee857b1d8415e43e9876e44b481781a5075a49221f0c86124d90e76127977505f90e561ce8394846f1d3444481b7046d0c5616d842f06290f6e10e83b7008d0e763b3839c86b760b406341ad825215740d642eda356446c0c69014851f0d6c03182ed17b20f6c6bd80652a260eb414743db86b6107c03143d7803a59aa080d65b02010f4e3b3876104890bd60d382f487830804b0488aa877b0c846c042bb845e0aec136439f88ae1072138ca290af612f2080c10104e109e6080827881e7040407941118202044204ec10101390e760808822873304044b9424f8202093a175c10105d50e56080887885fb040417e438d82024e8a1c4c10111310ba608082e8870f04042424381820230021bbc10116910d6e080886e86a70404588435182020e7a1a7c1010a390d160808614866304041ed432182020f8218cc10116350c460808b348613040418c430782025fe2182c10130090bfe080834e85ef04046ef42f182022de2176c1011bad0b8e0808de885bf040463642c38202316a15ec10117390ade0808d0e855b04046e2428382023752136c101199509960808df084a704046c8424582022fc2117c1011a41088e0808df4844304041c6421d8202155a10ac1011ac108160808b66840704045bb41ed820236ea0eec1010e0d0596103816483b7089410f9216837b040413981bd0eba30620dec10104e61d7457e40939806024c13640cf819e032ca9341b98202417a0cec35124dd060e2bf91a121ca05e47d3417583120be20b9c2e305b5025e0ad809682df08741a0413982b604e20b1c98703b640fc23c9282810f1a4c010860b010d051639181b307ba0b14a02403180620af2084c2b507360d92018c1dd0cc61bdc12182b5101620249fd94150fd24af4981939500620b7c20a822510d9040e08d82608203154412940d78d6e12441f940ab9af6338c0f68c90812f51e4391840480d7014c023405580aa153c45140558ec601543af806b1a461a04451809705060e340f18dd7014f0f7400840978ec601543af806b1a4605b434b822f0cb6025c1cd8681070a09cca2f8c61119e1d6c361845d05fe2fca04bc05508bd01ae3b180550d2e117c3b180550d2e08bc1bf828301560df4139875f114601ac6eb856d00220bbc4b98c332e4a31aa035c76300aa1a5c117837f05061d7c340806b153a232ca0a96bb17e501ae3b180550ebe0b0a008c0970976) (ReplayFast.packedGroup 6 0x104c8c4406fa71e507c1db96e900de090c123402b8e9a057cb3f802b1819038600583ad271e507c1db856f0476544c3908cc50996055c037810b0bf502de01882b680d301a40608069016e54dc023835f0442038402482a1054a118402a40e194d201ac09680cb94aa032a05bc06903ae062c1d58047016e0384032838c81c316542a7832b097613e4008812d0a9a0c8c0708a690c9219a4b7d81ec816f153c25e8595016e093409640b7a4de00a4011804b016e088c52a832d01c1030618383050daa1b6c3e184bd2a6e03040eb82a9033a60a416741778ec200c2084c02d074d00c60be82290062020c04781090fde00b437f8c7504c23394c1994af03aa231c0fc877911b6341a084c02d18ea233cc05403182fa08a40b686f307361d7c047875d0212318446088cf304a16d412b871704ca05dc0c181871a9a283c0188b3284cb00b40628cb484af1d6c31587528453303c0b6824b011e00b45ff8421170505f6114817d0ad630c20bec16d0596098408d817d036a065ca2f880918c21fa4460892f0cb20cd4129c02d074e02ca126c32b00a9037634b83f0813f1a5c06e40838d2e020a024c09f009103fe07f8048818b03140244087810e0122049c0930091035e06b804880d701ac02440e581ca0122059c0b300910836106804880a7014c024404f809e0122016c02d00910206040804880db01b4024424b8d2e0e5208cc119009101d603a8048848f5f6c024412d825a012204dc09b009108fe11f804884171a5c105400d801a0122122cc250091090e601804884832fec02442338466012211dc697161908be1eb8048845711d4024422386ae0122044c0890091085634b84b08407092c02441ffb04e0122054c0a9009107e6145804883db1a5c2e541df853a0122090c1210091073e1c1804880f301e402441c7ad7201220e1c611009106e63058048835f182402441ad8c0e01220d4c6a3009106663498048830f19c402441838cde01220bbc66b009105a635c8048824f027c0934001800600020aac2c728d1053e3fb87bb03bd049e02a804881bf06a417a40d38db61132062c09f281101ae125806a81830d7c02c40a9813e446202ec43d01a5016e0a78bee8093017402d80c10152366c1d0804906fa310c379805b06fe2d440248d6d08360cea060c05d00b633dc6b683af295d02a602e82fb002202a202ec0c10792016c02e8cf70006031202ec05b07ba310c024816d0ec204241308c610a9e2304c12805c8183016c1e4839900b6000c0bb40a987de016e060805b01be2f5c25a80492076049c1b080a901be1bc400181ff07921c5402482b3297218b45f5885328f62f9c2cf865f1599049e06f833700921bc41cd812702da33fc4638a9d0c6e18ac3fa93b0824f016c5eb80df8746049c0aa80df0895055602d8df9024e0e8c02d80490de2257c0b68cff0cbe40ec21088c71b920f242da834b0f8e373a093c05b024e3404054868f0092055445a92b125f61d741e4800316e90556024805b0de2513c1bf8b5a824f0e8c22588c70ef2049c02486f10a9e05a466d944f02a905a6a82804882ab0dfc59c405b82aa049c062852b30521bf41a582db101e016c023873530b505560088127824e0b2c02486f102aa05a465b940d16ca0e4c6308dc11182233c25d875311b618ac4888ddb0e2e1d6c21c847b0ab2071c2a6416982aa012409382cb17c2257c382865f1012376c42187e90dfa0e14c148c570a220ad415c9833079a07544dc4155824e0dfc685412797c201245b1866712be540c45a92b10152049c9c88cb6824f01245b1866712be342c00182ca818b40ec02440c18ec2012654f80490a760914062804904a615b417188ed045d012606284bb04a61a3402483c900224bec17188cb106a03042a68439042a440412240c1848a05ac062804900220b8c1e4871704a606ec0d7404984a60914024822f05de05c424e404984a6091406080c507ba0b7c15a804902da091c1d18d83260a1c2c51d4049818a0f7416f8253048a030425d82e3009215340b581bb0519012632186490872211c024838720a50316122868f050615a438a83a30eb6232c9a780c503f2049c117837f0406090414880c104a5049e122868f050615a438a951a81bf1fc446340c5850615a41418715048a05a413681990b9e061c16f80df2a220e8c11788cb11920dfc445818327f61fa49d9820316ea1b44bea826502d209b412280c506fe222c5ba83a5024e02e419a8347263a0ed40aa86752e4a14ec100415585be2dd437692bb03aa0b8408d81ec824f049c14140c591160b1c1bf83a51bce4e14322864b2e5601f41a38afb018a02e40aa84e10885061e1418715048a54441be88c7045e4b040c3419982d209b4111872705061c541229511118e4b040c1822f030e05a413682230e4e060c117824505061c5406f82de8307091414187152a2223249d9816904da0e94163888b06662dd4093c1270305061e1c292cd040505a6141871d05f615a41d082452a22231c9608169045e0aec44e416986fa061c14182df03da12d40b48244830f0a0c5ba82450ad21c74a8888c902524ecc0c1c70f03d905a6159856902521c7417d951111924f7c9d98a5b12fe13ac13284d10445057ead08aad267904de3af8767055904561e382d0821704541cd83a307420e24085802d088d)))) (q (q (ReplayFast.packedGroup 6 0x2e341fe87c3055e410c01e9285249201cc93f80d5124900de01580090442087433c854703ce0edc1da9759006e3bac083815708a60d2423187fd048a0cf402a40378056002410e938f0a92151c0f383b7076a06d4bac879d02d62e343e1817701b200dc07f82af2cbe0bfc0778067151a027201bc2af14d500c61ec8b2d01de2e343e1401780aa05a200ac1870232021a007c08103b900260158221006e0054028801700b601041d4805900121d9c00a4009816e00c4161801d2eb21e7402a8069020e08643408061026e0024168874d043a003c40f4069820603f202cd4590055010e34f8a968083005c00e8051002a00dc01585490086096c020982f021a032402a869b092a4822020c037002e0074028804300b60804015801500b201a40204059832a3eec0bd8f128087016c00b8051002a00dc110825900560164037804303260a5c7e24043803a0a2423680411ed24034849804305aa09a402a40438086052c11281d9014a11042469695152d01be00b805900560054017801d00d3015413483ba80b300aca218015002e60bc08680552d56331a00bc35f002a011c00b853500a9005e0158037002a0144bac80470a8e152402c8ac700d20cac192963f0bfa005a034c0550029016600a830906b20152028d5e5005500560158547002a0124015879d2eb208840c3810708b2066401b8219050201441dd83a7063e0164023963f0462003c1af816880b308840c3802b002a041c22c80490f3a5d640cc803704320a0402883bb074e1524245800f0442061c0158015020e11640cc9759009205a4b63879d006e0864140805107760e9c01692ef00b2056c09887c305960e5c0bb834e80b30d24044854080a3012416c947304d2056411a95ad0e5212ec189830f0b7e05a403c96c703be002c1a44015806e00ac00a931d075251642a380fd008205ec045802f11850106020802f0e81010618e8200802b00ac00a813f023a050a00ac04100560884024945900b65c2c1128037120a061c12c975900b2564404480fd006a01442a7835f07ce0914046839f120e0052028c05102561d94028c02b044200dc02d804907765164482825900820144b854059806e0124015822128b2241412c804100b65c2c112829f0fc622140c3879d008e122418681f105f601640dd857522260c0411991bc80b300c43b84051afca07c2020c02b0092516402d8926806f00acbac822108a654dcc0b827f19e601041d4814300a209ec4ca80370a8e25a412c89272dce24f434f885d048a4fb4997964b23c9014602083a9044200acc0b827b2a6e114c6798059032a063402d892701fa5c2c43396e722961a7c028405b8a8e00aa02cc1bb00820ea4015822104fe605ca9b845319e65d642a3805880a30964aec83a70fba0bec02840598286249c07e970b006a0894b73805903223f6c34f82452e923f6202cc2590772414c34f824500b6102c8274041805654dc22980a300820f3c05a802f10fd0106015953708a6605c1dd804103d6043c110827b06ea33cc12c80371362016406a82af12d2001c1769109043e05049f6869b00aa12548f14059855e400a028c7ff0d7d00be06f819703563f2a015c02b00d2107c017822100560144977805900be09dca9b8711121a042202cc02f06c60146017805900be00ac037856f005a014400983a703a501be02f8221005e09dc015869d2a6e243413183bb071e00bc0518083049605b415a8365101a1eac0c0811b06d100be0158077005e00ac034402f8ab2107c017806e80ef02c4015949f008e4bbc0eb8711003a017c1d48253121a0824092402f80be00ac070802f0e2224541d480771486507407b825301060c441258321056a0c0cade40f780be00b404183192a3a0c82017c21d0b1e00ac50e801d0076017c39680e1120a088412c86792c86115422d89cd0a8615bc28083cb01ee0bec1a5813314860e44017822503a20cfc50189f110024d0c3ef961f081a08e482240f780560612070c02b01c203dc25e40e1825a0382037c01d00be01bc5348050825b107c00e805f005606eca1b8051016229a2072c5c7074e009a071c8d702d1038620f801d00be00ac07080b702da4554028869f286e457a028c02d02120142070c41f005602c4a1b806f80be302401fc0130add00ae01f951300560ed411083ad076e079c08b92ef02ae047c03780e301ca04b40708feb034640ca096d02703463fa2072d04103463fd2071cff3034640fa070c153044a045c97780e30ae603840b681a3016e3eec547806b0e6600d44f981f281c3038c0a982591fda1ccc34f826f03e101be02181a1035646048ba918f036241dc509822501aa1ccc0a980350d3e07ca01fd51300560ed40da803f230e3fdc110804304b20edc0f3840f22fa46840d28287044a035487e829925de055c3f0907f023e00d41e2919c807f544c01583b504420eb412c83b703ce07949778157023e00fc0cf81fb207240bc82b905301da1ccc34f820d029900fe8218a6b24ce492494690d11426010c133822501aa00d4164402b883e002c1d680e1005a0ed40f3874d0386071c110856f0e42132c02b802b007e09ec0c4821d0a8a0034072403f805a1d340e1802b2a26507c0e38211165a0144b668259076e01bc09f8157113617344bb8979174615fc559803f143e24dc19b829b02da) (q (ReplayFast.packedGroup 6 0x4fb428b8b00800f016c01b80190036009c00c802f003200dc1be80af2a6e006401e800b006e0df4396804d04b6151c05a82010066036c05680072212422c022808f00820244112943110a2007c400959d0ee60d02020c35d0d3e1a6c0438051241100f60058019003602cca399459005f151c0174037806a0072005c12706fa00640058b37006e006400d9799288900de00580350032006c02f802f004f51cc59b400b8032006c1ec8035009a0df41da98152b16002c01e84cd05d2014c08d83390662018a00cc02106fa00a4005872d009a006c0138de706fe013c0248041076a507c9c781ef03ce02fc3a681c7006e01d415598471d8a284409f815d143e10242e682bd126e086c01c801905ae05e48b4404180520df402780490016013400d802706fe010405984b72d0a05a2027c01d06fa00a4005837f009a013c02083b5283e4e3cb74930d04160854508815d2d9a0b6c22d843707e9013e026801b004e06ec1be80290016379c1bf804f076a507c05f837b006e095466293452ce6354450f8318809f032425b96851259010676284432c12333a00dc37d003600a4027801b0043107c014401b803622041be83a506fe013401a800b00420edcb579815076a02e4ace81e700822ff4029806f0efd014e13983771df1008600d888106fa00d400583a500a5006e001801b1dd600840f3837d02ae0e9402696e9001606c4165401b806a006c001837d074a0dfc02696ef24ee002c1e082cb0ac20bf200dc00306fa002c1d2837f009a006c16c80c88037152c098838b00ba0b2c10e81dd003619d4608405dad5a01fc11e80f280a75164017404f8006002a026c0350215010e2a38a1c806b107c00040218ada0002008c0490775003e0898001806a166400780a7036600d4014958b038206fc0008049040605a42a4802106fa0f443ce80110e56611c1878379165a058c05582270ad207a2008c0350052003c0538eeb2e220d0c0218100801f000401a820300120134008838b06be003a026c001006a0124026859902d1013601a80291dd600040e0820300120dfcb56854f2b160ed4b888597037e012411595450042013c4e183d100ba013416697ed098a0ca41d2840700a60194040873304ce4a3482b925d03b60d32040c3e102c901963ae838c80a700a477597112b160a3c13982070ad2270c1f4877f04a2099c112834c800300d40008055005206fc0e083eb01165c44029837d06fe0ed43a696cd046e12942a783d10a96019418584c50c320b340e4406587a200a404284290796013410882cc80a700243ce94a506aa1b743a682f900b6216454d81b70615010e1d68034800301540538001001100d601a832b006a093401a8011014e00241c5802902e2153c1bf80bb008e14b4294945906be04840ee822b009203e201ac02928b2022401781d7006a011c2a780652cb60e341b8835f005e075c00483ab070a249cb928042806b0224017808903ae15c41d589270a9e0d7c023816900ca014cb2d9677071a295407e81432e162cdcaa98035044a0c6c040808d02f6012c46a91f2811300a4b1f8046810f44f40c891dc804306e40d7802081033cd44618191032a3c1a033c94b18d1012e0fe8820805f00bc0334039844a05ba01bc37b0c8a192c28a4029807200141af8037000a05fc00480a7076e021c04095152ae60514014802300aa088c0254087aa2600da01cc3ad006f001402380390316075c0308009000a0e9401b406182b606cc03082dd064e101201cc005008e00e409780392c12021c0509537000a0eac023808904920d7c071408982c20154044853c810f001402380392c12028400483e5045a0e9a01cc039010e00140538008810f00e40028097008e13e404383a50021025e01c80050132004201cd537012e029401c8009014200142ce809907560ea4032825f097a29a408880530ad20d4201cc097001200e42e280a280730e9401c40a586be0012051c0a102aa0dea04bc1b3000a011c051815b012e29541ad40a3800a0284a9b804706be0eac5348053019502669c283a50c8a192c05085150101001604c80a501460012052c0a50132153426184bb0db65824937899705de002402d94a501860b2a002c099000a075a052c4390439028e1be82ef0146075c6a880c0814702c4060409d81920eac59b408f82920504884408b8006535c00440878fd6084a017c02f01be3f540ca91088103045c151407980f604ec07383eb12ee03d4559857f00ef111c01340738376040a033c067115501be2ba82ca80d3402c8dd82852391016e1c2805a80cf21fc3a04061836609d416e405b86fe002202cc3850011014607582e680830d140478204806f0044a3c402b985e00446184015849e0e0417e85632a39002600483ad00560024bac879d0442151c01b854f06be07040df81e7076e0ed40208015002f1d3400b4015acbe0054252805480835f9c0e081bf04b2079c1db83b5008202e403381070692086400b8b4300aa091a020d58b076e60541da83d900222cb401e84cd039a052c01a80d1008201440a889af034e447c89f81352251014602880590ad2326a02cc11b037a2fd40888817040501465bd811b1725010653581e9151a49249468733197100de01580092b160874220938f283e15242a381e7076e60541da9759006e047c5089555027e) (ReplayFast.packedGroup 5 0xa200bc017083e000400bc055003600a400b802d003b10042b740178006005c0188008802f007400d8003002e3544014837d000e527c1d4836f0e9a15bc014872106e602c41b3890c802f006c00e805b006e005c0138ec5007a00ea01bc01d003600dc01d805b004e00f614a8318806f006c014800300b60074b1e8ec50d3a0874131800b123600dc08a83b107be04f201bc1b30dfa092caa2807313ed006e00d83710012100402d86810ebe1d9c15682b703c6081200dc01d02d6000c003800906aa0c440418cc708020eeca06801b036a1f0c62c40338ade00a2017c1052c45006e1888129026d000e01780030036005400d80090052152423e402f80060002016c05b003e0882001c00303ce107c045805e8007107c02d801d00be000c1a5872300120eec0d982bf294a0184187832f01a65ee43e3932a802b0b2c0dd8014800b0014066800b801600fc0024017921a54dc534400b8906001400b800b00be01240ff856f080205a42a3800906fe5514003872109ae17c40c180cf005a0904062872d0a86110402b812307520e44017858504c2124c0219537006a00ac0198b4c806b2bac5c1847f077e2f72019c02b023609f2015c02b16023154a5b8bfe805f0e4426b872d0882085c0178493235e424402191d323920b5ca9b8069007100be2418c0900ce119ca9b896b0b0651542bf8068801700142a1854700b6017c017803300120134003836d00360ea43a685f1001620743af820508fe0b0c6fb82f680171c8438f800a8067017c1be847d01c900be00e801709061a7c0334005802e120c002854900660b2c0dd88270a1a522cb29803507ba00dc27b95f7058200ba01bd44500960bf201ac0090036059c04e403380660024003800906e20012019c37d000a152400b847d00630d54017c3a70191005e1d6801f001200bc00b8343006200147759711020100c600f80090a8611f402f4017802e017c00b802f003e4e3c1f58483000a5d642a483b50061005e017801f00124e3ca0f83eb0872120c1da8033000a5c441db805b2d5e05cca5a801705f24c940a3846a806715bc017c1e7005e007c16594b3001100be0f3801f001252cc25d801f001208b400f82e9073a0e22013c75f013d007e1d68006801709e4188824b026e0c5c18c40078036013400c80350016001c1db83d9283e0ed40f3837d015e1d3416d805b2d5e007c0e28027039607dc23d81c30f86151c5468310804f1cb42a38b5f0f86499c8688f9b243a492412e814e803f0ed402d81e70e9a0df41db80af009a2db42a396af13862d7c3e183b92282499c8688f9b0efe4a3490e80dd24920504112825d01b6))) (q (ReplayFast.packedGroup 4 0x60c2a78199046615bc23d84d700263b1400281f50e9a0e4448d85f1004d008e00b801d0052007c03f807b01e20484011873d008e0874b1e801d0052007c00b807b01e2008c03f81210e7a011c01984d70042002400c83a9001a0e44001807d035a084402481ff2a8a17c439680051236009e01580350376282c013402b800623dc0dd80730055008e00e80170042002400c83a905a200a4035856e8043005c00e80490052007cb1e800303660df40f0401f802e545c076854f005a08fc2b7401d819a00a200dc01b00120dbc00c401b8042192c00b801d03660b4c00f801b0e5a192c006801700060124200806d06aa02a411782430076290c0c482f90dba05cc09c8143007203a448240218ca2192c00b8020803f006c006801e8043026c02c401f8c96005c01683ad00920d54054822f017e05d200dc0170092192c32280d70035007607d8092801b008400f80031aa20034388801d036600dc01e962302c200bc04a802300fe031a01ec711033615fca1b818e806f00340018076803b00340038008801b003405880030785003601480cd006e0ea400e80170012527c1b7874d0a8a003201bc0031aa2007c48480050439007e00197e9271e007c004803707c652cc1d38078806f007c00a403186aa0052013c66100ce217401c401b80be) (q (ReplayFast.packedGroup 2 0xbe2005c5470009000e0038003074e002c0038009001e00c2005c0170021001e0038003074e0dc4002c05b003a005c0358017003a00a4002801b001a08742b784010026073c0058009005a28a400c81a900e1001600e8029003e58f4396800d002e000c0248021001200641d4836d00464c3c05e820f004a) (ReplayFast.packedGroup 1 0x38003000a002c0008014800b016c0f383b5002e00143ce800902e61d340e18a9b2e22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39189 : (runProg 6 (evenMask 217) (s39189,get4 s39189 0) p39189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h94 h96 h103 h106 h109 h110 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39189 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,Z6935,(R u1 Z7 1)⟩,⟨Z940,(R Z4472 u103 103),Z7486,Z940⟩,⟨Z1815,Z5322,Z1815,Z1815⟩,⟨Z2692,Z5958,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z171 68),Z3795,Z7066,(R u68 Z171 68)⟩,⟨Z1125,Z4609,Z7774,Z1125⟩,⟨Z2003,(R Z5443 u103 103),Z2003,Z2003⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6246,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4147 u103 103),Z7188,(R u65 Z418 65)⟩,⟨Z1349,Z5081,Z1349,Z1349⟩,⟨Z2233,Z5555,Z2233,Z2233⟩,⟨(R u121 Z2977 121),Z6678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4288,Z7344,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5197 u87 87) u103 103),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2472,(R Z5734 u103 103),Z2472,Z2472⟩,⟨Z3339,Z6821,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z6965,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4502,Z7567,(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z5356,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,Z6018,Z2714,Z2714⟩⟩,⟨⟨Z225,Z3839,Z7088,Z225⟩,⟨(R u96 Z1219 96),Z4665,Z7830,(R u96 Z1219 96)⟩,⟨Z2072,(R Z5469 u106 106),Z2072,Z2072⟩,⟨Z2882,Z6330,Z2882,Z2882⟩⟩,⟨⟨(R Z490 u106 106),Z4170,Z7219,(R Z490 u106 106)⟩,⟨Z1381,Z5108,Z1381,Z1381⟩,⟨Z2264,Z5582,Z2264,Z2264⟩,⟨(R u121 Z3028 121),Z6735,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4326 u103 103),Z7389,(R u15 Z720 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5224 u87 87) u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5768 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z6860,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3708,Z7004,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4544 u103 103),Z7641,(R u53 Z1027 53)⟩,⟨Z1924,(R Z5377 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z6094,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3879,Z7122,(R u15 Z301 15)⟩,⟨(R u121 Z1268 121),Z4698,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5496,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2918 57),Z6442,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4205 u87 87),Z7262,(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R Z5142 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2294 u106 106),Z5673,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3094,Z6761,Z3094,Z3094⟩⟩,⟨⟨(R u96 Z804 96),Z4364,Z7425,(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),(R (R Z5261 u87 87) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z5798,Z2602,Z2602⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3761,Z7040,(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),(R Z4575 u106 106),Z7697,(R Z1098 u30 30)⟩,⟨(R u110 Z1964 110),Z5405,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2759 53),Z6158,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3958,Z7160,(R u4 Z352 4)⟩,⟨(R Z1314 u30 30),(R Z5058 u87 87),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2207,(R (R Z5532 u103 103) u106 106),Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6581,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4244 u87 87),Z7302,(R u68 Z587 68)⟩,⟨Z1447,Z5173,Z1447,Z1447⟩,⟨(R u15 Z2410 15),Z5703,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6785,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z887,Z4399,Z7458,Z887⟩,⟨Z1735,(R Z5294 u87 87),Z1735,Z1735⟩,⟨Z2648,Z5843,Z2648,Z2648⟩,⟨Z3550,Z6915,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z6940,(R u1 Z13 1)⟩,⟨Z958,Z4480,Z7493,Z958⟩,⟨(R u4 Z1822 4),Z5328,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z5974,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z176 1),Z3801,Z7071,(R u1 Z176 1)⟩,⟨Z1146,Z4616,Z7784,Z1146⟩,⟨Z2038,Z5450,Z2038,Z2038⟩,⟨(R u53 Z2818 53),Z6270,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4151 u106 106),Z7193,(R u65 Z427 65)⟩,⟨Z1363,Z5085,Z1363,Z1363⟩,⟨Z2238,Z5567,Z2238,Z2238⟩,⟨Z2999,Z6715,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z708 15),Z4297,Z7362,(R u15 Z708 15)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5205 u87 87),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u110 Z2481 110),(R Z5739 u103 103),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3353,Z6827,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,Z6974,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4517 u103 103),Z7576,(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z5360,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,Z6038,Z2718,Z2718⟩⟩,⟨⟨(R u14 Z243 14),Z3859,Z7096,(R u14 Z243 14)⟩,⟨Z1224,Z4674,Z7846,Z1224⟩,⟨(R Z2078 u103 103),Z5475,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2897,Z6358,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z512 15),Z4177,Z7229,(R u15 Z512 15)⟩,⟨Z1388,Z5112,Z1388,Z1388⟩,⟨Z2273,(R Z5656 u103 103),Z2273,Z2273⟩,⟨(R u121 Z3041 121),Z6740,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4333,Z7400,(R u15 Z724 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5230 u87 87),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5772 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3455,Z6876,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3715,Z7013,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4553 u106 106),Z7657,(R u53 Z1041 53)⟩,⟨(R Z1945 u46 46),Z5383,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),Z6118,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3883,Z7137,(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1276 121),Z4704,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z5503,Z2151,Z2151⟩,⟨(R u57 Z2926 57),Z6482,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4214 u87 87) u106 106),Z7275,(R u4 Z557 4)⟩,⟨(R u96 Z1426 96),(R Z5148 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u110 (R u109 Z2328 109) 110),Z5677,(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,⟨(R Z3101 u128 128),Z6768,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z833,(R Z4378 u103 103),Z7429,Z833⟩,⟨(R u65 Z1700 65),(R (R Z5266 u87 87) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z5803,Z2609,Z2609⟩,⟨Z3530,Z6901,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3776,Z7047,(R u68 Z159 68)⟩,⟨Z1103,(R Z4581 u106 106),Z7703,Z1103⟩,⟨(R u110 Z1970 110),Z5410,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2763 53),Z6178,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4125,Z7170,(R u68 Z366 68)⟩,⟨(R u94 Z1320 94),(R Z5064 u87 87),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2214,(R Z5538 u103 103),Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z6602,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z595,Z4253,Z7311,Z595⟩,⟨(R (R Z1472 u30 30) u61 61),Z5178,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5711 u103 103) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u64 Z3275 64),Z6790,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z899,Z4405,Z7463,Z899⟩,⟨Z1761,(R Z5301 u87 87),Z1761,Z1761⟩,⟨Z2661,Z5848,Z2661,Z2661⟩,⟨Z3566,Z6920,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z6946,(R u1 Z18 1)⟩,⟨(R Z968 u87 87),Z4490,Z7503,(R Z968 u87 87)⟩,⟨(R u4 Z1831 4),Z5334,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,Z5986,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z206 65),Z3808,Z7077,(R u65 Z206 65)⟩,⟨Z1155,Z4654,Z7798,Z1155⟩,⟨Z2051,(R Z5455 u103 103),Z2051,Z2051⟩,⟨(R u53 Z2822 53),Z6294,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,Z4161,Z7197,Z436⟩,⟨Z1369,Z5095,Z1369,Z1369⟩,⟨Z2242,Z5572,Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6719,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4302,Z7367,(R u15 Z712 15)⟩,⟨Z1564,(R (R Z5211 u87 87) u103 103),Z1564,Z1564⟩,⟨Z2487,(R Z5748 u103 103),Z2487,Z2487⟩,⟨Z3372,Z6836,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z6980,Z35⟩,⟨(R u68 Z1006 68),(R Z4530 u103 103),Z7586,(R u68 Z1006 68)⟩,⟨Z1871,(R Z5366 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6054,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z264,Z3866,Z7107,Z264⟩,⟨Z1235,Z4680,Z1235,Z1235⟩,⟨Z2082,Z5479,Z2082,Z2082⟩,⟨(R Z2906 u128 128),Z6390,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z529,Z4184,Z7239,Z529⟩,⟨Z1392,Z5129,Z1392,Z1392⟩,⟨Z2278,(R Z5661 u103 103),Z2278,Z2278⟩,⟨(R u64 Z3070 64),Z6746,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z730 15),Z4349,Z7408,(R u15 Z730 15)⟩,⟨(R u96 Z1640 96),(R (R Z5247 u87 87) u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2581,(R Z5777 u106 106),Z2581,Z2581⟩,⟨Z3465,Z6886,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3721,Z7020,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4563 u106 106),Z7664,(R u117 Z1059 117)⟩,⟨(R Z1950 u46 46),Z5388,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2751 117),Z6134,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3890,Z7142,(R u4 Z335 4)⟩,⟨Z1282,Z4714,Z1282,Z1282⟩,⟨Z2160,(R Z5522 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z6502,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4226 u87 87),Z7290,(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R Z5153 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u110 (R u109 Z2377 109) 110),Z5690,(R u110 (R u109 Z2377 109) 110),(R u110 (R u109 Z2377 109) 110)⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z849 65),(R Z4384 u106 106),Z7438,(R u65 Z849 65)⟩,⟨Z1715,(R (R Z5274 u87 87) u106 106),Z1715,Z1715⟩,⟨Z2623,Z5808,Z2623,Z2623⟩,⟨Z3536,Z6905,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3783,Z7055,(R u68 Z163 68)⟩,⟨(R u94 Z1110 94),Z4597,Z7715,(R u94 Z1110 94)⟩,⟨Z1984,Z5419,Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z6206,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4133,Z7177,(R u68 Z373 68)⟩,⟨Z1328,(R Z5070 u87 87),Z1328,Z1328⟩,⟨Z2220,(R Z5544 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2952 57),Z6622,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4265,Z7323,(R u109 Z645 109)⟩,⟨(R u94 Z1476 94),Z5183,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2454,(R (R Z5715 u103 103) u106 106),Z2454,Z2454⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6797,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨Z913,Z4410,Z7469,Z913⟩,⟨Z1765,(R Z5308 u87 87),Z1765,Z1765⟩,⟨Z2666,Z5858,Z2666,Z2666⟩,⟨Z3572,Z6925,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z6952,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4496,Z7531,(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5338,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2707,Z6002,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z213 65),Z3832,Z7083,(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),Z4661,Z7806,(R Z1203 u32 32)⟩,⟨Z2056,(R Z5462 u103 103),Z2056,Z2056⟩,⟨(R u64 Z2876 64),Z6314,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z456,Z4166,Z7203,Z456⟩,⟨Z1375,Z5100,Z1375,Z1375⟩,⟨Z2248,Z5577,Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z6728,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4308,Z7380,(R u15 Z716 15)⟩,⟨(R u63 Z1568 63),(R Z5218 u87 87),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u110 Z2495 110),(R Z5756 u106 106),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3385,Z6851,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z6989,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4538 u103 103),Z7602,(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5370 u103 103),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2732 53),Z6078,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,Z3875,Z7113,Z277⟩,⟨(R u57 Z1245 57),Z4688,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),Z5491,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2910 u128 128),Z6414,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z543,(R Z4194 u87 87),Z7245,Z543⟩,⟨Z1398,Z5134,Z1398,Z1398⟩,⟨(R Z2290 u106 106),(R Z5667 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3086,Z6751,Z3086,Z3086⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4356,Z7417,(R u15 (R u14 Z760 14) 15)⟩,⟨(R u96 Z1649 96),(R Z5255 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2598,(R Z5783 u106 106),Z2598,Z2598⟩,⟨Z3491,Z6890,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3729,Z7034,(R u4 Z150 4)⟩,⟨Z1076,(R Z4569 u106 106),Z7673,Z1076⟩,⟨(R u110 Z1959 110),Z5400,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2755 53),Z6146,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3914,Z7149,(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),Z4722,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2194,Z5527,Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z6526,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4237 u87 87),Z7298,(R u68 Z580 68)⟩,⟨Z1436,Z5159,Z1436,Z1436⟩,⟨Z2401,Z5698,Z2401,Z2401⟩,⟨(R u64 (R u63 Z3221 63) 64),Z6780,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨Z873,Z4394,Z7453,Z873⟩,⟨Z1724,(R Z5282 u87 87),Z1724,Z1724⟩,⟨Z2639,Z5838,Z2639,Z2639⟩,⟨Z3543,Z6910,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,Z7061,(R u68 Z167 68)⟩,⟨(R u94 Z1117 94),Z4604,Z7730,(R u94 Z1117 94)⟩,⟨Z1995,Z5426,Z1995,Z1995⟩,⟨(R u117 Z2789 117),Z6226,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z384,Z4142,Z7182,Z384⟩,⟨Z1338,Z5076,Z1338,Z1338⟩,⟨Z2224,(R Z5548 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2956 57),Z6646,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4273 u106 106),Z7337,(R u14 Z657 14)⟩,⟨Z1485,Z5190,Z1485,Z1485⟩,⟨(R u64 Z2462 64),(R Z5721 u103 103),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩,⟨⟨Z917,Z4414,Z7476,Z917⟩,⟨Z1799,(R Z5316 u103 103),Z1799,Z1799⟩,⟨Z2677,Z5869,Z2677,Z2677⟩,⟨Z3579,Z6930,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,Z6937,(R u1 Z8 1)⟩,⟨Z941,(R Z4473 u106 106),Z7489,Z941⟩,⟨(R Z1816 u103 103),Z5323,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2693,Z5962,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z172 68),Z3797,Z7068,(R u68 Z172 68)⟩,⟨Z1134,Z4612,Z7776,Z1134⟩,⟨Z2030,(R Z5444 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z6258,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4148 u103 103),Z7189,(R u65 Z421 65)⟩,⟨Z1351,Z5082,Z1351,Z1351⟩,⟨Z2234,Z5556,Z2234,Z2234⟩,⟨(R u121 Z2979 121),Z6682,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4289,Z7347,(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u94 Z1531 94),(R Z5201 u87 87),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u64 Z2473 64),(R Z5735 u103 103),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3341,Z6823,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z6966,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4505,Z7569,(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z5357,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z6022,Z2715,Z2715⟩⟩,⟨⟨Z228,Z3840,Z7089,Z228⟩,⟨Z1221,Z4666,Z7834,Z1221⟩,⟨Z2073,(R Z5470 u106 106),Z2073,Z2073⟩,⟨Z2891,Z6338,Z2891,Z2891⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4171,Z7220,(R (R Z491 u78 78) u106 106)⟩,⟨Z1384,Z5109,Z1384,Z1384⟩,⟨Z2265,Z5584,Z2265,Z2265⟩,⟨(R u121 Z3029 121),Z6736,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4329 u106 106),Z7390,(R u15 Z721 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5225 u87 87) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5769 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3451,Z6871,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3710,Z7006,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4545 u103 103),Z7652,(R u53 Z1032 53)⟩,⟨Z1925,(R Z5378 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2740 117),Z6106,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z304,Z3880,Z7123,Z304⟩,⟨(R u121 Z1270 121),Z4700,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5497,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2920 57),Z6450,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4206 u87 87),Z7265,(R u4 Z551 4)⟩,⟨(R u96 Z1421 96),(R Z5144 u103 103),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u110 (R u109 Z2322 109) 110),Z5674,(R u110 (R u109 Z2322 109) 110),(R u110 (R u109 Z2322 109) 110)⟩,⟨Z3098,Z6764,Z3098,Z3098⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4373,Z7426,(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5263 u87 87) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2603,Z5799,Z2603,Z2603⟩,⟨Z3501,Z6896,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,Z7042,(R u4 Z156 4)⟩,⟨Z1099,(R Z4577 u106 106),Z7699,Z1099⟩,⟨(R u110 Z1965 110),Z5406,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2760 53),Z6162,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3959,Z7161,(R u4 Z353 4)⟩,⟨(R u94 Z1315 94),(R Z5059 u87 87),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2210,(R Z5533 u103 103),Z2210,Z2210⟩,⟨(R u121 Z2944 121),Z6582,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4245 u87 87),Z7304,(R u68 Z589 68)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5174,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5705,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6786,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z888,Z4400,Z7459,Z888⟩,⟨Z1744,(R Z5295 u87 87),Z1744,Z1744⟩,⟨Z2649,Z5844,Z2649,Z2649⟩,⟨Z3551,Z6917,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z6941,(R u1 Z14 1)⟩,⟨(R Z964 u87 87),Z4485,Z7494,(R Z964 u87 87)⟩,⟨(R u4 Z1825 4),(R Z5329 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,Z5978,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z180 1),Z3803,Z7073,(R u1 Z180 1)⟩,⟨Z1151,Z4650,Z7785,Z1151⟩,⟨Z2040,Z5451,Z2040,Z2040⟩,⟨(R u53 Z2819 53),Z6274,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4152 u106 106),Z7194,(R u65 Z428 65)⟩,⟨Z1364,Z5086,Z1364,Z1364⟩,⟨Z2239,Z5568,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6716,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u15 Z709 15),Z4298,Z7363,(R u15 Z709 15)⟩,⟨(R u94 Z1544 94),(R Z5206 u87 87),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u110 Z2482 110),(R Z5741 u103 103),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3355,Z6830,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z6975,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4520 u103 103),Z7579,(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z5361,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6042,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z248 14),Z3860,Z7098,(R u14 Z248 14)⟩,⟨(R u96 Z1226 96),Z4676,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2079 u103 103),Z5476,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2898,Z6366,Z2898,Z2898⟩⟩,⟨⟨Z517,Z4178,Z7232,Z517⟩,⟨Z1389,Z5113,Z1389,Z1389⟩,⟨Z2274,(R Z5658 u103 103),Z2274,Z2274⟩,⟨(R Z3050 u127 127),Z6742,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u15 Z725 15),Z4344,Z7402,(R u15 Z725 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5231 u87 87),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5774 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,Z6881,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3716,Z7014,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4556 u106 106),Z7658,(R u53 Z1043 53)⟩,⟨(R Z1946 u46 46),Z5385,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),Z6121,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3884,Z7138,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1277 121),Z4710,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),Z5504,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2927 57),Z6486,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4217 u87 87),Z7280,(R u4 Z560 4)⟩,⟨(R u96 Z1427 96),(R Z5150 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z5678,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3102,Z6770,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),(R Z4380 u103 103),Z7431,(R u65 Z840 65)⟩,⟨Z1706,(R (R Z5268 u87 87) u106 106),Z1706,Z1706⟩,⟨Z2610,Z5804,Z2610,Z2610⟩,⟨Z3531,Z6902,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,Z7048,(R u68 Z160 68)⟩,⟨(R u94 Z1104 94),(R Z4582 u106 106),Z7707,(R u94 Z1104 94)⟩,⟨Z1973,Z5412,Z1973,Z1973⟩,⟨(R u117 Z2780 117),Z6182,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4126,Z7173,(R u68 Z367 68)⟩,⟨(R u94 Z1325 94),(R Z5066 u87 87),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2215,(R Z5539 u103 103),Z2215,Z2215⟩,⟨(R u57 Z2949 57),Z6606,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z599,Z4254,Z7315,Z599⟩,⟨(R Z1473 u61 61),Z5179,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5712 u103 103) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u64 Z3276 64),Z6791,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z903,Z4406,Z7465,Z903⟩,⟨(R Z1762 u106 106),(R Z5303 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,Z5850,Z2662,Z2662⟩,⟨Z3568,Z6921,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z6948,(R u65 Z20 65)⟩,⟨(R Z969 u87 87),Z4491,Z7506,(R Z969 u87 87)⟩,⟨(R u4 Z1833 4),Z5335,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,Z5993,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z207 65),Z3809,Z7079,(R u65 Z207 65)⟩,⟨Z1182,Z4656,Z7800,Z1182⟩,⟨Z2052,(R Z5458 u103 103),Z2052,Z2052⟩,⟨(R u117 Z2833 117),Z6298,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,Z4162,Z7199,Z440⟩,⟨Z1370,Z5096,Z1370,Z1370⟩,⟨Z2243,Z5573,Z2243,Z2243⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6722,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u15 Z713 15),Z4304,Z7372,(R u15 Z713 15)⟩,⟨(R u15 Z1565 15),(R (R Z5212 u87 87) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2489,(R Z5750 u103 103),Z2489,Z2489⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z6983,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4533 u103 103),Z7597,(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5367 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z6058,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z270,Z3868,Z7109,Z270⟩,⟨(R u57 Z1239 57),Z4682,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R Z2907 u128 128),Z6394,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z535,(R Z4189 u87 87),Z7241,Z535⟩,⟨Z1393,Z5131,Z1393,Z1393⟩,⟨Z2285,(R Z5663 u106 106),Z2285,Z2285⟩,⟨(R u64 Z3071 64),Z6748,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4350,Z7411,(R u15 Z731 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5248 u87 87) u106 106),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2582,(R Z5779 u106 106),Z2582,Z2582⟩,⟨Z3486,Z6887,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3722,Z7024,(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z4564 u106 106),Z7665,(R u117 Z1067 117)⟩,⟨Z1951,Z5397,Z1951,Z1951⟩,⟨(R (R u117 Z2752 117) u125 125),Z6138,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z339 4),Z3891,Z7143,(R u4 Z339 4)⟩,⟨Z1288,Z4715,Z1288,Z1288⟩,⟨(R Z2161 u46 46),Z5523,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2932 121),Z6510,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4230 u87 87),Z7294,(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),(R Z5154 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u110 (R u109 Z2382 109) 110),Z5691,(R u110 (R u109 Z2382 109) 110),(R u110 (R u109 Z2382 109) 110)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),Z6776,(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨Z859,Z4386,Z7439,Z859⟩,⟨Z1718,(R (R Z5275 u87 87) u106 106),Z1718,Z1718⟩,⟨Z2634,Z5809,Z2634,Z2634⟩,⟨Z3538,Z6906,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,Z7056,(R u68 Z164 68)⟩,⟨(R u94 Z1113 94),Z4598,Z7718,(R u94 Z1113 94)⟩,⟨Z1986,(R Z5421 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2784 117),Z6210,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4134,Z7179,(R u68 Z377 68)⟩,⟨Z1330,(R Z5071 u87 87),Z1330,Z1330⟩,⟨Z2221,(R Z5545 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2953 57),Z6630,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4266,Z7332,(R (R Z646 u78 78) u79 79)⟩,⟨(R u94 Z1478 94),Z5185,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2459,(R Z5718 u103 103),Z2459,Z2459⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨Z914,Z4411,Z7471,Z914⟩,⟨Z1782,(R Z5310 u87 87),Z1782,Z1782⟩,⟨Z2667,Z5860,Z2667,Z2667⟩,⟨Z3574,Z6926,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z6956,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4498,Z7534,(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z5352 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,Z6006,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z214 65),Z3833,Z7084,(R u65 Z214 65)⟩,⟨Z1205,Z4662,Z7810,Z1205⟩,⟨Z2068,(R Z5464 u106 106),Z2068,Z2068⟩,⟨(R u64 Z2877 64),Z6318,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4167,Z7206,(R u14 Z459 14)⟩,⟨Z1376,Z5103,Z1376,Z1376⟩,⟨Z2253,Z5578,Z2253,Z2253⟩,⟨(R u57 Z3014 57),Z6729,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4314,Z7383,(R u15 Z717 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5219 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2498,(R Z5757 u106 106),Z2498,Z2498⟩,⟨Z3422,Z6853,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,Z7001,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4540 u103 103),Z7603,(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R Z5371 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),Z6081,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,Z7115,(R Z279 u78 78)⟩,⟨(R u57 Z1248 57),Z4693,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5492,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2911 u128 128),Z6418,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4196 u87 87),Z7258,(R Z544 u79 79)⟩,⟨Z1404,Z5135,Z1404,Z1404⟩,⟨(R Z2291 u106 106),(R Z5668 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3087,Z6755,Z3087,Z3087⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4358,Z7418,(R u15 (R u14 Z762 14) 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5256 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2599,(R Z5784 u106 106),Z2599,Z2599⟩,⟨Z3493,Z6892,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3730,Z7037,(R u4 Z151 4)⟩,⟨Z1082,(R Z4570 u106 106),Z7675,Z1082⟩,⟨(R u110 Z1961 110),Z5401,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2756 53),Z6149,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3915,Z7150,(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),Z4723,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2196,Z5528,Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z6570,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4238 u87 87),Z7299,(R u68 Z581 68)⟩,⟨(R u96 Z1438 96),Z5161,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 Z2407 63),Z5699,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6781,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z879,Z4396,Z7454,Z879⟩,⟨Z1726,(R Z5283 u87 87),Z1726,Z1726⟩,⟨Z2645,Z5839,Z2645,Z2645⟩,⟨Z3546,Z6911,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3791,Z7062,(R u68 Z168 68)⟩,⟨(R u94 Z1119 94),Z4605,Z7769,(R u94 Z1119 94)⟩,⟨Z1998,Z5427,Z1998,Z1998⟩,⟨Z2805,Z6234,Z2805,Z2805⟩⟩,⟨⟨Z387,Z4143,Z7183,Z387⟩,⟨Z1341,(R Z5077 u103 103),Z1341,Z1341⟩,⟨Z2225,(R Z5549 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2973 121),Z6654,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4274 u106 106),Z7338,(R u14 Z663 14)⟩,⟨(R Z1499 u125 125),(R Z5193 u87 87),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2463,(R Z5722 u103 103),Z2463,Z2463⟩,⟨Z3333,Z6813,Z3333,Z3333⟩⟩,⟨⟨Z924,Z4416,Z7477,Z924⟩,⟨Z1805,(R Z5317 u106 106),Z1805,Z1805⟩,⟨Z2679,Z5953,Z2679,Z2679⟩,⟨Z3581,Z6932,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3589,Z6938,(R u1 Z10 1)⟩,⟨Z942,(R Z4474 u106 106),Z7490,Z942⟩,⟨(R Z1817 u103 103),Z5324,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2694,Z5966,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z173 68),Z3799,Z7069,(R u68 Z173 68)⟩,⟨Z1135,Z4613,Z7779,Z1135⟩,⟨Z2032,Z5447,Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z6262,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4149 u106 106),Z7190,(R u65 Z422 65)⟩,⟨Z1355,Z5083,Z1355,Z1355⟩,⟨Z2236,Z5557,Z2236,Z2236⟩,⟨(R u121 Z2981 121),Z6702,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4290,Z7348,(R u15 Z706 15)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z5203 u87 87),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u64 Z2474 64),(R Z5736 u103 103),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3351,Z6824,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z6968,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4506,Z7573,(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),Z5358,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,Z6030,Z2716,Z2716⟩⟩,⟨⟨(R u14 Z236 14),Z3841,Z7092,(R u14 Z236 14)⟩,⟨(R u96 Z1222 96),Z4668,Z7835,(R u96 Z1222 96)⟩,⟨Z2076,(R Z5471 u106 106),Z2076,Z2076⟩,⟨Z2892,Z6342,Z2892,Z2892⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4174,Z7221,(R (R Z492 u78 78) u106 106)⟩,⟨Z1385,Z5110,Z1385,Z1385⟩,⟨Z2267,(R (R Z5653 u103 103) u106 106),Z2267,Z2267⟩,⟨(R u121 Z3039 121),Z6737,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4330 u106 106),Z7398,(R u15 Z722 15)⟩,⟨(R u96 Z1580 96),(R Z5228 u87 87),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5770 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,Z6872,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3712,Z7009,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4546 u103 103),Z7654,(R u53 Z1036 53)⟩,⟨Z1931,(R Z5379 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z6110,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3881,Z7125,(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1271 121),Z4701,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,Z5499,Z2138,Z2138⟩,⟨(R u57 Z2921 57),Z6462,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4209 u87 87) u103 103),Z7266,(R u4 Z554 4)⟩,⟨Z1424,(R Z5145 u103 103),Z1424,Z1424⟩,⟨(R u110 (R u109 Z2323 109) 110),Z5675,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨(R Z3099 u128 128),Z6766,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z811,Z4374,Z7427,Z811⟩,⟨(R u65 Z1694 65),(R (R Z5264 u87 87) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z5800,Z2607,Z2607⟩,⟨Z3505,Z6898,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,Z7044,(R u4 Z157 4)⟩,⟨(R Z1100 u30 30),(R Z4578 u106 106),Z7700,(R Z1100 u30 30)⟩,⟨Z1966,Z5408,Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z6170,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4121 u87 87),Z7164,(R u68 Z361 68)⟩,⟨Z1316,(R Z5061 u87 87),Z1316,Z1316⟩,⟨Z2212,(R Z5535 u103 103),Z2212,Z2212⟩,⟨(R (R u121 Z2945 121) u125 125),Z6590,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4246 u87 87),Z7305,(R u68 Z590 68)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5175,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2418 63),(R (R Z5708 u103 103) u106 106),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6787,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z890,Z4402,Z7461,Z890⟩,⟨Z1750,(R Z5296 u87 87),Z1750,Z1750⟩,⟨Z2658,Z5845,Z2658,Z2658⟩,⟨Z3563,Z6918,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z6943,(R u1 Z15 1)⟩,⟨(R Z966 u87 87),Z4486,Z7499,(R Z966 u87 87)⟩,⟨(R u4 Z1827 4),(R Z5330 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,Z5981,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z182 1),Z3805,Z7074,(R u1 Z182 1)⟩,⟨Z1152,Z4652,Z7788,Z1152⟩,⟨Z2042,Z5452,Z2042,Z2042⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6282,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4153,Z7195,(R u65 Z430 65)⟩,⟨Z1367,Z5088,Z1367,Z1367⟩,⟨Z2240,Z5569,Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z6717,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4299,Z7364,(R u15 Z710 15)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z5208 u87 87),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u110 Z2484 110),(R Z5745 u103 103),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3357,Z6831,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,Z6976,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4528 u103 103),Z7582,(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R (R Z5363 u103 103) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z6046,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z251,Z3861,Z7099,Z251⟩,⟨(R u96 Z1228 96),Z4678,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2080 u103 103),Z5477,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2901,Z6370,Z2901,Z2901⟩⟩,⟨⟨Z522,Z4181,Z7235,Z522⟩,⟨Z1390,(R Z5127 u103 103),Z1390,Z1390⟩,⟨Z2275,(R Z5659 u103 103),Z2275,Z2275⟩,⟨Z3052,Z6743,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z728 15),Z4345,Z7405,(R u15 Z728 15)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5232 u87 87),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2560,(R Z5775 u106 106),Z2560,Z2560⟩,⟨Z3458,Z6884,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3718,Z7016,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4561 u106 106),Z7660,(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),Z5386,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2747 117),Z6122,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3885,Z7139,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1279 121),Z4712,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2158 u46 46),Z5506,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2928 57),Z6497,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4218 u87 87),Z7281,(R u4 Z561 4)⟩,⟨Z1429,(R Z5151 u106 106),Z1429,Z1429⟩,⟨(R (R u109 Z2347 109) u125 125),Z5687,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R Z3103 u128 128),Z6772,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4381 u106 106),Z7432,(R u65 Z843 65)⟩,⟨Z1712,(R (R Z5270 u87 87) u106 106),Z1712,Z1712⟩,⟨Z2611,Z5805,Z2611,Z2611⟩,⟨Z3533,Z6903,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,Z7050,(R u68 Z161 68)⟩,⟨Z1105,(R Z4584 u106 106),Z7709,Z1105⟩,⟨Z1981,Z5413,Z1981,Z1981⟩,⟨(R u117 Z2781 117),Z6190,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4129,Z7175,(R u68 Z371 68)⟩,⟨(R u94 Z1326 94),(R Z5067 u87 87),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2216,(R Z5540 u103 103),Z2216,Z2216⟩,⟨(R u57 Z2950 57),Z6610,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4257,Z7317,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u94 Z1474 94),Z5180,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u109 Z2428 109),(R (R Z5713 u103 103) u106 106),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u64 Z3278 64),Z6793,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z908,Z4407,Z7466,Z908⟩,⟨(R Z1763 u106 106),(R Z5305 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,Z5854,Z2663,Z2663⟩,⟨Z3569,Z6923,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z6950,(R u65 Z21 65)⟩,⟨Z970,Z4493,Z7513,Z970⟩,⟨(R u4 Z1834 4),Z5336,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,Z5994,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z208 65),Z3823,Z7080,(R u65 Z208 65)⟩,⟨Z1186,Z4658,Z7803,Z1186⟩,⟨Z2054,(R Z5460 u103 103),Z2054,Z2054⟩,⟨(R (R (R Z2857 u87 87) u103 103) u127 127),Z6302,(R (R (R Z2857 u87 87) u103 103) u127 127),(R (R (R Z2857 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z446 14),Z4164,Z7200,(R u14 Z446 14)⟩,⟨Z1373,Z5098,Z1373,Z1373⟩,⟨Z2245,Z5574,Z2245,Z2245⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6725,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u15 Z714 15),Z4305,Z7377,(R u15 Z714 15)⟩,⟨(R u63 Z1566 63),(R Z5215 u87 87),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u110 Z2491 110),(R Z5754 u106 106),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z6985,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4534 u103 103),Z7599,(R u68 Z1010 68)⟩,⟨(R Z1893 u45 45),(R Z5368 u103 103),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2728 53),Z6070,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,Z7110,(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),Z4685,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5489,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,Z6402,Z2908,Z2908⟩⟩,⟨⟨(R Z540 u79 79),(R Z4190 u87 87),Z7242,(R Z540 u79 79)⟩,⟨Z1394,Z5132,Z1394,Z1394⟩,⟨Z2287,(R Z5665 u106 106),Z2287,Z2287⟩,⟨Z3072,Z6749,Z3072,Z3072⟩⟩,⟨⟨Z758,Z4353,Z7412,Z758⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5251 u87 87),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2585,(R Z5780 u106 106),Z2585,Z2585⟩,⟨Z3488,Z6888,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3725,Z7025,(R u4 Z148 4)⟩,⟨(R u117 Z1069 117),(R Z4565 u106 106),Z7670,(R u117 Z1069 117)⟩,⟨(R u110 Z1952 110),Z5398,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2753,Z6142,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z340 4),Z3892,Z7145,(R u4 Z340 4)⟩,⟨Z1291,Z4716,Z1291,Z1291⟩,⟨(R Z2162 u46 46),Z5525,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2933 121),Z6514,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4233 u87 87),Z7295,(R u68 Z574 68)⟩,⟨(R u96 Z1433 96),(R Z5155 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u110 Z2388 110),Z5693,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u110 (R u94 Z3203 94) 110),Z6777,(R u110 (R u94 Z3203 94) 110),(R u110 (R u94 Z3203 94) 110)⟩⟩,⟨⟨Z864,Z4388,Z7441,Z864⟩,⟨Z1720,(R Z5278 u87 87),Z1720,Z1720⟩,⟨Z2635,Z5812,Z2635,Z2635⟩,⟨Z3539,Z6908,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,Z7057,(R u68 Z165 68)⟩,⟨Z1114,Z4600,Z7720,Z1114⟩,⟨Z1988,Z5424,Z1988,Z1988⟩,⟨(R u117 Z2785 117),Z6214,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4136,Z7180,(R u68 Z378 68)⟩,⟨(R u94 Z1331 94),Z5073,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2222,(R Z5546 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z6634,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4268,Z7334,(R u14 Z653 14)⟩,⟨(R u94 Z1479 94),Z5187,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u64 Z2460 64),(R Z5719 u103 103),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3321,Z6803,Z3321,Z3321⟩⟩,⟨⟨Z915,Z4412,Z7472,Z915⟩,⟨Z1787,Z5313,Z1787,Z1787⟩,⟨Z2668,Z5864,Z2668,Z2668⟩,⟨Z3575,Z6927,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z6962,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4499,Z7536,(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5353 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,Z6009,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z218 65),Z3835,Z7086,(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),Z4663,Z7815,(R Z1207 u32 32)⟩,⟨Z2070,(R Z5466 u106 106),Z2070,Z2070⟩,⟨Z2878,Z6322,Z2878,Z2878⟩⟩,⟨⟨(R Z487 u78 78),Z4168,Z7212,(R Z487 u78 78)⟩,⟨Z1377,(R Z5105 u106 106),Z1377,Z1377⟩,⟨Z2254,Z5579,Z2254,Z2254⟩,⟨(R u57 Z3015 57),Z6733,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4322,Z7385,(R u15 Z718 15)⟩,⟨(R u15 Z1570 15),(R Z5220 u87 87),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2505 u128 128),(R Z5758 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3425,Z6854,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,Z7002,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4541 u103 103),Z7634,(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5375 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6082,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,Z7116,(R Z280 u78 78)⟩,⟨(R u57 Z1254 57),Z4696,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z5494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),Z6422,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4197 u87 87),Z7259,(R Z545 u79 79)⟩,⟨(R Z1415 u32 32),(R (R Z5138 u103 103) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2292 u106 106),(R Z5669 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3092,Z6758,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z771 14),Z4361,Z7420,(R u14 Z771 14)⟩,⟨Z1659,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1659,Z1659⟩,⟨Z2600,(R Z5786 u106 106),Z2600,Z2600⟩,⟨Z3495,Z6893,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,Z7038,(R u4 Z152 4)⟩,⟨Z1088,(R Z4573 u106 106),Z7679,Z1088⟩,⟨Z1962,Z5403,Z1962,Z1962⟩,⟨(R u53 Z2757 53),Z6150,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3930 u103 103),Z7155,(R u4 Z347 4)⟩,⟨Z1312,Z4724,Z1312,Z1312⟩,⟨Z2198,Z5529,Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z6574,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4241 u87 87),Z7300,(R u68 Z583 68)⟩,⟨(R u96 Z1439 96),Z5163,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2408 15),Z5700,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6782,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨Z882,Z4397,Z7455,Z882⟩,⟨Z1729,(R Z5292 u87 87),Z1729,Z1729⟩,⟨Z2646,Z5840,Z2646,Z2646⟩,⟨Z3547,Z6912,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3792,Z7063,(R u68 Z169 68)⟩,⟨(R u94 Z1120 94),Z4607,Z7771,(R u94 Z1120 94)⟩,⟨Z2001,Z5428,Z2001,Z2001⟩,⟨Z2806,Z6238,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),Z4144,Z7185,(R u1 Z389 1)⟩,⟨Z1346,(R Z5078 u106 106),Z1346,Z1346⟩,⟨Z2228,Z5552,Z2228,Z2228⟩,⟨(R u121 Z2974 121),Z6662,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4285,Z7340,(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5194 u87 87),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u64 Z2464 64),(R Z5723 u103 103),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3335,Z6818,Z3335,Z3335⟩⟩,⟨⟨Z930,(R Z4469 u103 103),Z7480,Z930⟩,⟨(R Z1813 u103 103),Z5318,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2690,Z5954,Z2690,Z2690⟩,⟨Z3582,Z6933,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z6939,(R u1 Z12 1)⟩,⟨Z952,Z4478,Z7492,Z952⟩,⟨Z1818,Z5325,Z1818,Z1818⟩,⟨Z2697,Z5970,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z174 68),Z3800,Z7070,(R u68 Z174 68)⟩,⟨Z1137,Z4614,Z7782,Z1137⟩,⟨Z2033,Z5448,Z2033,Z2033⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6266,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4150 u106 106),Z7191,(R u65 Z424 65)⟩,⟨Z1358,Z5084,Z1358,Z1358⟩,⟨Z2237,Z5566,Z2237,Z2237⟩,⟨(R Z2998 u106 106),Z6714,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z707 15),Z4294,Z7350,(R u15 Z707 15)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5204 u87 87),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R Z2476 u46 46),(R Z5738 u103 103),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3352,Z6826,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z6973,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4513 u103 103) u106 106),Z7575,(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z5359,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,Z6034,Z2717,Z2717⟩⟩,⟨⟨(R u14 Z237 14),Z3854,Z7093,(R u14 Z237 14)⟩,⟨(R u96 Z1223 96),Z4673,Z7840,(R u96 Z1223 96)⟩,⟨(R Z2077 u103 103),Z5474,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2895,Z6350,Z2895,Z2895⟩⟩,⟨⟨Z493,Z4175,Z7224,Z493⟩,⟨Z1386,Z5111,Z1386,Z1386⟩,⟨Z2268,(R Z5654 u103 103),Z2268,Z2268⟩,⟨(R u121 Z3040 121),Z6739,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4332 u106 106),Z7399,(R u15 Z723 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5229 u87 87),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5771 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3454,Z6875,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3713,Z7010,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4548 u103 103),Z7655,(R u53 Z1038 53)⟩,⟨Z1937,(R Z5380 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2742 117),Z6114,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3882,Z7126,(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1274 121),Z4702,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,Z5500,Z2145,Z2145⟩,⟨(R u57 Z2922 57),Z6470,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4212 u87 87) u103 103),Z7269,(R u4 Z555 4)⟩,⟨(R u96 Z1425 96),(R Z5146 u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z5676,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨(R Z3100 u128 128),Z6767,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4376,Z7428,(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z5265 u87 87) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z5802,Z2608,Z2608⟩,⟨Z3527,Z6899,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,Z7046,(R u4 Z158 4)⟩,⟨(R Z1101 u30 30),(R Z4579 u106 106),Z7702,(R Z1101 u30 30)⟩,⟨(R u110 Z1968 110),Z5409,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2762 53),Z6174,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4122 u87 87),Z7165,(R u68 Z365 68)⟩,⟨(R u94 Z1319 94),(R (R Z5063 u87 87) u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2213,(R Z5537 u103 103),Z2213,Z2213⟩,⟨Z2946,Z6594,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z592 68),(R Z4248 u87 87),Z7309,(R u68 Z592 68)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5176,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u15 Z2419 15),(R (R Z5710 u103 103) u106 106),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6788,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z897,Z4404,Z7462,Z897⟩,⟨(R Z1760 u106 106),(R Z5299 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,Z5847,Z2660,Z2660⟩,⟨Z3564,Z6919,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,Z6944,(R u1 Z17 1)⟩,⟨Z967,Z4487,Z7501,Z967⟩,⟨(R u4 Z1828 4),Z5333,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z5982,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7076,(R u65 Z202 65)⟩,⟨Z1153,Z4653,Z7797,Z1153⟩,⟨Z2044,(R (R Z5454 u103 103) u106 106),Z2044,Z2044⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6286,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4154,Z7196,(R u65 Z431 65)⟩,⟨Z1368,Z5090,Z1368,Z1368⟩,⟨Z2241,Z5570,Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z6718,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4301,Z7365,(R u15 Z711 15)⟩,⟨Z1553,(R Z5210 u87 87),Z1553,Z1553⟩,⟨Z2485,(R Z5747 u103 103),Z2485,Z2485⟩,⟨Z3359,Z6834,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z6979,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4529 u103 103),Z7583,(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5364 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6050,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z257,Z3863,Z7102,Z257⟩,⟨(R Z1231 u87 87),Z4679,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2081 u103 103),Z5478,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2904,Z6374,Z2904,Z2904⟩⟩,⟨⟨Z523,Z4182,Z7236,Z523⟩,⟨Z1391,(R Z5128 u106 106),Z1391,Z1391⟩,⟨Z2276,(R Z5660 u103 103),Z2276,Z2276⟩,⟨(R u64 Z3069 64),Z6745,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4346,Z7406,(R u15 Z729 15)⟩,⟨(R u96 Z1638 96),(R Z5233 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2576,(R Z5776 u106 106),Z2576,Z2576⟩,⟨Z3462,Z6885,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,Z7019,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4562 u106 106),Z7661,(R u117 Z1058 117)⟩,⟨(R Z1949 u46 46),Z5387,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2748 117),Z6133,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,Z3886,Z7140,Z334⟩,⟨(R u121 Z1280 121),Z4713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),(R Z5521 u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6498,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4220 u87 87),Z7284,(R u4 Z563 4)⟩,⟨Z1430,(R Z5152 u106 106),Z1430,Z1430⟩,⟨(R u110 (R u109 Z2376 109) 110),Z5689,(R u110 (R u109 Z2376 109) 110),(R u110 (R u109 Z2376 109) 110)⟩,⟨(R Z3104 u128 128),Z6773,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4382 u106 106),Z7435,(R u65 Z845 65)⟩,⟨Z1713,(R (R Z5273 u87 87) u106 106),Z1713,Z1713⟩,⟨Z2613,Z5807,Z2613,Z2613⟩,⟨Z3534,Z6904,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,Z7053,(R u68 Z162 68)⟩,⟨(R u94 Z1107 94),Z4596,Z7713,(R u94 Z1107 94)⟩,⟨Z1982,Z5415,Z1982,Z1982⟩,⟨(R u117 Z2782 117),Z6202,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4130,Z7176,(R u68 Z372 68)⟩,⟨(R u94 Z1327 94),(R Z5069 u87 87),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2219,(R Z5542 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z6618,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4258,Z7321,(R u109 Z644 109)⟩,⟨(R u94 Z1475 94),Z5181,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z5714 u103 103) u106 106),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨(R u64 Z3281 64),Z6794,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z911,Z4408,Z7468,Z911⟩,⟨(R Z1764 u106 106),(R Z5307 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z5855,Z2665,Z2665⟩,⟨Z3570,Z6924,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z6951,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z4494,Z7519,(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z5337,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,Z5998,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z212 65),Z3830,Z7082,(R u65 Z212 65)⟩,⟨Z1195,Z4660,Z7805,Z1195⟩,⟨Z2055,(R Z5461 u103 103),Z2055,Z2055⟩,⟨Z2859,Z6306,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z453 14),Z4165,Z7202,(R u14 Z453 14)⟩,⟨Z1374,Z5099,Z1374,Z1374⟩,⟨Z2247,Z5575,Z2247,Z2247⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6726,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u15 Z715 15),Z4306,Z7378,(R u15 Z715 15)⟩,⟨(R u15 Z1567 15),(R Z5216 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u110 Z2493 110),(R Z5755 u106 106),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3380,Z6850,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,Z6986,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4537 u103 103),Z7600,(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5369 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6074,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3874,Z7112,(R Z276 u78 78)⟩,⟨(R u57 Z1244 57),Z4686,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),Z5490,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2909 u128 128),Z6406,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4193 u87 87),Z7243,(R Z541 u79 79)⟩,⟨Z1396,Z5133,Z1396,Z1396⟩,⟨(R Z2289 u106 106),(R Z5666 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3076,Z6750,Z3076,Z3076⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4354,Z7414,(R u15 (R u14 Z759 14) 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5254 u87 87),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2597,(R Z5781 u106 106),Z2597,Z2597⟩,⟨Z3489,Z6889,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3727,Z7028,(R u4 Z149 4)⟩,⟨(R Z1070 u87 87),(R Z4566 u106 106),Z7671,(R Z1070 u87 87)⟩,⟨Z1954,Z5399,Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z6145,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3906 u87 87),Z7146,(R u4 Z341 4)⟩,⟨Z1302,Z4721,Z1302,Z1302⟩,⟨Z2189,Z5526,Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z6522,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4234 u87 87),Z7296,(R u68 Z577 68)⟩,⟨Z1435,Z5158,Z1435,Z1435⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),Z5694,(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨(R u110 (R u94 Z3204 94) 110),Z6779,(R u110 (R u94 Z3204 94) 110),(R u110 (R u94 Z3204 94) 110)⟩⟩,⟨⟨Z869,Z4393,Z7442,Z869⟩,⟨Z1723,(R Z5281 u87 87),Z1723,Z1723⟩,⟨Z2636,Z5814,Z2636,Z2636⟩,⟨Z3540,Z6909,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,Z7059,(R u68 Z166 68)⟩,⟨(R u94 Z1116 94),Z4602,Z7724,(R u94 Z1116 94)⟩,⟨Z1990,Z5425,Z1990,Z1990⟩,⟨(R u117 Z2786 117),Z6222,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4141,Z7181,(R u68 Z379 68)⟩,⟨Z1334,Z5074,Z1334,Z1334⟩,⟨Z2223,(R Z5547 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z6642,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4270 u103 103),Z7336,(R u14 Z654 14)⟩,⟨(R u94 Z1481 94),Z5188,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2461,(R Z5720 u103 103),Z2461,Z2461⟩,⟨Z3325,Z6809,Z3325,Z3325⟩⟩,⟨⟨Z916,Z4413,Z7474,Z916⟩,⟨Z1789,Z5315,Z1789,Z1789⟩,⟨Z2671,Z5866,Z2671,Z2671⟩,⟨Z3577,Z6929,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z6964,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z4501,Z7537,(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z5354,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,Z6010,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z219 65),Z3837,Z7087,(R u65 Z219 65)⟩,⟨(R Z1208 u32 32),Z4664,Z7824,(R Z1208 u32 32)⟩,⟨Z2071,(R Z5467 u106 106),Z2071,Z2071⟩,⟨(R u64 Z2879 64),Z6326,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4169,Z7218,(R (R Z488 u78 78) u106 106)⟩,⟨Z1379,Z5106,Z1379,Z1379⟩,⟨Z2263,Z5581,Z2263,Z2263⟩,⟨(R u121 Z3027 121),Z6734,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4325 u103 103),Z7386,(R u15 Z719 15)⟩,⟨(R u63 Z1571 63),(R Z5223 u87 87),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5759 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,Z7003,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4542 u103 103),Z7637,Z1023⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5376 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2737 117),Z6090,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3878,Z7119,Z281⟩,⟨(R u121 Z1265 121),Z4697,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z5495,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6430,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R Z4198 u87 87),Z7260,Z546⟩,⟨(R Z1419 u32 32),(R Z5141 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,(R Z5670 u106 106),Z2293,Z2293⟩,⟨Z3093,Z6759,Z3093,Z3093⟩⟩,⟨⟨(R u96 Z803 96),Z4362,Z7423,(R u96 Z803 96)⟩,⟨(R u1 Z1663 1),(R (R Z5259 u87 87) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z5796,Z2601,Z2601⟩,⟨Z3496,Z6894,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3760,Z7039,(R u4 Z153 4)⟩,⟨Z1095,(R Z4574 u106 106),Z7685,Z1095⟩,⟨Z1963,Z5404,Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6157,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3938,Z7158,(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),(R Z5057 u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2200,Z5530,Z2200,Z2200⟩,⟨(R u121 Z2942 121),Z6578,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4242 u87 87),Z7301,(R u68 Z586 68)⟩,⟨Z1444,Z5172,Z1444,Z1444⟩,⟨(R u63 Z2409 63),Z5702,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6784,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z885,Z4398,Z7456,Z885⟩,⟨Z1734,(R Z5293 u87 87),Z1734,Z1734⟩,⟨Z2647,Z5841,Z2647,Z2647⟩,⟨Z3548,Z6914,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3793,Z7065,(R u68 Z170 68)⟩,⟨(R u94 Z1122 94),Z4608,Z7773,(R u94 Z1122 94)⟩,⟨Z2002,Z5429,Z2002,Z2002⟩,⟨(R u53 Z2807 53),Z6242,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4145 u103 103),Z7186,(R u65 Z415 65)⟩,⟨Z1347,Z5079,Z1347,Z1347⟩,⟨Z2232,Z5554,Z2232,Z2232⟩,⟨(R u121 Z2976 121),Z6666,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4286,Z7341,(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5196 u87 87),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u64 Z2471 64),(R Z5732 u103 103),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3337,Z6820,Z3337,Z3337⟩⟩,⟨⟨Z935,(R Z4470 u103 103),Z7481,Z935⟩,⟨(R Z1814 u103 103),Z5320,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2691,Z5957,Z2691,Z2691⟩,⟨Z3583,Z6934,Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39189 ok39189)
