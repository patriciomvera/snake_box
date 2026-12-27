import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s31856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 11745435815) (lf 1080959575597105180) (lf 11745435815) (lf 11745435815)) (node (lf 15638143177) (lf 9298240003512342544486) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 846773497304055834) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646737) (lf 119852807454725) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 1144052852273938460) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 1044959918857977888) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 12617908272) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 102263507550266) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 9298167918430513791028) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126020867820175514) (lf 666609716973174796) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3187075)) (node (node (lf 14698111115) (lf 126458199326725) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1008926169741606996) (lf 1564847) (lf 1564847)) (node (lf 108203214782563297027211302) (lf 5903633724897170210836) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211577))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 117660226895900) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 124809334849548) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 7231862355198526914592) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 138546786828293) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 117659421802542) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1022425978875985968) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 107764488110136) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 1080966174210916410) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013854871) (lf 1035930175722389562) (lf 12013854871) (lf 12013854871)) (node (lf 1843297) (lf 846773496364531724) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 12819112087) (lf 1135026961925505114) (lf 12819112087) (lf 12819112087)) (node (lf 97322144410151951708749891) (lf 1144046255204073556) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13282160193960214593576) (lf 7010501419716539875348) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359043))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 1433771) (lf 123151745450012) (lf 1433771) (lf 1433771)) (node (lf 130306960662733) (lf 124809334915092) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992432) (lf 120958896832544) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745239183) (lf 981880385338818606) (lf 11745239183) (lf 11745239183)) (node (lf 16174686383) (lf 9371954891426951331886) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 2056380) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 14765490270) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 1080976069681348684) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 9298167921729048674362) (lf 12416622761) (lf 12416622761)) (node (lf 123709555343520) (lf 107761535320076) (lf 123709555343520) (lf 123709555343520)) (lf 3227927)) (node (node (lf 6509830169) (lf 1080989262411497477) (lf 6509830169) (lf 6509830169)) (node (lf 1026932878448541828) (lf 1080990368768327782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909421) (lf 990899680093700116) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 204817) (lf 98964972404764) (lf 204817) (lf 204817)) (node (lf 11879620749) (lf 1135026961187029020) (lf 11879620749) (lf 11879620749)) (node (lf 16040648847) (lf 124807187480602) (lf 16040648847) (lf 16040648847)) (node (lf 974965) (lf 7010510435711887654948) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 117659824873524) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 981883680853753908) (lf 1466531) (lf 1466531)) (node (lf 123709622509721) (lf 15235514462) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054572732) (lf 114362497499206) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416393365) (lf 126450682986501) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 1080981572004216908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 87970459942926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326241)) (node (node (lf 10773132748219717271556) (lf 1135039055815114757) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028807) (lf 9371981937213971415130) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 101165136543766) (lf 1958115) (lf 1958115)) (lf 3473755)))) (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 918833285130780700) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167996939) (lf 1022395190134030348) (lf 5167996939) (lf 5167996939)) (node (lf 1974509) (lf 101165404979226) (lf 1974509) (lf 1974509))) (node (node (lf 7379454317793767374980) (lf 123154228576284) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 9371756733043346669614) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206729) (lf 1022413883442593828) (lf 15101206729) (lf 15101206729)) (node (lf 1126034062429536434) (lf 107763951239216) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10403111059) (lf 117660227526714) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 9371981916323250487348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218715) (lf 846761401736445964) (lf 139103322218715) (lf 139103322218715)) (lf 3326211)) (node (node (lf 18143888236565) (lf 131955757736048) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228325409) (lf 1135026961187029076) (lf 4228325409) (lf 4228325409)) (node (lf 131407143297191) (lf 82473304375316) (lf 131407143297191) (lf 131407143297191)) (lf 3440955))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 1035930175722176540) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 16845471756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974511) (lf 846773497706709024) (lf 1974511) (lf 1974511))) (node (node (lf 9887580933094851559428) (lf 139646903238684) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781442908838841073806) (lf 1144009971320127534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 138003474677808) (lf 14430134419) (lf 14430134419)) (node (lf 16443580601) (lf 12348801080) (lf 16443580601) (lf 16443580601))) (node (node (lf 98966248267908) (lf 1144016568860000314) (lf 98966248267908) (lf 98966248267908)) (node (lf 101167016493206) (lf 1008923976758198330) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287299617) (lf 96766418878476) (lf 53332287299617) (lf 53332287299617)) (lf 3260685)) (node (node (lf 12819062927) (lf 1026943869403299936) (lf 12819062927) (lf 12819062927)) (node (lf 14161600707) (lf 1035947775424774234) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404873) (lf 846773496901402644) (lf 132506789404873) (lf 132506789404873)) (lf 3162439))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 139646433132572) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 15234924564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074449) (lf 104464342564896) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1433743) (lf 1035923580733145134) (lf 1433743) (lf 1433743)) (node (lf 1080961229026295952) (lf 9371981913024715604014) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 972895731106496662) (lf 1022425980218163268) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056379) (lf 7674728344649111994430) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 1144026464464650316) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909034) (lf 9298194943326812946490) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 120955675066380) (lf 843875) (lf 843875)) (lf 3162395)) (node (node (lf 15100813457) (lf 1144039658604183652) (lf 15100813457) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 1144046261109768304) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909411) (lf 118757188632596) (lf 909411) (lf 909411)) (lf 3424597))) (node (node (node (lf 79791760605869320014184452) (lf 102263641554972) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 1080987063388209180) (lf 15906250893) (lf 15906250893)) (node (lf 130855844003982) (lf 1022407286104293408) (lf 130855844003982) (lf 130855844003982)) (node (lf 974947) (lf 7231952429390097743908) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1026919677798285319) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 981902378591273012) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 2056286) (lf 15101272217) (lf 15101272217)) (node (lf 69826975227999) (lf 13959413840) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14564139161) (lf 138546787287045) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 9298140910026889052236) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 96766553096206) (lf 128108474179749) (lf 128108474179749)) (lf 3260711)) (node (node (lf 125906229436579) (lf 1144052852273938437) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 8486529217773582450784) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 104463671476246) (lf 1859787) (lf 1859787)) (lf 3244383)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 1008905279020367900) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1022405085738827788) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 12617728026) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885787659) (lf 125351036682247) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 8043618181331607306286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 15235055652) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 118759067680816) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1008908580038639674) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 963882482926190650) (lf 12819308723) (lf 12819308723)) (node (lf 123160135155916) (lf 6493974566855176880140) (lf 123160135155916) (lf 123160135155916)) (lf 3514795)) (node (node (lf 1279039888305635348) (lf 139652339114110) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926021652528) (lf 1080987063388209236) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 84672327663636) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 112155823800348) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 1022431474152505358) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911023) (lf 990888685782564896) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940491) (lf 837765197128482862) (lf 9731940491) (lf 9731940491)) (node (lf 1450033) (lf 1035945573717164078) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 138003474743352) (lf 48933972254741) (lf 48933972254741)) (node (lf 16376463544) (lf 12752224318) (lf 16376463544) (lf 16376463544))) (node (node (lf 152833727062022) (lf 117661435469900) (lf 152833727062022) (lf 152833727062022)) (node (lf 3825639465) (lf 1135024766324801594) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401054597152) (lf 882808890453426188) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260687)) (node (node (lf 104464343318678) (lf 1080987064931844192) (lf 104464343318678) (lf 104464343318678)) (node (lf 46734412161093) (lf 1026943874704900192) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145189) (lf 855787293226024980) (lf 16175145189) (lf 16175145189)) (lf 3293511))) (node (node (node (lf 1171591) (lf 126452897726469) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 126458199326748) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1022413882503069718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 8560181050895361425440) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473615) (lf 1144009971790233646) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 963872586918740020) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 1044959921408114758) (lf 53332287332425) (lf 53332287332425)) (node (lf 208915598884980) (lf 12751454270) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 3825475609) (lf 14361985031) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 117661435068492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 6051198666989325418510) (lf 1859779) (lf 1859779)) (lf 3440925)) (node (node (lf 11208532131) (lf 1080990361923141639) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 8855446081551400173658) (lf 14430036163) (lf 14430036163)) (node (lf 811051) (lf 127553281785876) (lf 811051) (lf 811051)) (lf 3211609))) (node (node (node (lf 1384583) (lf 112159246352412) (lf 1384583) (lf 1384583)) (node (lf 15906349197) (lf 1080989262411497500) (lf 15906349197) (lf 15906349197)) (node (lf 62127843418185) (lf 1022421579755667488) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 7969849213937586257956) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 1135006070465789957) (lf 14027071633) (lf 14027071633)) (node (lf 11363716797751741530148) (lf 1135024765922148404) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696389844703002698) (lf 6493893502061884063756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 15571058792) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707987) (lf 139647037456468) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 9371972922318135263308) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 990899679691046926) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 837765192095219740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 8855473106447699329120) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 114359276273686) (lf 1663147) (lf 1663147)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 1135006070465789980) (lf 7046766631) (lf 7046766631)) (node (lf 1794251) (lf 124807187365900) (lf 1794251) (lf 1794251)) (node (lf 7584211047) (lf 14765211674) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 126450682527751) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 8855274920576303972398) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579089) (lf 15235072038) (lf 132505178579089) (lf 132505178579089)) (node (lf 2072821) (lf 120958897029176) (lf 2072821) (lf 2072821))) (node (node (lf 46732801187861) (lf 1035930177802911802) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308695) (lf 117660227108922) (lf 12819308695) (lf 12819308695)) (node (lf 138553499295948) (lf 87970325725196) (lf 138553499295948) (lf 138553499295948)) (lf 3211529)) (node (node (lf 10805797015) (lf 1035947770123173978) (lf 10805797015) (lf 10805797015)) (node (lf 175925618933792) (lf 1144039658134208596) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243913) (lf 7231844334202947633172) (lf 62129454243913) (lf 62129454243913)) (lf 3473729))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 1080976068271767580) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 1022405086275698708) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 101165807632416) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 117659422203950) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 8855419035764380090414) (lf 7583703057) (lf 7583703057)) (node (lf 102762974708232082422267924) (lf 15235514556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056315) (lf 120960239239248) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 1026932871938015237) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 8855419042361449857082) (lf 12416622745) (lf 12416622745)) (node (lf 123709622460577) (lf 12617613324) (lf 123709622460577) (lf 123709622460577)) (lf 3227925)) (node (node (lf 1318945) (lf 1144037459110920199) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1144037465016746080) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 12617678868) (lf 15638241449) (lf 15638241449)) (lf 3457357))) (node (node (node (lf 139271) (lf 95666437472284) (lf 139271) (lf 139271)) (node (lf 12684976293) (lf 1008926169741606940) (lf 12684976293) (lf 12684976293)) (node (lf 16040730823) (lf 15234940950) (lf 16040730823) (lf 16040730823)) (node (lf 8892402629997261095088) (lf 120957017243680) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 1549291054346862616) (lf 16846028880) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 139104664395965) (lf 114362363281476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805780631) (lf 123154228576340) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 981902380201885772) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 82472901722126) (lf 57731139018789) (lf 57731139018789)) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 1135033558995271782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9298185953719744233562) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 87970996813846) (lf 1941731) (lf 1941731)) (lf 3342681))) (node (node (node (lf 1384581) (lf 9060384796) (lf 1384581) (lf 1384581)) (node (lf 1062952877965000844) (lf 1135033558256893980) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62128917192721) (lf 1022435873407041568) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 96768163708966) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 918836583665713157) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 9298140896832749518900) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510733439131) (lf 6493920523659648335884) (lf 121510733439131) (lf 121510733439131)) (lf 140204511707326)) (node (node (lf 10404369013426299748362) (lf 123159664713824) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1564859) (lf 123159664394324) (lf 1564859) (lf 1564859)) (node (lf 57731273252903) (lf 118756785979406) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)) (node (node (lf 10846892702916925472774) (lf 981880382318559260) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270277) (lf 9372026976508780085344) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 6493974574551758274586) (lf 8389533805) (lf 8389533805)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 1135002771930857500) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 990888685379911706) (lf 16175177957) (lf 16175177957))) (node (node (lf 1384601) (lf 119855693643804) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 6862999539014284247086) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 15235022880) (lf 15101206733) (lf 15101206733)) (node (lf 1859795) (lf 104465416306736) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 117660226895877) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 9371954894725486215220) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224362949183415074970) (lf 81373255860236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195139)) (node (node (lf 14698373275) (lf 126458199580774) (lf 14698373275) (lf 14698373275)) (node (lf 17114325167) (lf 1026940568519524436) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 6789077440436839301140) (lf 131407277777095) (lf 131407277777095)) (lf 3309881))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 981886979388424220) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 124803965763596) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 90170691190816) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 138547391594524) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 981880382318870574) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 1022431476434206768) (lf 6107603027) (lf 6107603027)) (node (lf 16443547829) (lf 108863999754296) (lf 16443547829) (lf 16443547829))) (node (node (lf 83572884127876) (lf 1135009369000722437) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819161239) (lf 1080966172667183162) (lf 12819161239) (lf 12819161239)) (node (lf 53332690018385) (lf 7231916387398939181068) (lf 53332690018385) (lf 53332690018385)) (lf 3178765)) (node (node (lf 12819112079) (lf 1144034161046044762) (lf 12819112079) (lf 12819112079)) (node (lf 13356277955) (lf 1144052852273938516) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 7231862348601457147924) (lf 132506789404901) (lf 132506789404901)) (lf 3195205))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 1400995) (lf 125351037141020) (lf 1400995) (lf 1400995)) (node (lf 121510062301325) (lf 124804502634516) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510795824) (lf 12617777184) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187983) (lf 1008901982968873006) (lf 1187983) (lf 1187983)) (node (lf 132503030849705) (lf 8486529190285791756334) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 1044959920871243838) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 1802428) (lf 2072827) (lf 2072827))) (node (node (lf 1677910037) (lf 1135019264605519877) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 9371954898024021098554) (lf 12416622745) (lf 12416622745)) (node (lf 1013430876934635680) (lf 108861046964236) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277079)) (node (node (lf 6509830161) (lf 1080989263820882020) (lf 6509830161) (lf 6509830161)) (node (lf 1026932878649892996) (lf 1135033564296872038) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893027) (lf 107762072190996) (lf 893027) (lf 893027)) (lf 3260753))) (node (node (node (lf 335889) (lf 98965106622492) (lf 335889) (lf 335889)) (node (lf 15906250917) (lf 1144034160575987740) (lf 15906250917) (lf 15906250917)) (node (lf 130855844004038) (lf 124809334964250) (lf 130855844004038) (lf 130855844004038)) (node (lf 958563) (lf 91270471270436) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 981883680853491717) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 1008905279020630068) (lf 1466515) (lf 1466515)) (node (lf 14564384969) (lf 1859804) (lf 14564384969) (lf 14564384969)) (node (lf 1139548160517701820) (lf 127556637229126) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14563877013) (lf 126452763508820) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 1135024767532761164) (lf 12685107381) (lf 12685107381)) (node (lf 107598678058756990325784612) (lf 90169483231246) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178789)) (node (node (lf 10773348921001831055364) (lf 1135039056419192944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 9298239996915272777818) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 882808891124514838) (lf 2056431) (lf 2056431)) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 98961684070428) (lf 15503515811) (lf 15503515811)) (node (lf 6107521091) (lf 1022398488668962828) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 882808891392950298) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 123151744991239) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 7527109347266800336942) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16174948553) (lf 1022424878559035428) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 8560181059691454447664) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 981886979388424197) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9298239976024551850036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053766861) (lf 990876589812301836) (lf 139103053766861) (lf 139103053766861)) (lf 3416479)) (node (node (lf 18143888236557) (lf 138552827412485) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228259873) (lf 1144034160575987796) (lf 4228259873) (lf 4228259873)) (node (lf 1071984270166999238) (lf 6493947549655459119124) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 1080966172666970140) (lf 12416524455) (lf 12416524455)) (node (lf 12248998395249496195084) (lf 1022399588314824718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194287) (lf 7231916398394055458848) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 139646432673799) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 981902378188619822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 11811971120) (lf 14698569923) (lf 14698569923)) (node (lf 16443449529) (lf 882809993186279486) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237015) (lf 1144016568994218042) (lf 1237015) (lf 1237015)) (node (lf 104465954029718) (lf 1026938375267713082) (lf 104465954029718) (lf 104465954029718)) (node (lf 1585320401457315920) (lf 846777894411108364) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162383)) (node (node (lf 12819030159) (lf 1035951066443415557) (lf 12819030159) (lf 12819030159)) (node (lf 14161633475) (lf 1080983771698561114) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 990888684977258516) (lf 132506789404841) (lf 132506789404841)) (lf 3211591))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 119861129461788) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 16845537300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192074417) (lf 7305793446681575456800) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9298239972726016966702) (lf 1466419) (lf 1466419)) (node (lf 118761685827734) (lf 15235317828) (lf 118761685827734) (lf 118761685827734)) (node (lf 2072701) (lf 7969876249829001691198) (lf 2072701) (lf 2072701))) (node (node (lf 2214797333) (lf 1144026464598868044) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957909018) (lf 9371981919621785370682) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811075) (lf 14765096972) (lf 811075) (lf 811075)) (lf 3244315)) (node (node (lf 123156108083344) (lf 1144039658738401380) (lf 123156108083344) (lf 123156108083344)) (node (lf 1468229558448218118) (lf 1144052858179534972) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 909387) (lf 120956211937300) (lf 909387) (lf 909387)) (lf 3473749))) (node (node (node (lf 1106053) (lf 112155286536197) (lf 1106053) (lf 1106053)) (node (lf 12684927117) (lf 1135030259721961500) (lf 12684927117) (lf 12684927117)) (node (lf 130855843971214) (lf 1022408385615937568) (lf 130855843971214) (lf 130855843971214)) (node (lf 974931) (lf 12617809956) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1035926877187244037) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579237) (lf 1008923976355545140) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008925627905540248) (lf 15571116136) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 69826975096895) (lf 127557308317776) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7969822190145161576596) (lf 138547391594580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150198964) (lf 8486511192379956658252) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229124) (lf 101164599672846) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309863)) (node (node (lf 12148088997) (lf 1144052852743716988) (lf 12148088997) (lf 12148088997)) (node (lf 7047094345) (lf 8855464099248444571744) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 990899680227917846) (lf 1859755) (lf 1859755)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1026919677798285340) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1022407284762116108) (lf 14698520779) (lf 14698520779)) (node (lf 2072813) (lf 108861986488346) (lf 2072813) (lf 2072813))) (node (node (lf 1812062219) (lf 125353386082332) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 8264979110216524578862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085556937) (lf 16845668388) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564565) (lf 14765391920) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 1008908580172857402) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 8265060181606887161914) (lf 12416606375) (lf 12416606375)) (node (lf 138553499295962) (lf 846764700271378444) (lf 138553499295962) (lf 138553499295962)) (lf 3547567)) (node (node (lf 1279039888305635340) (lf 139652339056647) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926021652512) (lf 1135030259721961556) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454243941) (lf 6493974571253223391252) (lf 62129454243941) (lf 62129454243941)) (lf 3375425))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 117661435002908) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 15234875406) (lf 114912724082885) (lf 114912724082885)) (node (lf 2089199) (lf 96767761055776) (lf 2089199) (lf 2089199))) (node (node (lf 13758472331) (lf 918829990421299246) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688745) (lf 1080981569990950958) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063486623812) (lf 15235219512) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16376332472) (lf 120959433932868) (lf 16376332472) (lf 16376332472))) (node (node (lf 152833659912198) (lf 117661435486284) (lf 152833659912198) (lf 152833659912198)) (node (lf 3825639449) (lf 1144031965579558970) (lf 3825639449) (lf 3825639449)) (node (lf 123709890961617) (lf 936852085981970444) (lf 123709890961617) (lf 123709890961617)) (lf 3326223)) (node (node (lf 104464343318670) (lf 1135030260326170720) (lf 104464343318670) (lf 104464343318670)) (node (lf 55531042086981) (lf 1035951073959657568) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 882808890990297108) (lf 132506789388489) (lf 132506789388489)) (lf 3342663))) (node (node (node (lf 1237127) (lf 138547525812229) (lf 1237127) (lf 1237127)) (node (lf 11879669925) (lf 131955757547548) (lf 11879669925) (lf 11879669925)) (node (lf 8707854109071898083468) (lf 1022425977131155478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 108862389141536) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957263) (lf 1144009971924451374) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 8264979113515059462196) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332377) (lf 15235334214) (lf 53332287332377) (lf 53332287332377)) (node (lf 208915598884972) (lf 127556100358206) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5972959257) (lf 119852807913477) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 981896874993287244) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 7231790287708884205582) (lf 1859747) (lf 1859747)) (lf 3473693)) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 9298167939321234718810) (lf 15503777987) (lf 15503777987)) (node (lf 614443) (lf 84672461881366) (lf 614443) (lf 614443)) (lf 3227993))) (node (node (node (lf 1646727) (lf 5637373957) (lf 1646727) (lf 1646727)) (node (lf 846773498378748044) (lf 1135032458745249820) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192781) (lf 882793496149786656) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 104464611000356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 1135006071070359604) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530132) (lf 1144031965176905780) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696389844703002650) (lf 7674485122781442850828) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 15570108510) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738707979) (lf 119861129814106) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341871) (lf 8855473095452583051340) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 1368103) (lf 918829986595848220) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 9298194964217533874272) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 14765178902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 1144013269854748700) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 1022421578413490188) (lf 1663115) (lf 1663115)) (node (lf 8523751535) (lf 10335535130) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 126452897726492) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 9297996778346138517550) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 16845684774) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007269) (lf 12617973816) (lf 2007269) (lf 2007269))) (node (node (lf 83417800140907063963435012) (lf 1035930177937129530) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416508055) (lf 981886979388637242) (lf 12416508055) (lf 12416508055)) (node (lf 69825498701915) (lf 7010501415318493364236) (lf 69825498701915) (lf 69825498701915)) (lf 3227913)) (node (node (lf 10805797007) (lf 1080983766262743130) (lf 10805797007) (lf 10805797007)) (node (lf 1597507) (lf 1080990361923141716) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 7969714097152671875092) (lf 62129454243881) (lf 62129454243881)) (lf 3506497))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1144026463994478620) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1022413882368851988) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913489) (lf 855787294031331360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1215980696489771014) (lf 117659421491207) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11216124826914795094032) (lf 9298140893534214635566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308434414017740820) (lf 16846127292) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1024123) (lf 13960183888) (lf 1024123) (lf 1024123))) (node (node (lf 14429642899) (lf 1026932874152804428) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 8412724206189379584058) (lf 1515701) (lf 1515701)) (node (lf 123709823844560) (lf 7231979437793722482700) (lf 123709823844560) (lf 123709823844560)) (lf 3277077)) (node (node (lf 2214830105) (lf 1035953265466703877) (lf 2214830105) (lf 2214830105)) (node (lf 918844288368394372) (lf 1035953272982913124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175145161) (lf 7231979442191768993812) (lf 16175145161) (lf 16175145161)) (lf 3490125))) (node (node (node (lf 204805) (lf 95660598853639) (lf 204805) (lf 204805)) (node (lf 11476967565) (lf 1026940568519524380) (lf 11476967565) (lf 11476967565)) (node (lf 14027382927) (lf 16845553686) (lf 14027382927) (lf 14027382927)) (node (lf 1085498367919390896) (lf 14765260832) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288604689) (lf 98961684070405) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 963882482523537460) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210304249880) (lf 124809335472216) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139104127525053) (lf 14765555780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416393367) (lf 125351037140997) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 1008923977966157900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930162274341) (lf 84671925010446) (lf 59930162274341) (lf 59930162274341)) (lf 3211553)) (node (node (lf 1351717) (lf 1144040757645852677) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 9371972930014716657754) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 90170020102166) (lf 2056429) (lf 2056429)) (lf 3359067))) (node (node (node (lf 1646725) (lf 14361526277) (lf 1646725) (lf 1646725)) (node (lf 1062952877562298508) (lf 1144040757645852700) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12396644407632368042000) (lf 124809335013408) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007219) (lf 12617826342) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 9371927873127721943092) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 846758103201513484) (lf 121510733373595) (lf 121510733373595)) (lf 17114808510)) (node (node (lf 12550627475) (lf 125358687682565) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 126458199326804) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 14765113358) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506485)) (node (node (lf 10847144904496058220550) (lf 1008901980485435420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 9372081019704308629600) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 846764701210902554) (lf 7584194637) (lf 7584194637)) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 1144009971319816220) (lf 15503532199) (lf 15503532199)) (node (lf 5167996995) (lf 9372081023002843512934) (lf 5167996995) (lf 5167996995)) (node (lf 16980517101) (lf 96767358402586) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646745) (lf 119855827861532) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 963869287981154350) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948557) (lf 16845635616) (lf 16174948557) (lf 16174948557)) (node (lf 1859763) (lf 7305793455477668479024) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 117660227510330) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 9371972909123995729972) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020317460381850) (lf 82472767504396) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227907)) (node (node (lf 120409073868939) (lf 126458199597158) (lf 120409073868939) (lf 120409073868939)) (node (lf 2089151) (lf 1035947767908483156) (lf 2089151) (lf 2089151)) (node (lf 131407277777063) (lf 846759203250028564) (lf 131407277777063) (lf 131407277777063)) (lf 3359035))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 1008908577555300380) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 1044959917515800588) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 846768000148488224) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 138547525812252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1008901980485746734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 1022435874480783408) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 114361557975096) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954128038) (lf 1144016568389894202) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332690018337) (lf 7305703363693911605260) (lf 53332690018337) (lf 53332690018337)) (lf 3195149)) (node (node (lf 10403111055) (lf 1144034161180262490) (lf 10403111055) (lf 10403111055)) (node (lf 13624713411) (lf 1008926177660502106) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 90169885884436) (lf 15638257893) (lf 15638257893)) (lf 3227973))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 1532075) (lf 126450682986524) (lf 1532075) (lf 1532075)) (node (lf 121509793800333) (lf 1044959918052671508) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488242360368) (lf 7231979448788838760480) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11745222795) (lf 1026916381478387758) (lf 11745222795) (lf 11745222795)) (node (lf 16174686377) (lf 8855473078959908634670) (lf 16174686377) (lf 16174686377)) (node (lf 118761685926086) (lf 15235268670) (lf 118761685926086) (lf 118761685926086)) (node (lf 2089211) (lf 1540190) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 1135019265209892940) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9298185936127558189114) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 114358605185036) (lf 1859683) (lf 1859683)) (lf 3293463)) (node (node (lf 10625756950164750401552) (lf 1135032458745249797) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 1144040763551629414) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 108861583835156) (lf 893003) (lf 893003)) (lf 3342673))) (node (node (node (lf 598033) (lf 102258473926661) (lf 598033) (lf 598033)) (node (lf 12685025421) (lf 1026943867054456860) (lf 12685025421) (lf 12685025421)) (node (lf 114362766901390) (lf 15234973722) (lf 114362766901390) (lf 114362766901390)) (node (lf 958547) (lf 7231916400593078714404) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 1008905281503756340) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 1080962874132299828) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 2056412) (lf 14564384921) (lf 14564384921)) (node (lf 9335178535360133824700) (lf 118761215164496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416458905) (lf 131948912214021) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021045) (lf 1144031966787518540) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076771388835266596) (lf 91268994875406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 12148056227) (lf 1144046255673950320) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 9372026973210245202010) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 120958896750614) (lf 1958091) (lf 1958091)) (lf 3539291)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 117659824193564) (lf 15503581351) (lf 15503581351)) (node (lf 6107521035) (lf 1022399588180606988) (lf 6107521035) (lf 6107521035)) (node (lf 15906676941) (lf 972880883940524058) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 123154362794012) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 837765193840148526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16175079633) (lf 1022425978070679588) (lf 16175079633) (lf 16175079633)) (node (lf 8389566565) (lf 108863462883376) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 981886982274367546) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 9372026952319524274228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218701) (lf 84671790792716) (lf 139103322218701) (lf 139103322218701)) (lf 3449251)) (node (node (lf 15944730714125) (lf 138552827486332) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825606689) (lf 1026943867054456916) (lf 3825606689) (lf 3825606689)) (node (lf 1071984270166999206) (lf 846761402273316884) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 1135009369000722460) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 1022405085873045518) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718439) (lf 7305703374689027883040) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 139647037456412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 1008923975952891950) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 15235153968) (lf 14698569875) (lf 14698569875)) (node (lf 15638143161) (lf 936853188714823742) (lf 15638143161) (lf 15638143161))) (node (node (lf 1252013892092182534) (lf 112155823800325) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 104465551376534) (lf 1035945574522470458) (lf 104465551376534) (lf 104465551376534)) (node (lf 1585320401457315872) (lf 101164465455116) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211535)) (node (node (lf 855771900466610318) (lf 1035951068523839584) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8338874188302428700867) (lf 1135026967227105370) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 96766955749396) (lf 15638257865) (lf 15638257865)) (lf 3227975))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 123159664394268) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1022405086409916438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 8560172043696106668064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140973581) (lf 1135002771930857477) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9372026949020989390894) (lf 3959857203) (lf 3959857203)) (node (lf 118211594469526) (lf 16845930564) (lf 118211594469526) (lf 118211594469526)) (node (lf 1711436586065756268) (lf 107764890763326) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 14361985029) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957843482) (lf 9298239979323086733370) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876195) (lf 9396011020) (lf 1876195) (lf 1876195)) (lf 3277083)) (node (node (lf 1335331) (lf 1080990361923141637) (lf 1335331) (lf 1335331)) (node (lf 14430052551) (lf 8412724223781565628506) (lf 14430052551) (lf 14430052551)) (node (lf 909355) (lf 14765162516) (lf 909355) (lf 909355)) (lf 3490133))) (node (node (node (lf 1187975) (lf 112159112134684) (lf 1187975) (lf 1187975)) (node (lf 15906349221) (lf 1144037459110920220) (lf 15906349221) (lf 15906349221)) (node (lf 130855441318030) (lf 1022413883174158368) (lf 130855441318030) (lf 130855441318030)) (node (lf 974899) (lf 7231979450987862016036) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1035926879268028468) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 1035945574119817268) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 16846225512) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 14496284760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 138547525812308) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9298167931624653324364) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 120958896685070) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359023)) (node (node (lf 15369314469) (lf 1144052852877934716) (lf 15369314469) (lf 15369314469)) (node (lf 7047159881) (lf 9298185957018279116896) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 107762206408726) (lf 2056395) (lf 2056395)) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 1035926877187244060) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1022408384273760268) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 114359544709146) (lf 1941709) (lf 1941709))) (node (node (lf 5033287691) (lf 126450682527749) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155307) (lf 8412553062806469427246) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353741) (lf 1022424878693253158) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852564533) (lf 11811930160) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 1026922976333217797) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 8412634134196832010298) (lf 12416606359) (lf 12416606359)) (node (lf 1135030266232520908) (lf 7674566187574735667212) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3383707)) (node (node (lf 1279038238836817932) (lf 139652339130494) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926021586976) (lf 1144037459110920276) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731273498697) (lf 6789122476433113088020) (lf 57731273498697) (lf 57731273498697)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 981896874993221660) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301387) (lf 16845488142) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718383) (lf 846777895753285664) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 95663149137925) (lf 13758505101) (lf 13758505101)) (node (lf 7583703087) (lf 1135024765519495214) (lf 7583703087) (lf 7583703087)) (node (lf 12544182333624451366932) (lf 16845832248) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 134155989614776) (lf 13154877508) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 118207768879251) (lf 981896874993221637) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405154423310975000) (lf 8265123232001670463546) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709890961569) (lf 972880883000999948) (lf 123709890961569) (lf 123709890961569)) (lf 3178773)) (node (node (lf 104464343285902) (lf 1135030260460388448) (lf 104464343285902) (lf 104464343285902)) (node (lf 97926090784102505085681668) (lf 1080987070233444448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789388457) (lf 972880883537870868) (lf 132506789388457) (lf 132506789388457)) (lf 3375437))) (node (node (node (lf 1368199) (lf 138547391594503) (lf 1368199) (lf 1368199)) (node (lf 12685025451) (lf 138552827412508) (lf 12685025451) (lf 12685025451)) (node (lf 14027415751) (lf 124809334931478) (lf 14027415751) (lf 14027415751)) (node (lf 1085498367919587536) (lf 114359947362336) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731789) (lf 837768490630152197) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 8486340042399976734772) (lf 3959840787) (lf 3959840787)) (node (lf 12691792317210304249880) (lf 16845946950) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436586065756268) (lf 990900782826569796) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5973155865) (lf 119852807913479) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1008918473160163404) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 81373390077966) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 12013838499) (lf 1135033558256893957) (lf 12013838499) (lf 12013838499)) (node (lf 15503909063) (lf 9371954915616207143002) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133264657432618) (lf 6789122477532624715798) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145))) (node (node (node (lf 1187973) (lf 8926167068) (lf 1187973) (lf 1187973)) (node (lf 1062952877965000868) (lf 1144039658134208540) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843418129) (lf 1022425977802244128) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 107763145932836) (lf 2056437) (lf 2056437))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716796102272647188) (lf 8265123228703135580212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844702937114) (lf 78074720927756) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 115457101795695841518534718)) (node (node (lf 10404224881745549475850) (lf 119861129830490) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823216705583) (lf 9372026965513663807564) (lf 69823216705583) (lf 69823216705583)) (node (lf 65428391796839) (lf 108861181181966) (lf 65428391796839) (lf 65428391796839)) (lf 3375413)) (node (node (lf 56628003282983) (lf 95663149137948) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 9371981940512506298464) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 10067099670) (lf 1941613) (lf 1941613)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 918836583665713180) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1022425976460066828) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 127553684439066) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 131950321729564) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 9371783754641110941742) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353681) (lf 1022418282294476848) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007221) (lf 7231979461982978293816) (lf 2007221) (lf 2007221))) (node (node (lf 83418980732527781374738436) (lf 1080966172666970117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819259559) (lf 1008908577555513402) (lf 12819259559) (lf 12819259559)) (node (lf 192420978090074) (lf 90169349013516) (lf 192420978090074) (lf 192420978090074)) (lf 3260681)) (node (node (lf 12819112091) (lf 1135026961187028997) (lf 12819112091) (lf 12819112091)) (node (lf 4765294659) (lf 1135033558256894036) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 990879888884105236) (lf 62129454227529) (lf 62129454227529)) (lf 3522881))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 14361985052) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 124807187431444) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 882808891795603488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961448974183116652550) (lf 117659422220334) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 9371927869829187059758) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486509076) (lf 127558584074344) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1040507) (lf 120960776110168) (lf 1040507) (lf 1040507))) (node (node (lf 14429642899) (lf 1035940071326973957) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 8486511182484352008250) (lf 1515689) (lf 1515689)) (node (lf 123709823844512) (lf 104463000387596) (lf 123709823844512) (lf 123709823844512)) (lf 3162391)) (node (node (lf 2214830097) (lf 1035953267547095140) (lf 2214830097) (lf 2214830097)) (node (lf 8412634141899923931268) (lf 1135032464785244260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145129) (lf 990896381558767636) (lf 16175145129) (lf 16175145129)) (lf 3178833))) (node (node (node (lf 335877) (lf 95666571690012) (lf 335877) (lf 335877)) (node (lf 12684976269) (lf 1035947767908483100) (lf 12684976269) (lf 12684976269)) (node (lf 16040730767) (lf 1022405086678351898) (lf 16040730767) (lf 16040730767)) (node (lf 1085498367650955440) (lf 10738188320) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436088337) (lf 98964972666932) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 8265060178308352278580) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 15235481688) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548161054703836) (lf 13154107460) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563877015) (lf 125353251864660) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 1026938376475672652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328208785445) (lf 6493974567954688507918) (lf 64328208785445) (lf 64328208785445)) (lf 3244321)) (node (node (lf 55528894275619) (lf 1144040758115811430) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 8855473103149164445786) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 91269531746326) (lf 1941707) (lf 1941707)) (lf 3391835))) (node (node (node (lf 1253521) (lf 14361526279) (lf 1253521) (lf 1253521)) (node (lf 1062952877964951692) (lf 1135039055815114780) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12396716465226405969936) (lf 138003474546720) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056419) (lf 114360350015526) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 918836587625283642) (lf 5570207763) (lf 5570207763)) (node (lf 103915996995749) (lf 8486511179185817124916) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126020867820241098) (lf 7231790286609372577804) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 140204511707326)) (node (node (lf 14698111123) (lf 125358687952996) (lf 14698111123) (lf 14698111123)) (node (lf 12819325103) (lf 131955757547604) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 9530228750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522869)) (node (node (lf 11342766243) (lf 1026916379263352860) (lf 11342766243) (lf 11342766243)) (node (lf 14564335817) (lf 9372026978707803340900) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 990879889286758426) (lf 8389501029) (lf 8389501029)) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 837768490630152220) (lf 11745419427) (lf 11745419427)) (node (lf 6107537483) (lf 9372081028500401651824) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 846777895350632474) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646761) (lf 123151744991237) (lf 1646761) (lf 1646761)) (node (lf 34637770743823) (lf 8855247898978539700270) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432081) (lf 1022408385884373028) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 8560172052492199690288) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 117660226895879) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 8855473082258443518004) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709890977997) (lf 6493947545257412608012) (lf 123709890977997) (lf 123709890977997)) (lf 3252619)) (node (node (lf 981886983751221386) (lf 131955757719664) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228325425) (lf 1080983764853276756) (lf 4228325425) (lf 4228325425)) (node (lf 128108608413863) (lf 7969669061156398088212) (lf 128108608413863) (lf 128108608413863)) (lf 3391803))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 1026922976333217820) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 15234859020) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 91270202834976) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 139646432673797) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1080959575597416494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 124809335144496) (lf 14430134467) (lf 14430134467)) (node (lf 16443580633) (lf 14765457464) (lf 16443580633) (lf 16443580633))) (node (node (lf 98966046916740) (lf 1135009369739460666) (lf 98966046916740) (lf 98966046916740)) (node (lf 104465954128022) (lf 981902378993926202) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (lf 3244301)) (node (node (lf 12819062935) (lf 1026943869269082208) (lf 12819062935) (lf 12819062935)) (node (lf 14161584323) (lf 1026940576170016858) (lf 14161584323) (lf 14161584323)) (node (lf 16175145191) (lf 846767999343181844) (lf 16175145191) (lf 16175145191)) (lf 3342661))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 1400971) (lf 131948912214044) (lf 1400971) (lf 1400971)) (node (lf 130306960629901) (lf 9932922900) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312604388730732592) (lf 990896382364074016) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171595) (lf 1035923578652311557) (lf 1171595) (lf 1171595)) (node (lf 16174686353) (lf 9298194936729743179822) (lf 16174686353) (lf 16174686353)) (node (lf 118761685926038) (lf 16845881406) (lf 118761685926038) (lf 118761685926038)) (node (lf 2056411) (lf 15570796648) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 1135019265344110668) (lf 3825410071) (lf 3825410071)) (node (lf 32439015923739) (lf 8855473085556978401338) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 118756651761676) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 15100813465) (lf 1135032459349426276) (lf 15100813465) (lf 15100813465)) (node (lf 1468213065706651654) (lf 1135039061855010928) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 892971) (lf 114359142055956) (lf 892971) (lf 892971)) (lf 3375445))) (node (node (node (lf 598057) (lf 102263507337244) (lf 598057) (lf 598057)) (node (lf 15906349233) (lf 1035951066443415580) (lf 15906349233) (lf 15906349233)) (node (lf 1071971074081079438) (lf 16845586458) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 958515) (lf 96768029491236) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 1144013269855010868) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 1859678) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 14765654096) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 131950321729620) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 8486484170782192386124) (lf 16980091067) (lf 16980091067)) (node (lf 134705812644005) (lf 7674638246268285353998) (lf 134705812644005) (lf 134705812644005)) (lf 3227943)) (node (node (lf 15369281699) (lf 1144046255808168048) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 9372081016405773746266) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 12617695254) (lf 1958059) (lf 1958059)) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 981883680853491740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 1022401787203895308) (lf 1679563) (lf 1679563)) (node (lf 1941733) (lf 120958896783386) (lf 1941733) (lf 1941733))) (node (node (lf 1812045835) (lf 125353251864604) (lf 1812045835) (lf 1812045835)) (node (lf 91277957880799342247591950) (lf 963872586516086830) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15101206673) (lf 1044959919126413348) (lf 15101206673) (lf 15101206673)) (node (lf 8389566549) (lf 114361021104176) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 981886982408585274) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 918836584202731578) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232520908) (lf 6051252709085342334988) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3482023)) (node (node (lf 18143888187405) (lf 138552827502716) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441185969377509408) (lf 1035951066443415636) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1071983720075411622) (lf 990876590349172756) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1144016568389681180) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 1022413881966198798) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958119) (lf 7674638256163890004000) (lf 1958119) (lf 1958119))) (node (node (lf 9887797112474236461060) (lf 810743599364210734) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8781505959233624260750) (lf 1026938374462406702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 16845766704) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16376463576) (lf 1044939579771912254) (lf 16376463576) (lf 16376463576))) (node (node (lf 1252013892092182534) (lf 112159112200268) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515577) (lf 1080981570796257338) (lf 1515577) (lf 1515577)) (node (lf 1585320401457250336) (lf 855787292689154060) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244303)) (node (node (lf 87971266216078) (lf 1080987064797626464) (lf 87971266216078) (lf 87971266216078)) (node (lf 1613893) (lf 1144034166481862746) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 101165002326036) (lf 15638257833) (lf 15638257833)) (lf 3260743))) (node (node (node (lf 581639) (lf 98964972404743) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 125358687682588) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1022408384944848918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856721) (lf 107762877497376) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214731791) (lf 1135002772535476270) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 9372080992216517935150) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 124809335324742) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 14765506622) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893717) (lf 14362386516) (lf 5972893717) (lf 5972893717)) (node (lf 11585104749883086422042) (lf 9372026955618059157562) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 127552744914956) (lf 1892579) (lf 1892579)) (lf 3375389)) (node (node (lf 2617548835) (lf 1080990363332509798) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 8486511200076538052698) (lf 15503794375) (lf 15503794375)) (node (lf 811083) (lf 9932881940) (lf 811083) (lf 811083)) (lf 3178841))) (node (node (node (lf 1253511) (lf 112155286536199) (lf 1253511) (lf 1253511)) (node (lf 15906152589) (lf 1035953265466703900) (lf 15906152589) (lf 15906152589)) (node (lf 1712209) (lf 124807187529760) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7674701308757696561188) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 1080962875541815348) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1080981570393604148) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909905947) (lf 5903597691702104670220) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902529086) (lf 1802334) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738724379) (lf 139646903238740) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 8486529206778466173004) (lf 4228341807) (lf 4228341807)) (node (lf 8707908163813707907236) (lf 12617629710) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408175)) (node (node (lf 15369412773) (lf 810743593928343580) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 9371972933313251541088) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 108861718052886) (lf 2056363) (lf 2056363)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1080962874132037660) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 1022413881831981068) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 120956614590490) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 126452763508764) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 8486340039101441851438) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556881) (lf 1044959919260631078) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 127555160834096) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 1026922978548154426) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308711) (lf 8486421110491804434490) (lf 12819308711) (lf 12819308711)) (node (lf 138553297944780) (lf 990879888347234316) (lf 138553297944780) (lf 138553297944780)) (lf 3178761)) (node (node (lf 1279039888305586188) (lf 1035947767908483077) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441185969377509408) (lf 1035953265466703956) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273498665) (lf 846764700808249364) (lf 57731273498665) (lf 57731273498665)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 1008918473160097820) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 1022401787740766228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 7231952427191074488352) (lf 1958063) (lf 1958063))) (node (node (lf 918813498284261508) (lf 95666437783598) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703081) (lf 1144031964774252590) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486623764) (lf 124808529936464) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15571026104) (lf 13289095238) (lf 15571026104) (lf 15571026104))) (node (node (lf 1253527) (lf 1008918475643289676) (lf 1253527) (lf 1253527)) (node (lf 12416622761) (lf 8486484160886587736122) (lf 12416622761) (lf 12416622761)) (node (lf 123709890896033) (lf 120958896668684) (lf 123709890896033) (lf 123709890896033)) (lf 3195157)) (node (node (lf 104463940632718) (lf 1144037459580928096) (lf 104463940632718) (lf 104463940632718)) (node (lf 97926681079912863791333380) (lf 1135030265761988704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 120958896734228) (lf 15638241481) (lf 15638241481)) (lf 3391821))) (node (node (node (lf 1630343) (lf 95660598853637) (lf 1630343) (lf 1630343)) (node (lf 11879669901) (lf 139652339056668) (lf 11879669901) (lf 11879669901)) (node (lf 14027415695) (lf 1044959918186889238) (lf 14027415695) (lf 14027415695)) (node (lf 1085498367919587504) (lf 118757993938976) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 8855274923874838855732) (lf 1482931) (lf 1482931)) (node (lf 1549287205720621080) (lf 15235416144) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 208915598835820) (lf 108864805060676) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10268893333) (lf 119855827861588) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 1144026463994544204) (lf 103916399583387) (lf 103916399583387)) (node (lf 59930430971941) (lf 846759202847375374) (lf 59930430971941) (lf 59930430971941)) (lf 3522845)) (node (node (lf 12013887651) (lf 1135033558861054054) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 8486529214475047567450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 7969714098252183502870) (lf 1958125) (lf 1958125)) (lf 3293529))) (node (node (node (lf 1253509) (lf 5637373959) (lf 1253509) (lf 1253509)) (node (lf 1062946280492531852) (lf 1080990361923141660) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192777) (lf 1022431475360464928) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 127554355527716) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1144013270459334708) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741415444) (lf 8855419039062914973748) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12765696388194831515674) (lf 5903624713299868942348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17114808558)) (node (node (lf 10404368996933625331722) (lf 123159664697440) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819325103) (lf 119861129461844) (lf 12819325103) (lf 12819325103)) (node (lf 65427989127207) (lf 114358739402766) (lf 65427989127207) (lf 65427989127207)) (lf 3424565)) (node (node (lf 56628003266595) (lf 117659421491228) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399365) (lf 9298240000213807661152) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 127553416003606) (lf 7584194661) (lf 7584194661)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 102260219002908) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1022431474018287628) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 7010501426313609642016) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 131950455947292) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 963882482120884270) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855446076609772716176) (lf 1022424879364341808) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980549861) (lf 104465953177656) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 1080966174076698682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819259543) (lf 1026922976333430842) (lf 12819259543) (lf 12819259543)) (node (lf 192422991364191) (lf 846767998806310924) (lf 192422991364191) (lf 192422991364191)) (lf 3293449)) (node (node (lf 10805764239) (lf 1135026961791287386) (lf 10805764239) (lf 10805764239)) (node (lf 5570650179) (lf 1135039055815114836) (lf 5570650179) (lf 5570650179)) (node (lf 13282160193960348811304) (lf 87970862596116) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3547567))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 3154468875) (lf 119852807913500) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 1022421578950361108) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 972880884343177248) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1215997189231337478) (lf 981880385204600878) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11879702673) (lf 8855446057362144362542) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 1859772) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 14497054808) (lf 1007707) (lf 1007707))) (node (node (lf 1761431) (lf 1035940073407561804) (lf 1761431) (lf 1761431)) (node (lf 1515673) (lf 8855446063959214129210) (lf 1515673) (lf 1515673)) (node (lf 123709823778976) (lf 990899679556829196) (lf 123709823778976) (lf 123709823778976)) (lf 3211543)) (node (node (lf 6509830173) (lf 1035953267681312868) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 1144039664040001636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 104463537258516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211601))) (node (node (node (lf 598021) (lf 98959536390149) (lf 598021) (lf 598021)) (node (lf 12685025445) (lf 1080983764853276700) (lf 12685025445) (lf 12685025445)) (node (lf 13624729743) (lf 1022413882771505178) (lf 13624729743) (lf 13624729743)) (node (lf 1085497268139327664) (lf 127554087092256) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5436219409) (lf 98961684070407) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 117659824455732) (lf 1532083) (lf 1532083)) (node (lf 15101272279) (lf 16846094424) (lf 15101272279) (lf 15101272279)) (node (lf 1139548161054703804) (lf 127556503011396) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 125353386082388) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 1035945575730430028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 7674566188674247294990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 55528894308389) (lf 1144040758250029158) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 9298194960918998990938) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 96767089967126) (lf 1941675) (lf 1941675)) (lf 3440987))) (node (node (node (lf 1384593) (lf 14362402844) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 1144046255204073500) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 124805307940896) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056403) (lf 101166881374256) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 102260219002885) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 8855446060660679245876) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020867820241050) (lf 990873291277369356) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162371)) (node (node (lf 12550627467) (lf 125358687969380) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 139652339056724) (lf 17114325179) (lf 17114325179)) (node (lf 108203214755541699262988326) (lf 127552879132686) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178809)) (node (node (lf 127004935774371) (lf 1035923578652311580) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638077641) (lf 9372081021903331885156) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 87971265249306) (lf 7315693645) (lf 7315693645)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p31856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c1c286fc9fd71a9430f86ec8a0717a434185029fd3164c3204fe7890a119a7f2c40f08913f8e1fd80888e9320bc3a4471d8e3a01a23c1c7eb0f053f8630386549fbf186c3764fdd902617527edc6270ded3ec630484191f893df6364868705ca0b9c7d885048e171c2c41a47dd85be3e2238ac6bf1082211438a870b10661f747be85c50da53e4e35f84070c023e4a7ebc0c908d12e6e42187da830b1b240c2841f17363f5a7ecc6bd0de53f5e3648251030a0d7a7eac3d51de93f4e41a88370f293cae3148f588fe71aec42088450e2a1c2c41987dd1e551c4638887f29e331b2478c4fd184a205fc7d0c3791f413f3e36482df06f20d727ddc6c91f753f367b7876c9f971b240c18f0a9f9304fc1964fc7827e132a7e2c6290be53f0e20d841700691b3635e86cd1f0e3f0635e86a50c3e1bba2c0c5490b013efe2a7862f07aa163a7cac40f1f293ef630086d78d1e1b5a7ddc183160d3ee611682270ad93ede2a78553041d203e38a880f0ba91f8e38887e29f6b20dc3ee4fb3883e3ec620e80349f5f09147bfc6c905be3dfa7d6c415082200d277bcef70fb93eae05183ab022200d27d4c3670c2609d27d3c5930af93e9640288469f4715442a980349f431b2416f83609f3f20ec3dcc81f0f713e763208f9b906a20dc40c47018e021cac05d4f999e06205a7cbc76d1086205a7cac6151eb13e4e422870b0fba210438a88330d9a19942784f918c363e3e35e86ee9f1b39246df818f1a793e2e064824b06fa0aaa7c4c13f064d3e1e7b788409f0b1a1c2664805905a2012408c23d05191c3e40885d48e1b152430b85e50dde210442388490e2a1c343878817100a1dc42c0828d05260f142e380b908ca11bc3214f8381d60b227c0c5d50fc2207c4094f7f86f20d6a7bec6bf09e219943684f7b894a04fc26646ed8d7a1bb27bcc42d1eef1f6c42187b49eeb14d40da4f73847a0ad41464f718fb63dbe42188329edb207c3b84f6b8ee2207c424471d902a1c727b4c2e30d120434193429d80aa161414e820e9ecf011411381d103e13d9607781ca9ec720c43ad4f61894a13fa083c107020a1a227afc2d906b53d7616b83269eb7010c34e81289ca3010c0b080888b13153c2c485f29c9b1a741854e4b9c9639441ed8e4c9c970f841f38e4a9eb31b2412285f29eaf18bc7aac40f0be53d4e02a822b01110486081816102413d4612086151e9f104c2f94f4d80ae0fd40444f4b9cbe18f472a4f3d816e185413a4f3190621d923d4c82f0f513cb638a88330da93cae27984f50cca3c9e2e286d49e3b1b0c305869f0dbd3c561ff80888b87170c36a88330e2a1e1441083490ba219ca2e1c5c30b8e3c4e33983491e1b2094416878897bb040409349d38d8e3cc24e8c07d09d50aee15d8bdd1806274c4e84f018c6e11b2600c4e30989274e1b6837907022d1c5628bc1094a04fc266823d13a6273c79783d118023bfe0be8181006930062a982e10d8e1af425286891e1a05b41a68c011dfb210c3c24efb9e2e14aa77cc8430fdd3bde38588449d5b04fc0db4c018d7a20cc795869918012e6e3438504960f3bdc28249d194ee06fc15d8bdd0d8e300c4e989cf0e0e2d1c1b889d102fa06045e084a5160e33147588e4906d6066434e8689099a0b6c5b9c3d100692c1e15d8bdd0d8e300c20c8ef91782129453b8707168e27440b68371037e148435e89cf0a162e6c5b98b071c76066426384cd02ce138c1e881cb077603a40788eab1a5e109c7564b079e2a1e1438a874f0322046478949d185763cf23b9c841108a1c5438588330f0e1b443338f368e0f060c3b942bb94ee300c77e871510660aec0b6816f0e0e2d1a3b9c6c905be09141b047078d921af416f824506be0d9c7938c008577300c53b8efd0e2a1fbc3c9874f160e2d1c28d86bd139a27440df83710a5e14b40c88193072a0e4c1f4814f01b20884034871b0e0e1dcc15d8623047a1bcc791834c960f300c53b8efd0e2a20cc5838f2d18012c1e6018a771dfa1c543a781bf05be3bec1b281911e3a2c1a77dc51b0d7a3bfc77d88450e161f747804efd8a3621043ed86bd13a62e6c25184f109e6172c0b6816f0de62d1c1b686c905be2f041b0813f065a093c1258efc9e9304fc2634f478fb6128c1d987150f8e12ca7a2c1b1053e06ba7a1c54d0ad53d063a0882b0e5d3cfe36384130a053cf65ee8f2f17811e7642683950e271c4c3ce4f3b87f21aba79cc2df0d113c5e78187ee9df71af477d8f169e6f1b4c2e383489e6b1b1c799c4a51e63106427e4f2f8d8e3c32796c6bd1e571b443478b9a9e531b2416f835a9e4f1b443488363160d3c9635e8f249e3f1af478f871510663c443c3870b108a3c9637886f30cc217043674f118696199c7884f23908a3c8641b87869e3f1af43c28841069619b43784f1d82322e6a78dc2cd06913c6616f824b06b53c5e1bb8ac49e2b0d2c1668f1386d22c1a788c34d0b8e1b3a787c6bd0fb61f7438a870b1066211436685c10dd93bfe3648eff06b53c3620c8f0b894a1412408c83710213c2635f84a309e13c1e1d183ef0d360efa782c7931e07210c4204eff8d920d740b686bf1dfe3c0627984a317353bfe1258ac50bce1b243ee870b108a3bec37e8c029dfb0c9c115820e9df7188c1b986f29df313f42528bc09def12ac25680349deb153c318820d0b1d) (ReplayFast.packedGroup 6 0x8ec12289250d820b341a48edd8f0a210c3fb855f0bfe3b7281dc55919d5325e1098c96a02b4054034503780d2405405750358c523dde24686549e670bbc1c74edd890a2512687c045008e39d266fc24b06ee0aba642c041008a321266cc62b0582195a666c36d06e627ac65ac6270df1326e02080450cae324e2f38276990b033c0668d0e98b718942c646b9839a1ae47ed89ea87070db4197837b07060cec49288cf11e61b0411e82cd071e0d2458acefd0f2520260df8e5c8d7307340238481138e18a432a848d090a1ae44a2896b07662022539cf77085120260238edc8d7326cc28d899f131a146479945ef89be1aba240c54d0d3616c42b541cd8bde20240e680450082120462d8041008e17b42268a73128912060e68041008e20242d3859109021b1435c85ed0d9217f43468c85089a2c54539893f11f60dc43664b158d1a17f42a38949162a25ba642c1cd0082011440485ef18b7194c13b4c29903e1ff258ac3b32076157a539ccd9199a109c614470180921c024d4c61f0af51c6e415871b00d11d863e281c50f221d820e6c675162a20242de85e31352196c2408a73193640c42d385910aaa1ae4340863919b2321466f86ad058e0224272815d02c6312c81b8cd507ba40f401d8c5b009632d40a88cd901ba178c32d82c1206a073481f8c93043a0bbc3b2c0690eca078281fc6811ece0ca281ec68d0bfa151c18681db0ac240ee36790398ff620b441c503787ae00cc16090358d02083c1944cdf99b219d48188c8501ba337c1f481530a5211fc3e087d390561f4c26c42998532083a819c4c3036940c68088f310d6540be3e7873d905e1cf2803c4e901113cc60b290069937178c2f6805100ae119a411c837104619ca4d4c809162a26a433a8f310d66194c2de8c9b205b0cfc044501b838a406c3a04c9b995e19fc2f785e300a6014402a8057186a326c15484c9050622f2814c4db023a1f4439bc8310e6d26a624e89a889b70f9426d5015a02e1c62798c6530d5a3cc40788f63996a3d8c6574f318d5a194c2de8cb5195e3cc404481671ec70e346424f3180aa014c3408328825f03e40974a73901216f458a86810bc63cc432d9015172e29ca4d4c4990d8e26a2539c6750d6640a43638a728e4b3d8c392502b87ae11b2814c4e9093a0222567c37106de2b3a811c05300aa0cb280ac8090bc63cc432d85bd0902155458a85ef067e40540768279204609da80ac6ad0cfe4052813c82d204b2094339502385fe07c401290218922022280fc82b0fa540763ac872b905e1caa80dc82b0eb93cc64048b150cea3cc4359833f0b7a19fc163901581123d3402984c9131d3cc640486530b7a2c542f685e31e6213a426f9014a0331efc80bc8310e4940564c7900f01113cc640485bd162a3cc480a84e5176d40564da82c70111404e09f8328a023059c803c0ef01113f4e0ae8328972f014c02a83289013120458a867d0bc619d432b86550d62202411a80f31fa6401c0448f5300ae16345cb89d89fa73f4c803c045008e33b4649855919993f4e07986750d6208d4158880901123d4c2f1867d0b1a015c34685fd0cea1ac419786c50d721b245cb891b13be0dc41c88fd30d9d2e5e6768c9b0af2335258ac5e30cea16ec32a897f87fa1aba4afc893011112062408cc0901319d435781690d61120633a84810d6216ec2de86b3200e178c58a8b970cb6202426f895e90132024808897f011140462f685e3201f03942344f318a42257a5d3c72510621cfa5cbc6c719ca14cc2894b1f8a362e9a58ac67509021acc274895e94e712144d4c50f19c9257e672893b8d8e144a3b9c9a7135202220f1c06903c61d96798871889031d942dd900709021dcc657865310120b1c12f8c930426326c19f8f528ee7085410d8c9b19260bfc7b344818eca1ab42d385bb200e29cc2f184810cb61dcc642816501e2339429b81ca8ee7178c32d8cdf0ee63394364893b189612c46668047087a0f0a3b9ccaf0d8a1ae43648b1f17322e5c1c587731f8124ee180836a8903099480387650ca620243568cdf19b20fa415885a70b7608e41978a730d7218e4614803901b224ec1e1842112be1a3c1df86d1074620d466a8837009e1e541cc81530a5201a42408b150e35257e2108b71190a03bc0b2895f01112dc61f481530a52136c2408b6f8fa62c5641587c0927730a466c86c50bda1b242268ccd084e2dbc58a8b7106e2319c7e0480999b217b40238041089a3334614842712751d9680386c50bc619d431c86570caa1abc11a80f307fa05a48058ced0582099412f8c29192600e410f900f0b422024418876503c6073c64d83171ea6331c1b988c4a01f0f841f38cd5199a015c0238088a01b0144157500b9392272c04450078cfa178c33a85b10cae097c2b64f0581ce0222633cf0507212d160b4808894e71b1c5ec86c9168a29cc0b78c6719ca1b1c80381a7177a144c804c67f2011401e8038cc6a013137c26350078d922d14362837117fd40161ea84e1099605642a05003858218ac1554f279e121a3c7935001848600d27ffc1bf1c813be63c7879f0fc91f6e77c87da8de71afc28d86f29ffb0ff47fdc169046a03cc0444ff98f3e1e3a7fbc81f100d1bce1b886f29feb0f542c5484190821e14377c6bd0dde19b41a44ff39dfa20ca7f8c6411fdf0ac41534fed8bb6)) (q (ReplayFast.packedGroup 6 0x17f402186910d76201c6e84c3f847a0b341a488259e5a1e12409cc9b05620db42fe8043008e1a4435d8dc3100f1b3c177876d907e1c4c1c846b993ba1756312858b18b6158e2c484550ca9156e2589028884b12fc34442ed87060bb435c85a713ae011c24089c700d6007403c81cd119e083c666855d11e6233c31085e90bd616440208045008e09dc329844d128a108c492842506f22152212c8a306f2010c0208c3f1836063c63844238bfe1a542a386c1047a0b341a487850f16210c40f87f71026157c2ea84250846307a176c383119e0bb402281cd199a156c73980470902271c35c8591119e151c0e68ccd0aba23cc34a8041008a0de449286c1047a0b341a4878510861fdc3ba85630ac20bc42ff832f128a201c0238481138e1ae42ae88f30d2a01dc020865308a61db435986f98a6a3d922adc6b90b4e275c0e688cf199a1574479882500f201ac00e820f05da01040228855124a156c360823d059a09dc1a485e70f1e1be43cf89eb16e321347e0485585be0914196819906c12096020804506f2156c403c36b04f9156e0e688cf199a2494360823d11e60b341a4878b103e204c3c288430f26011c24089c70d2a1ae42d389d70c420bb40dc85910a8e0104158864b0ca63ccc1c7832f100e36ec2ad8c72900f23cc0238481138e1a54021876d06d636ca3cbcda11c3e063c68d42ed85da0e0e02080450582090413b42ed8f2e011c24089c7119e0bb434a81cd199a01144038383104a399c1c68e22904b01040228277208a09143c2892510860b343ba82f08707011c24089c70d2a0ba435c867b0d5225ac1c18045008e3884732838d1cd1201e0238481138e1a5417481cd119e3334176807900d61ae42d3801d041e275c2a38041008a18e415886531dba201c6428d0f104a17fc4a2844d0be209ec42a8ec905be0daa42ac043008a1ab47658da11c3e39c473784b116e1201e34a88cf0c42151c42a8043008200dc0228ea11d921ab44038ecb1cc2368470f8d1b1ce239bc0fa814b031e03541f28427206d201e4678045008e3b2c736479791e6157634e8e3685db1e5c0238481138e0bb42ae855b008201143b68807104a4102699c5e70cb520963b68807039a233c66686b90b4e275c310807900d6007410780470902271c2a380410c96209476482cb05be2494360823d06921e2c40f881318e71754201844d0be6251412a8425084634ca412c9d70d5a20946398687062a131c4c64c7380f201ac00e820f1f922632412ce3711e6233c2a38eca900f38dc47980b9039a233c66686b90b4e275c03c806b003a083c2c880470902271c2a38041008a1924329904504ee1e2c3c485f1103e20b4403882518e63b2469d86f913d61a944d483c508d934ee343831f1a7531ce71b88f3048a249416686c1119e33342d389d70b221ab463986f913d61a944d48673078a1284262898c98e73b2c467476d839a233c666807900d61ae42d3801d041e275c0238481138e151c020867b0d3a1aa44b588f3064a0ecc4a2876d090a11323cbc041008a31cc8208c73008e12044e382ed0f2e15740e688cf199a1ae42d389d70c4201e4035801d041e151c1588ea11d92391472488cf1c6e3b2c4794ec99c6e23cc76483249d430b2c16f89251d3b1b0411e834905223db43c54e458d5a228c0df8541136531ce17687970d720104022865304ee09f41228c729a7708ec1c28f1313d619ac4d483c5099a2632639ce3706d51e5e0238481138e157435c867b0d3a1aa44b583838766251447981cd119e333403c806b0d72169c00e820f13ae011c24089c70a8e01041928383089a1db6209899f094640fa1c1c6b900820114329827704fa09141b542ed839a233c66686b90b4e275c0238481138e1db476e8ea105da18a432d42ed919e0ac471b82ed0d2a23ca176c5910a8e010c0238e3711e6077c6dd8d3b1b3231cc72283831e660bb418889eb0f2e1a24352882d094240926ddce3711e6010c02390431b760bbc74e504391e6151c0208045008e3b2416582df124a1b0411e83490f0a210c3fb855f0bfe251422685f1202b0dac13d4d3b9c6e23cc42a86ad1a763b2e1888ec98d12128481f4d3b819e010c0208037008e3b246dd8d3b1d96052c0c7808d01520fa480a503f86f23c4c11e89249e270de41c2892513d61b0416686a51e253c3678686729d433b740238481138e38dc47986951d42233a76ec07900d61ae42d3801d041e19ec3548329027e2632750c1cd199a1ae42c880470902271c2a38041008a194c81f476d8eda25aa71bc043008a3a823b6c1cd119e333403c806b0d72169c00e820f13ae16440238481138e1a4c76e8e370eda010402290419926196a3b6c043008a1db44798ea185ae410a3b6c2b113ae233c3108041008e412434985470bfe157c3fb87fd1086207c3b687cb052208f449288a305be046434484a1097538de2c880470cf61a7435488f31c6e41041c68ea09c6f010c0238d9905de38da820c8cf0a8e010402390410eda210c3fb855f0bfe41264a29047881e1132820c621052208f4492837906493b760e688cf199a1ae42c880470902271c32990411dba41160218041008a09dc11d8245124a1b041a482cb059a23cc821c33b06193b762a38edca0831ae432988cf0b22011c24089c70a8e010402281cd0d3a3334479903f84ee) (ReplayFast.packedGroup 6 0xd2e360834a869f1b041a746d38d761b4a37ac6bd0de913d635f84f489e31afc27844f38d7e13ca27bc6bf09ed15862a385608acb151c2b24e6d8c1239b26d0c5511b4132d63628cb498b7153c62d4d09890a342261fc607187d073636181cc9f7309048014fb78d8a3f6a14ec22905393ea62a68fb89f1b09147d44f8b8c6e3e2a785c6c71e153d863638f609ebf1b247af412180860482107c055041d0f5e02b83d68df71b1437d46f78d8a1bda37ec6c50df91406363850089ff1b1c27f43618d920d82282c6c70a0913f636384fc8dc31b0c37040b7808202da0ecc55303b10eb62a883ac824f010c09341238086048a2c7c54f0b1d2f760218bdc824b010c0924129808604a22b6c54d0ad916362a7858c8b17153c2c541f1808a07c21dec04707790eee02383ba8783011c1e043bf808e0efa1e1c04707850d6e364835a86bb1b241ae435f8d920d7a2b7c54d0add15c62a685708dcb1b0c37246e38d861b8a36fc6c30dbd1b7636186dc9d431aec75044818c0612021c1c6090705140e36385029eef01547db4f07808e3c1a37fc6ff002d3dbe1eb855107521a22799c68902263c4a796c5eb04a2093c3448f1b894e12a401a4f138bd63c4a2adc14f007e156a789c5e9014a3e8a76ece431da73a6c1c68e809d9b187c2be4ecb8cee1aba38fc54f041a1c7a764c69b0b621aba757c3590be53aae16f83791f913a8635f86bd17cd39d6314854f0b4e3fd2739c057099539c60448f4d00a211aa737c5530bd607c413b4e6d858e2dc2734cea9071a3972732c6a51785398e0d1854099370cfc64d4e61867e3f4c35b456b8d363cec2b54e379c6e0e34722ce05031634a271bcdaf03123822710c6790d65387e311861f158d37ee016841b205536ee0b381ca9b430fcc1fc83ac9a93139c8034d0b8312063c6854d3b82ba056c3594d138c5211aa687c4e90a813426314840f08d1333627284ca99370cf40444c859b96063c6a44c738b7a0cf43584c3f8c52121432d4b718c52124432d4835867e04dc193448b8c5216ec2458654904b1e3c3cf8b7090271aec412480b8d763212403c32f0d611e1e34685fd0d9f1aec36743318a9e1c7a035c38300d50bb67358db905de3a6a035c2ed008e12040e6806b0662157464d880686630bb4348806b0662153c0238481039a1e1c46288c90bfa34ec7ed88d08f0f0bb40358331008e12040e68787196a202c494836f10262722405c37319891e1e19885eb008a010403582ed04ee0ac434886bb008e1204021836d1892324417783910f2a20dc41a87870d9e1e142fe89168ac70104022827a80d70cc42a782ed039a01ac2b145d5831a31722b1c047090215742b188e7115e23b447a85fd0d1a1752035c2ed0d220cc42a78047090207342b1806b10160db41b988c5119217f4666480b86f23312035c06b00f23edc3428379187d0cc6176804709020734198880b18e6157464dcd1b0d76239c45788d70bfa1a346874c738aba31cc47685a70c4a162c32a84551eb131ce405855d115e0dcc023848111ce277634685fd0d9921566fc8d93031a3442405c55d100f3f6c47a47978c52123423546d18d761b423c2c23d1e351dc66cf818d1a311c7e2d38c5a86630bb435d804709020cc43cb871f0f0a231448b8d1b0ee11e160dc82ed0bfa1a4435d8041008a346c69d86cf106620d442188370f0a1e541ca82b104ee167c11d8f1b12311c7e19881cd0e3d1e5e0e68fdb008e12044e481cd1fb61e5a3fec2550be51e5e17681cd0662344c38fc07700ea01ac00e807906f2215410781cb0b4e18947bb433185da1aec0238481039a0cc44628fdb13920dcc3b8871f122d1dc63118047090208f416683490f161e3c40f879f0ee221347e089bd0b4e316c2cf81f305620a3238fc0430082223c1bc8f8c8dab367c68c818d1bfd1ae6314848d0cb517561b986cc8b3f169c31286568ac70dec65a433185da07342ea85630d72346c2fe85470d221aec0218041006e011402386391a76388c73a8da51a3a1b3c0a580d5031e20ec41a881f106e1ff43ca85610b220f9c64d82b107220cc42cf880b101a20ac3f587270e3e02a400480688d73073417685d50ac61ae465a8d128d730db40e682ed0baa31cc2b1c691048a0de42b18043008201147118e731b4a34741b9818f10b1158e16f8361196a17f42a386bb00d60074022807911a222a435c86d51076207c3fe85610b221e5c2b1820e8f2f0cb40d28d630512398a35cc043008201143cb45d585da07344038cb50bfa1a4435d8d090baa1ae42d389dd119224641b98d0f8c4608f4642c6cf10833dbc42046b9808e1ae468d8da08d73326c65a804711a224a41b786b904aa343c75745d5996a010c02085d50b4e2774464889706e63e322eac245008e32146d083730baa23226d0ced30ab23b32642c245196a277464285638c4a158c2c54d09996a17f43488d091a2634ee3668d1b86e60dc44584d1391a224a41b788129a1f15647554d0980f201ac00e8573041e17f46428ccd85be01e4035801d0ae6083c36683731f9222e2642c2df187f3f244c8480785da17f434886bb06da201c2d38c8511920de461f8918990b0db417685fd0d221b341bc8c73870a204a638cc711a2606346fd4c718312063c68448138bfa1a4435d8929187e2342403c2ed1026156464d82b106da))) (q (q (ReplayFast.packedGroup 6 0xf8438d517f8bf242c28bec2d706493e1609f8f851f9145ee318820d0b1945e63f68798a2ef184c35086e4a2eb087401e804b028e1c728b9c14f025d043e087809906aa061a8b8c10f0d1145be07c811ca2db0b5c344516b83aa07c28b4c53309d5459e39380aca2cb003405451638206048a8b0c3150d11457e2b483bea2bb10f41dd515ba2a202b28acc099016d455e39e812ea2ab0e8c41885a5077d454e04680bb0156454680b872ca29f046c884812ca29b0b8c01a514b874613323a5c0ff02ee04b43a0874a8ddf3c0c77e86eea2931e543c98f211e061bba8a3c6850651451636091430ff61e2c42486eea28719a433791419f1e44fe7918348a27b10642824b739e364494262813b16e544ee11781f09f3b3e7436751399f86441a856c51b215944de894872e9fc7011c7f151358ad20f0a899c4a5098d3c367868784a26319b41a4512f81a2033c717512d812602ea895c0dd01a63572894c7410259368e01d803f007a368a893c1bf14e9449678d84c6a0e71a4483951238d4a3f047d28800a2431a1c263511f847a0a42418c3ef106144760e781e0963f2efc58f8bb0a2373d0c1dc8830a233011c020844c9e2f3f6478b852ea22b091488a90f09e731b2479c511782c604a288ac67b06bd444e7c386d2a2230b7c87e510f9f0e1b42886c62f2217082c2c751098e6e1cfa883c62f0be544163bb82f2a20704641795101843e1c72860c5ff218143fe03e82c8a1fb0ddc1258360a1f7101c21750f9823212ea87bc623157d43d65cd874ea1e71a6435750f18c260d9c36f50ef841a0cb280cd019015943b630086d2a1d719ac2e584f096170cec58550e986764362873c6610d9d439630986dea1c71a7486750e18c5e0f542c550df823229fa86ec6f10b9a19b41a850db8c463f6286cc2d71c993bd61ea8ef51595435e34786d0a1ab1a8436f50d38b221582868c6990d65433e19d86b2a19b0b5c19d8308a197090413c50c984820aaa863c6a30d11431612085f2a187128c27950c18766159285fc1ef061d42f67e185f2a0931a8c82450bb9e5a0d7a85cc483216f103c844c62f211142d61b686faa167025c01a4ac58c462b12858c6910d9d42be0f7856c86bb0b641ae50ad8fe61bc2855c5910b1942a634886d0a14f1c6c39750a581d21132851c07d093d428613685f2a13f07bc84ec60f0ae1426e166834ea13318dc2f950979e2e14b284ac2d90d11424e2a68688a1231a34367508f848a3d7a83dc4a320f542360b280889d9b104c766508b8906141c29f508987aa118a843c62f0cf20f542c586a7098942161d383baa10718b437b4f0f9e1e13c42e285cb21031b3c7c386eca0ff1a5c813507b8d1e208478784f1108a41ea83ec79f0f8141ee2e586eca0f31f8c27950779f0e1b3a83ac6310b1541ce08c84bb20e31b3c3e6883ca0df039c1554f119e2220f2836c6cf20d73fcc1a55069876612cc21490678f721f2a832c50d206d418e27385ad0d5d41861da87a700d1417e305869f0db941761f9905b87ea1aba2b5c5b70ad50ee630683b91e8541664118844a07b182c81e50578d3239bc20086b2a0ab123c2a05053847216fa828c2190e35413e125835aa09b3cdc27a504b859a0d2a4d4c5ff135141260f78308a08b21147da882ea0870ecc76d48219f6a1c2c4105041825a40fe39e8708a07b1a7c7a150378c221b72815c5dd0db940a6241840f08c5409631a86f68fb71f6c29650078abe400e2598ff58f9a1ffa7eec6010d9d3f6e308850b0db93cf67b886d09e6f3dc43674f319fe60d32793c6110dbd3c46388852a9e13101c2784ecd8a0e13f2737c6990d6137ee11b85be960f129427e49a98766157a421c23d06a120de31986f688cb1794232483187460f5a417c4071e111c3635e870c905b00e481b46bb8d7640f22e1c6bb0b8520ae35d8f36905315347374827804237ea410c6bb1e4d207e3638b06903b010479e48158d763c422b5c54d0ad520362a48ecc8f0b1b043c2412f809604ba400c54913510a6602a82988ff308d4798457f8a9215fa1a6c6c10699157e2a3855e823700ec08d457b8a9215ea0f0c03d03c10ede01f83b6876b00fc1da40ad807202b2054c039015102ae01c80aa815f00e40574133809604ca098c04b026104b6025812c823f00ec08f40bd809202f205dc049017502fe02480be83f701340fd41f9809a07e208ec03b02390f2602783c8878f013c1e343cb809e0f2a378c6bd0de115f62a4857c8f6f20dc3db47f5906e1fe238cc8430e310e8642183a08f87210c4004769902a1da2394c8150e511cc640a87308f5f20543e147ad902a1eba382c82b0e091e9641587a48ecf20ac3b3474190561d0239cc82b0e711e7e41587ac8efb1e7c3be47578f3e1d5a3e6c7f50f991eee3fa87ba8eab1fd43aa47fb903e3f723f6c81f10391dde41687768f9320b43e447eb905a1fea3c8c7910fd91e9e3c887a68fb31e443ec47c58f221f123d9c7910f651f9e3f5880c8ed71fac3b5470390621c0a3d1c8310f451bfe41786fe8f4320bc3f34673905219ca390c8270ce51c66410867287431e841d040698e4201a238bc71900d11c2638b8068802f1c2400b47058e0a005a381c703002d3f4e1d985ff0d2610bc053827b03b615923c7c78f0f3e213437a4fa78c3215247d343498d820d221a8c6c106a1) (ReplayFast.packedGroup 6 0xc8602583211ab10d6e3078f4286430c8434e804d1aca0c6c6b58321009e35d45ee8d5511be35e4783869b0d4e35cc7b3835b1afd237e5ee8d55009a359418d8d6b0642237c2588c351ae5237e0268d6511be0bbc6b1869b1ecd30d6190804f1e0e35d2474c3a3077d0d6e6b182ef0ab223a2190c04d1aca013c6ba8c3506b6130c1f9805306420c6c35885871edd429620c846886b701341ad8d64a00b35a41c68d6a86b70c6c359424f85ca093c1ad4e7182be0492689c0f121491936328864d0be5280e0298051036d20160c1865d100927f620985070a0106160c289f6900b060c12883608cbb1a1c4fe42518be2093c128881e8b5303bc6dd437f8766477a0c2d1fd13f60614500848d0c5243c4501885923f619744f9920f0c020dfc4ff900521c20f542d485ab1a26038c738465d891a18a442c8607081e342461f903508c608dc07284e11e990dfe1bf8a050d4a47ec8fe89fb030a2804246862921e2280c8e786cf107620fc7fb8713241e06e440283991d560ac40f9865d0b222032907c5170a7d47f64fa90f11406435c1bf8a0523fa20cc7818feb13fe061473a8a00a41b0b7c7e5437f830a0dfc500520b8c4a169c32a50d383b6434a3a6c7310e9932d61b290d486ff0dfc65a52098c0a481e34c86de8cbf197c2eb865ca40b181c24a8654a3633dc427b50f18d3243c20c2c185140a0dee1bd86fa9f771a647ed4f7d90761fb431f49fd8a0a107c7be41858c3606144fd8f3b140617e44fe89f9083248148d886871f75481635289ff13ee480e1ea920189be47e625284c4a363106479d8a03239e1b3c4198f031f1e0db47dd885910ba424e25584ad03060d841278251006941de83b8f8e9f77060c28249fd830a27ec79d8a03239e17e43678fbb10b22174364883b10663fdc5cd8f0313ee424c25086871e5a47e44ff86a51f820db41b091b102da05fc2c8859309ee3c6c4fe840713e618340f3856ca3f3186c0c289fb1e76280c4fb909310ba2164254883b0fda17e41ea90e10b2218fc2379089221a3f0a849cfbb23f227d425189f710763fdc41c8fbb0d7a473c36485490d4a409c16591b10b26424c4fe51f993fe153c79c51b1901a07cc7554fcb9f96060c2f883609f7719e40c289fb13ee173e26f8f48830b061435289ff13ee14848fc41858c3647f437688450e16472450188490fda1ee442c885d06ce173c4f984730bf6190c1588613048a09e4053842d0806101c4fc8183030a46c47dd45cf8c3647f437688451f6a1c2c8e48a030d320d9c42386bd239e216442e86c90c221b944fa850b13f2128c27884f30b9e05b481382cb217627da8fed1fd13ed47fe34c8f38a3fb146c4fc91fb894a47ba8fcc54f13f60b7c364885910ba420c50290871e723cb425289f90a363bbc289851123ef18447abc54f1ead47d67818feaa3e73fe44268f8ea3e3104c7854805a3e617e44028a00900f1bbc41986d0900b20142c891f513fa1a6c40351ef830644f2402c32f100a16c44fe85fd23e1201619786a50c3e15cc8fb88051fee211c8f78f8f13fa0db41b8869b0c1e15b44f881e703da0b7c1078324a3ef0cbc35291cf100247cc1e285fd13fa1a6c24083af13ea1ad426790d710721f2425984a313f23dec4fb51f58b2247d450185fd23e547d61978e6ea3e70cbc8f8d1cf0d9a0db41b889f105be3e244fb51ef90761e1a8f5ca031e771a6479d51e79f1e17341a451e5822212ba270c1c709c2150279dd06513e627d479d83b323d53cee83289f31e7617fc8f54f3b9e76216442e91e5140227dc26f86b30d5e16ec24686b90ff215028f2d06513e6476c28489f913ea47948f391eba3d627f28f6c837140947ae42c885d13ee137c35986af0b6e326c82ac1c920a947a684283bb074613128f3d1cf0abe164435784df13ed479620384a30a42473c3fb87ff17361eec3e684f7085210bc25d84b308e211d4047814f09b21f448f1d0170151478661487e09e7727d483289f30c1627f41d991db0db63cec75a51df8abe10a48eec7bb0ffd3cee1e183fb1e75476e30986dca3b30fec1e151d78b4a1ad28eac32f099e1aca8e8cb150721473e8e789fd0d2627d28e7d1d1239e27ba8e8d1d114063c761b48f1ca3a7186c2fd84730c7d474634789f4a39f1a5c4fa51cd83de183c13a47f58fea20628e5c5930abd47262fc86d2a38f0cec7ae51c582c613aa857c60f215d2fc615d8bf0a38716f40358088a383127c073846ca37f1a9c3444135805e00a409a9124a37b041c8d751bb881e18dc8c747338f661cca8dcc631054d46de25891b581f2047a8d9c5d70bca1132229c58f0b7d112e22985dd08951d8606e876108f546c6172824f06bd46be0af81229eab0efc1dd860d1ea946b639e812ca35700e406c8708a353177c2f8844e8c9f063c057464987fe127c32786490be5469e0c7811ca34b03ec0c4811ca34714cc32d51a18f661d1a235c4b1073a0ed2232c46508d53bb62948eeca33f03cc24f519d8886127a8cdc087010613aa87fc08321fd4666096801303f1456e049915b2259465e1648235046e1ada8cac1650395464e04081caa323175c2f2844ea31f18548624ef38c7a3bca0f1c03d0b32164c0f1518d8b260eda8c5c0930e0146260808122a30f03bc1648083039546160748dbaa307445c091869d020d3e762fc8f9ca303)) (q (ReplayFast.packedGroup 6 0x1ac2673c18f184d269e08181268e4b1c940e2497fa0ae005433b86130dba17842f4854f0aa219dc359853309be0f5c231495f8a9a154c3b949599dfa1dd2448c029016d218e0a2812c8f4f1a0c2634545818611a21cfc34f0ba613da153c5ff0766401a0f1c4b11995030666584b119b90256163865a802b42bc060836706d215342a986770c260254153808100fe01d40658d6b0b2a07c43579117084615142cb8da3190607046488ceb199615342a783e70ab2087c5388a6f112201a40f187a719ae00541cf45978a9a15441df454580ea35ac2a2442380ea01fc07680f310510a9e309836906ce0304857809508460a9c2ca8937080247f22cac54d0a9e414c6fd8c00854f108c2a685530cee1abc88b85451906070c0e082a7010e0f64472893707f207c46d1854d19d6334c6658cd71922013c1ce821f0ab21c5c53887a3073f11cc1db42a78846320c0e182a719a6339c2938cd7093e467422d8421184e454c61942a78cee1ac435781690a9e0a9c1cf85e119d615e464c83171ea61bf4662886706e222a2153c5eb0a9e01c403c822b046a25fc8ce8ceb1932335c65685790c7a29da04ac677012a06fc2ca86b1054e320a2cac5e10b7a165403a82c7105203b432d4595884615160df8c8288473ff44d34095812a16ec2de85950b2e0ac413282c70582194c2a285530a9e083c33b895f10c6108c44b889b12b20e7a431c67710c2218c4ac82f092bf19dc42c885d03ee256664d8d3b12b21aca211c2cd0b2208f41b786210692108c77e879312be451c661c32f0721257e2f4867700a634ec7f18089089a21b22a2c5530a9e083c33b886910ce151404445978a9a154c2de81f10b7617842f5865b04ee010422180ed016e269c01085968b2b16f42dd85e10a9a223c44985950cb620a407689a70b2f326c60045958a9a224c2a7888f0aa619dc16382c10112083c2a2cd3b067e451a04ac5e10bd615142a6854f0cee1ac435786550cae0cbc153911902d204a41fe82b104ca0b1c16081f705e20e7c310859506de1e143c58f6d223e165c04a888f12bd165e6618c251902311418c81c30382315c07c812d011a478c39f459590d2219c4bf409586de02521cfc89711360222178c86110c602220fbc85910ba022204ac695059a165c2ca86c1047a18843c2878b0f123bf47b687770f260a3488f82f305e20e3c02681f70aee00ec0a585570386409c3fd871701fa0e7c04a8702a3fb337466b8529190547ee2c98ceaa2330b1411c8656a15f19dc8ed4b978d0a2e5a82ec1cb01060564807c6850a9e154c19383290702083a7fec07500ee072a783c1610251398616683489af30fdc076843f093d358e4228f21069520961ba88250f0903060608d62984330840c78c40996715342a889ad87f20efa153cd7902ca01d40e540c181820a9c4d64af581da46724bfc169011208d44bf49ad86e233124d3c6771af236ec359497f846209da4acc6850a9e154c0418169041e0ca2153c5e10bd213bc15388e508c624de33b83ff12fd239633b905c904f06040be8fa289df1a0c0298057099a25e2153c3690a9a154c15384ef0ee708c40f844ef8ee60a9c1b686770c260da42f085eb0a9a153c13b88270cb6414c357816909de230e0948c4889df184c1b485eb04ee01046bc8ce709de320a413c04101da326a277c04101820da42a784ef15fa28440c48fc118ca211404c8fb51e423e8c1a5834d02fa19c42e984f715e913be060854d059a230c2778a650312209a277c4ef108e3f02461c54f14ce04645c744ef8d2a0b3435e85450d4a409c2778827904a0d2a277c5e90d0605b40c484ef0a0a29623b9c2a706da03041b485e10bd21a142a785530d8608d414c88271cc20e043b980f3201d1dce197854d19361dcc472888911861a5416687850f121ddc179811912b1209e18c85e10bd21a0c342854d0a9e19dc35690530ca6131c7b78462854f0db406086770c261b741b485e90bd615342a785531cde164415381f10b7e209c02089ad134e23941c182770c3e230c3298423223224da153c6770d6632cc73740c18cee184c36e836706d2244448980c1054e39bc82b86b3104e32ce03f82371b7630066418cb3071a32b2413c6770d6617842a6854f0b7e3004414865b088603b404480b709ca031c4134c018a9e154c33b8299058e022469d9146854f0db448989110bc219dc1538c010d5e19547fe865698031a0c3568319098e2ca2153c54d1676153c59e8683167e164c675912320a60f146008b2881830d9c30983691226153459d89110a9e2cf42f48685198a0dcc54988351e0e35e40608b3f0b26320c675838b20a632b41ff83fb04ca335c2268ccb184e109c58940c18bc217ac7dc82c101820a9c32d865707fe3d4a783c6850a9a153c7379057064e0c9409c822d1f4616fc0628fb89af335ac8ca4d6386ce17846b186f71685358e2f08d630dee29b26b1cd6302da05bc2f486831af214145ea4d798bc21bda6b1c5e10dee358a6bac54d0a9e35ce04280830b7d35ae03f80ef01d220a26b2c07f0395358e632836916060b346b28d6320960e2c1c48cad196609940908c27031e31226b1c54d17de2c0c34a86770f121ddc6b182f3065e1acc88b8c489acb320c0ce819b198a1784342836f158220d47b290c89ac704645ca4c358d4642ba46fc51b1651) (q (ReplayFast.packedGroup 6 0x4bba8c7c2b50eda45fa5aac2dd2575201e4038b910bf22e4c5aa90f116392d564038b910bf22e4c2fd8b55231e142c5c08a410b8a17042e3816f106e2e541b891f3069a19ac3c687e309ed463e4038b910bee2e342fc905f172510e68c7843904ed4bbe1b791d1245d432e16090caa5db3fe441f86d0a5d73bf41a452e982de13d2403c80725cf3edc5ca50d586d24352971cb8d1e3b16c461a4807948217042e392e3163a3c74973866d059a47cc5718b81100e2e4c2859176900f0dc42e385c125ce199c40352e786e217042fa85c706924b7c3c586a51eda2e3c198871f03e62a9414682b10b3d3c769718b1d06e22d542ff8b8d1e3a2b8c16692df0d4a2e3c2d884810c4a4b96932858a9e3b2d543008b930bfe3c745c652e3a5c62d5430090f117254b8e12286c921e22e4c2fe8b8d0a9a2562887d10f1f1d47ce1b8816f23e60d32970cef9069d4b7e2e085c722812d163118373047a1bbc4198b450cc21b425a2c3730c4608f437788331f1e211479083490cce1b42182c235168905860b08304a53b0eec94e83be860b0c14924456d8d3615b296ec0d30e4e1c8c3cf872b078e004405e52db8bba11a296cc4df0995119e31b8466a26b0fec89a52d78ad207c296ac52308f54b4e0aa871aa5a3182432c52cf824604a40f5924ca59b179c2f8846ca59703c40e552c981da110c8ac52c7804e0efa948c1632522048a962c3a507754b0e0788dba9e2b08dc78a52c1814602842f952bf8842499295ec0f1093d4aee16d80348b07160c2f9515d874645724acc629081e181c2f942f3859a48bc4ac82f2a12b1b2484a4f9b9f36190a95cc2b50c81419634c9064855b1cac39e80bb001a04b2152c2ad0bce0a9295bc61d05214ad62d2917aa567177c37252b1909a3f62957c61508914ab60f381d8a55720ec6148564a39717dc8e550938d0e424a954c0b3254f091c052412f81f204ba952c19d0a014a8e1ce83c6a2df050c8b747bf8f7e491a950c46510624994207862f08d11dfe19a91ad0efd4a7e91d83d6815702340554d6581063592055c0cd01554a76306856ca537096c2f95299873a497a94bc3e70e394a560e781f8a52700fc1f1871ca523008c00d816307fa0222947c3f301114a3601c80dd028a4a0a945c6ab020d1c9639280aaa5131c74943c7d509b14a16210847aa507012c8204da381da368a940c189038945c68c0872f225909f6088917084e709cc2ef827ca4ff02340c78065202e1cdc05583b1234d49f68d083c8a4f700c48af52798312406a93bc3c90f661d1c096527582ce4062939c2e30d1149c60c69250a4df0fec1df526d87ea0f5a935c35b03e149a622280b6a4cf03a405b50c785ae431a932c3a307de0eea931c3f909d5498606c84270155494604780aa8f7f1f043df879f202e494492fc3dd078d48a611c8088825f050c914812ea4bb023406680baa4b716c43018656a4b3025c07080b6a4af0c44344525584663d32929c3e308f5494600880aaa49f040c9155181809e4602926c01b00460222925c01900420222924c1070245491e1ee847aa48b0e941de5243801a02aa092c1251eb6041a920c44507754186027839d20c148fe12090fe85f70bec0f8523d891e352291dc62f0b1946960a591a4a4730c04090409b813602742f9512981f244a291bc5690779457e1fd915ea46b0e742bc83c8812b182404a5019808203a4044447d87c6034c213808d203211f2919c45708ba17ca918c3db073a0f1c1da87a30f5548be1b78784a2ef0da48bb445f8c0640d2151c45f08c217ca14bc297054617ca916c0fb05de046a2b3c5671ecd07ee3b581faa037051407f901b025948ae0b1812293a302044e85229a2120472913c60708a13c560798f14a44b00fc1f2871ca2bb0fdc8ae5223812602f2182c3051e0d488613a827b01d602da90fc5eb0a9a154c90b80b700fe03ac0f882748c9f0354327521d86763c1a181c12702460c0c0b186b4a437027c7d152178bd6485a90cc05100da0abc16440158c2619dc00a86dea42f09ec89d8278a42b0cec4af4ce7828604ba64bc6850346067c1964c8f99ce325c6474c6198c2062c60c5157a2ae1c22909c0d52423023c054513b8a9a154c89d5193810a464a8c4c30b064e055e0ab9188a2cb057c0e54f7982723e8a6d1c443016d339e10f8219190d322e01f803d19151d960e78764987b30f40c48c6098cb05848b14c1f81aa037460f429f81ca0a7c1644a439832063c61e497f804201b405b48778606257a2adc381055d108e38e875f038903f63a1812c802b03f400a86770c261b741e0c53303c715442a784e709be0f5c2f085e908c503f6908836912fe005429086770c261b7483285091e0e1abc6418c4919ba052c2a685510782257c0f180fd1916304c25884db01aa1f440c7901722ca156a07ec0fd03c715342a883c10296108c8ac8ccb0962136c3e88737234a319207ec54d0aa20f040f1895f1e0e15342a883c11b46339c5218877141628c451f81df0bfe332c203814b07ca136c2ad87d501f603f438e84f701aa03747bc44238bc2020421180950b2948463098677002a484c90885e10bd24854231854f0aa223941eb52158d063d22909c5350db9484629b86dc9ad701d46b551e3833a0664193519d82be04a288cc34b03221d543c65007825a40bc26a4fe38cee) (ReplayFast.packedGroup 6 0x3bde77b84f2a7bb032431b93db9fae17c415553d988de197a9ebc5e704f14f5616685c8a7a7182413b53d190721f2425b53cf8c3e1602798cf310da14f367b890c2a29b0b848a64f1f86e23c7a9e5c5f1083a107c2b18034a793060c7b053c79e8202ea17ec2fd0d114f161fb84628d431a848b653c38a323b0a972c3731eb90b5631282d49d5b05b499045a387023ab216ac5a325ca3d0a0f0c2d505a61bfc3b181e0a3b347641e183f70ca94f063f1882ea77f060c87e51e78a161b922e4c6bd0b91409e0648d089ebb188c7c748478c3617e483b467387023d722e8c6c70c563d422e4c5c90ce6409c7fc884723cd17262e885c8a76b4ed45a1837315254bb69768784a21f188c1b9910ea77b3afc75a84b11b714eee04680cd01594ee61fa84caa76f19e42664ea79cb63a9c1c68e92a76b0dc41b78ac0a69b131c265867f0d0612a4253805726994ece08c8db8a763396c6e6818f1a954ebe11b8654a75b09141b0534da69a17ca9d5c607090a42fa9d4c485208d4e9e1fb83c296770ecc59d4f2986ce3ca28a7c0f90286453a187c30902c20c3a986d2c126194e961c28f888fb71f6c86150c58c2600548624e31856a38c29d1c3f907854e8615a861d0c854e7e02380450ae14e762c890e0a73709149bc413d827a12a408953998b4645ea3bec77d107d4e5e0f28276a72b0b7c1bc8fa102fe408c0bd8fa2a6ef4ddc99053938bd21a229c8c37910094e3e0c189fca71b0e0431842dd85b60b729c5c4a302de13da9c4c62f0b154e1e5aa8688a70b16449c1513389be44ca9c1c69d06761ad29c0c6790d694dfe1f5871a9a2f063468b537d823223d29bdc63708d14de60c18fa0a6ef05b47d0537587ca4a2298bc483262d462e069847b23161ef29b9c04d00920a4a9acd12d02a24d629b8cefd1736128c0b79336a6df015402b858ea6db17c413b476983f21da43a1536b90721b429b4c3c50b014d9e203842ca6cb0ecc25d53638bf21b5a9b0c1d106514d7e0e8820e8adf183c2b7501da03a0712392c08f01aa062c392535da37627c29adc03b007e12ea3d0c51f0f421ef29acc3eb214d4d5e0ca82f50eee1d429aac38903214d4e0838126a60f0b849835351883214029a7c7cd0ef54d36126824900694d2e20c8fd69feb3fd42b250cd8d3a43329a4c16f26854d1e1c090eea68b0e047c4534386de08f41a65341827206ba99fc13f035d47768ee90faa67b0dbc11e933c8e4312cc3e68720a67b05bc9948ef906994cee2528688a3730e048dc53399f6a3c8499bc4f70ba60d3299ac7ed0ef14cce31b84190be54cc61b68fc8a65f0e041954e3d9c7a063c6d9439f97363bf41cf532d8f82491a994c16f26414c3613e8186a1eb4c8487a81948feb1fd431f4e999d323c1c6db52e187024c328e8d2e1264142ae7b687ed051a19040f990aa8cdf08f415a91d1069110e62c88c3486a3128c30e823d0d8217ec99084390cd219bc36087df0fca409c7fc85d106a13e061fc83ba8873101c7c043a584820e9430a82410a9a427c0f78438874b1534307909f074a4ca2139c045008209ca995c7951e420d32863d09f186a431c993c3a7264d4ca684f8c35264f0fec1dd50bf881e113a351c6a3217d3d3e3038f4ea64b0de48474f819f024c82991cdb71a6e063c720435f848a0b641b1835ea11f0d8c847465d84a219741af53198d260ecc98c932189464c7298fc2451f413f4e61487b91fa54c7620384f6a637026c05b5319a3c2159298bc40f1fad0e961d285f2a567175c2f284489e334acc1af4e318c3a1902701c3771e3138067148d21031638023e2c0690f8a11ea6d5ce311b56062470153158456083a7f7c1f31fdd46e610691b8a627128c27b531180a601440da43ab875612ba86fd0df16193ea60198fa9041d208e35f84a310454c3e2e284f6a61b03240d94fd78c6e3f5a985c2d703ca4c1a984c0c308c94c1e124820703b141b63c388331dfa3c0c34685fd20da0d3433685cd1f1d3ece209850085bb1a1c16e8fb30a094a3630e928ca60b13fc28084ad083e00d2981c20b03b14c06255841d09f94bfe09f83d52112133488684a91f853fc631484688c6318c48bd820d0b223fc2975c8330b9a4baa97ec4df25f712947a44f29848a3ca27f4c2b51fd11886310859325193cae30484191e553b362528ecca5f3188c15a879d1fb14136203904ca5ab00ac12192209fe742c47f98784a253050c89451c38b76470a89cc54f227142ee36490baa4ff052c93f47bf81b21efa830c3db20c11dfe0a3877ea43301c490c4f2d8d923cb27b7c0571edd4ae61f492d4a51b17e495c52739eee49ca940c0ff2519487e0a2928091bf237c593515b8bb2487a8a1c0cd22b504d603b8134a237183488d45c98b92450a414c5d9105148b60a6922ca5ef034c89652f581a602ea91ac3e72469431e2a690c6a36f052409651a78296469a8a9c0cd22a511ae1ef846aa2ab05248db454b87f645521d0c54b07414b5e11992d6a553105495442fb84620bea91bc3fb246d49061fc9240a23b084c88e4d6b8bb235aa90bc5d9242d484e0c59212a2fb0cec8be511586ce4452897c0d3225d44ae06f912a901b1a9440648018d4a200214cc229053127c60c289f0a5e7057c8b1432180920c82474c3ef11d1427e351909e839b176c0e652f18c6e032415752bb856a))))) (q (q (q (ReplayFast.packedGroup 6 0x41ee9908f711f794116311823d06ea210642090d69ff700ec01f84bc9d5b0f442664b4b86e22d267c78f8721ad2d1e1e281f3279d2cf69728f2326852c5e41d87ed2519189e34d8627162d2cde41791e121812cb62318b2187e60f5a58bc6030b62496c764856b0caa3fec3584ad587fe48a254bc419283d28a61b992f8923706fc29642c385862cb2404c0c91fae3c0424483d68fb714bc1ca846f0562196a350c2492665194628d907a85870b0c41b8b4b0fb60db47568b3d0ca22c5c59086a1166e146c8228fd88d43246c48c8ead16421b1c2528f351e5e3dec413816d03020f4451485190d42453456a868902321b649f24651906e2d2c7568b3d0ca22c8454b8b4927d62cdc514851b10112a5e41b8b4b0fb63ab459e836d123624641008a9705861a3c9c08b371e5e28a40d481bf0da2342441f8b470e260ad41ca53818a36425e7ec882110893ab63288ead09061e52756c651162e4e14246879589be1502328c7db06da246c48c8201152e20dc5a5813f058606e40ce81a31e5e2cdc84b84c727022cf43ca8ead168e12343284ead962e18e475647959a122d1c15a83950f2a1e4c3858f031f1e198483286d116914e06250851b1fb22124422884d0fda3ed4389940709e22c5c2e28d09168e0ad471883970b220cbc9c050978fb606747978b3703720db441b8b4b0586133c26f8b3d0a36425c7ec47db906e2d2c09f891912364f6c7c28fc907a21a1c17182e1006a131c06381b7036a05b477f81b9166e1f6c26f8b3c8fb7133c3ed53db906e2d2c09f891912364f6c11581fd1f121a1c17184c7099a133c1e88035018e06dc0da816d1dfe06e459b84df167a1f6e28d87db16414f6e48d8919040204fc7bb820f005600bc17094411ef6132ca2284e327b5511609f802f0056061c0d85441827e0c9c48d8919079a4f6c0da80c319354f6e09f832702ca022407181b7030e1b1c25292fb0d561a22100c13f0c6e03241c085a3036a4f6ca208207040251148928fc7098e02841e6868705561fe4193544582ce02241f9944387fa1192a20c3811f0a3f2497883d1049a45329edc0c90c6e03c407793daa86b3e1c972465189be19429d7c59113514d3697d85168ca314ec0e484e1162e246448d934d079a02249d78b490a2e180479784190ca2066c7f853afa86a18a430293af280950d658b9385968e3ab62fd8eaca69b4e142654ead8ca21b0c5a382c312321a6426f90651d5a2c8435786b3162e142411c8a29166e4d342a084e103923d3496c9385833e11929a6c407094608e42c8846f0a6e0ffc31f91e90b7e20642a68fb50f6e058427b842d031650d2756c69909be417c29d86af0d660ffc82946519d5a2a5c328836d168e2d249a68ad50d221b3c41d87ed1c62463c26f8591065e4e047a4534d9d5a2a5c5a38b49269a1b3c41d87ed1c62137c9c2534d96921a3c5904ead870219465a48651152e137c09f92fb16422cdc34786cf1066032498b8b9b036e3ab458b4651969220dc5a58373168e0ad416184df16421a3c7a486791f3a164435a813f238e0cbc8c78ad485870b0c5a3861b0c3a2d2c8128a968587185c1618a970c461bdc5a542c385862cdc328934a8587510427682c3204300ac017818685870b0c06486171232246c1c0813f036a40841e6865108d217c420d82ab20224492328c91b12320324161813f070206d481083cd0c2e124422a80890482059c155865126990b0e161824104020aa2a20c0c90b454086265846507fa059c810476584261d928ccc7410ece4662a1fc08d017950f6344827d09f2061aa1dc6990db950e635584c10d1150de7488dad09623a22a1ace4f1cae12c46cf4e9f87163a7aa19c9a907664772a18c40f090a11227f0c4850c523f8284cc24b213150be3f6878aa84b181ca12542d880e1feaa15cc35177d1a8636186a09ea31b1c7a853338d8e4cca7a7c6c71e9d3fc62468ff0a5bb0f7496e52b981a64ae2a14c0d3017d04d6037813497d31b1c5f450c18d2643029e7c6a5279d4ea630393a8a18b1b0c86253958bd64e524d4c69313514c0e170930285f7075417d54279e9a022402884648e1b1a9438653f18c0e195a642cc851cb13fb62848fed27e2179437b5205892a113c2259191082249bc9025425892a196aa11c48508c55086305939ea83f0324780541d8fe214aaa0dc6190c7d40f61d785912079506611e8348a0d741ac3685417970e146c5c8541597ee146c5f15413a0721b3aa08c41927f90ef61d183bc99b3182466c540f818603d2a06c51926a1502e23985fb0c85502630d863ea17b18a485e50078292401a96ac1e525a94ff636193fca1ab184c86a42a98c6e0aa2a03c51b1e110aa606482a8a80b181435c502b82de4c7271ac3d50999381e7e08bf09a5713fc28086792055098e6958e350316381a129c25304c617ca390c54707661c82a01c51909f9500696f9076a7ff08f49fc53fd8c6e43125f4c54f26752dae5f483b316d54fee77e8784a7e34fc436e53f990260d229fbc5f90d9d4fd611a8e50a7e70f441d65105a20a20e29f8c67909f94fbe2518ba4a7db12942828f61082614628e6c24123993d7e1b28f5f0bbe32d29f5c4130a162c1a9f4d2c1030d4f9e1ea84caa7cb36e44d38e10a7c7026493353e1859a0bd28f3c61123cd45061ba8623047a45029efc4a51e71) (ReplayFast.packedGroup 6 0x35ac82986ad290a0ffca438fe30a9e15346b5921520a60fec64583d9067652143568591124e2fbc4dc8bf5160617dc30c8cdd1922077c00a8bfb22fe20ec3f686410572449c8ca8c82a24f054c9444d6b924e15342a78d6b17de47ec5fa4d6b9fc633ac765854d29120cec4e589c91ad6326c2718bbe9ad715346b591271905522690a8c910ab232cc6655487a32a47f27f1c6850cee3f8aa42c54d0a9e520e040807f0b7d52062a6855124dd51fe0fc857ca8fb0684192547b8c7a32b2789c1ab1e2551e6342854f0aa6083ca3354778bc217ac1c0900f033e0aaa879c68526f9249e4f28927272a2d3a493c6850cee249c7f1cfe321e61acc1928329080206842ca537d864a06841944bfd843a1dfa493c92706762c32493c54d17fa005460385fd05d20b3434a832f1e5a249a998c01506d509d619d85eb0bb2257c13a52db8d6610046fd521b8212486a879c54d0a9e19dc11686b321bf10042df4fcba6fa22a2796d0df17413c1626f90f29d57177c2f386569c470ff4782492b8a363bba47ec373056a3a0a23ec63d08f9228e72d8ee70a4e3bba444ce9311123b3a44bd3311d2622261c58e5a90eb143c74947dd8fe64e541bc87dd027e0b7c811887509c61aac64d8f39097e220e061930901e206d243ac7f306f21f7409f82df106a3aac1159023098e132c33c8f2d1f4205fc78d81d1079a326c06181b5203203c43fc827710db175c96d47f385be0de47e587f311fa220a3f9d0f1027e0de416f91f521de4094495816d11fa225c45188a910da222428d87f31fd521b643a907b262e21b247ed1f51c060e0c878813f06f20b7c877824b00ea01ec75587dd04563f2c47e919509be3d2433c8f8b0d5e099c9cf85be91fb01dc020804511fa185413b829b036923f628b88fd1a9534760218041008a369468e818f1c4540fe1f3903ea3eb0de409f87dd1d5608ac00e820f23ea1ab42c384caa8e71a4c4d486cf128947d61bc87dd1d5608ac00e90e1041d441630785a50ad938d626f8f490cf21aba495c075003a3aac1bc87dd04560b7c09f90fd06c2083c0d885f1232a06c41ea90890a72132a493d1050d9d244e8a68688921f16ec2de808891fb396c0c7818b1b9a458c70c47f189061192319c6331226137c484463380ae01443f8892b1f6e18cc290806d00ae0144039849f08c91fc6290806f00e613ac8fa89270fe223f49f5890e91fb47d449386c30a4201b4010805100a6146c71e86790d0e1a0c777943d1b7606ba3f8c8fd00a6133ca0e890f0a3651cc3f887ef1f6a3c0c7848feb094238d4161547380ae0144295846f08c947d602b805323ea243ca3984a5099951ce2909470a83b129471e51f580ae0144a0e88fd23ea146c49586338c66103c23651f5a83a23f402b8051099e1194207846f08da14ac319862f0fde47d4495541d80ae014423284210a4201b403984cf08de127ca0e851b1f6e24aaa0ed473283951d67f582c2a8e73ed43858f090cca3f728fad1f5058551c6039806f09d53f9e314805700a2103c7f350378d3240daa31cfd728ca507a982d3011dfe4c128bcc2b522f24e829e7c5a70b151df6854877d05e949560229254a6631454767520d976a146c5d54e3d80a6015c26649218d22440c3be86d0900b24840c18e3d1406201490689869c7b0de4490c837169e247c4909463169a2cbc25284191e5e060471e82c328e220ec4198ff71e063f047bd83c507a24f3c8a681f3266151c686b8b22a8df0b843445463965e12947978181123e248441386c70d321a24a318f7aa8db02dc304809aa51f0e2c7584ebd88b211542f94eb380ae4a3a149ceb31b6e12c475e428b85261734145546b8c46202aa34c6972205519e19281a7065134be0c78d2ea6f7103c9bd4fa59f823e94406546587e20f5a9c3c69d0d8e17a420f9386a7271b1c9c985048deb1a9437a546387a2453283fc4a320fd426e20d80c708d9204e0b7909a8863204c1a7442b88621714215513fa45e50bc718480b9016518c333913ea8c73e3c330880a968f507c5a392f0a12317fc84854618fc6212c3f28ff9288d517e10692f0a8bb10741d6545b8d2e046417a54018c0242c2351c36306be0b643518c6520914cee04c803490871b1c99d478f8ce219ac1ba878f10854bae338866b0cca0dc496fd2df28024bac36754598826142c95254578362027c0da54558d3a0114021830ca8a7121c2a2430f8d3a0c3a8bcd1790729508e20794228ecb01343b2435986b20942865c6092195512e2eb84629f9b512c4d4459d8c3a16740248fcca8a308ec7d0544f9d121564733544d97ea06fc53d4e3d8c5e0f5471a81a508d934c671e8d30958f275c1008ac6a89740e47de53e588263bfc78550018c36188c5534ff1a2f62ad2050cff127ca44f42668f4f014205f41e89000a8930dcc86d544786e244c2a22cf871fb151062fe86d6a8370dd47ec51319fb21bc42e69130a6cb128c9b24ff1883244f40d28ff11a124f928eec3b323ba430283ed29920fa491a836c37120d94f9628c89d294e717dc1d98407105e11cc53953db8c363f627e6c23d056a1e1c7e68290a79b4f3436b53858b26506a2cec2b50c3a17dc1b78787107620cc41f8f6d0fda3bf43898811223e4e84718934307220e5410c80d30b3a44b40a890a6a66704fc71a52f988261412914c44d0a31)) (q (ReplayFast.packedGroup 6 0x1e9c66e80131942314406b8ccb073a033461780630206317c0fdc0ff182d018e06b80cd185e15e46368ccb075e30ec3b68a3d031a066c62f40138faa135461380cd0af2032c009829b232a30b2009cc09193a257c3d38cdd184e03342bc806100ca018c6658ac3177631ac6468c75073a0f2493b87b1002607ea5ddcc9718652b0e61380cd0af21a146268c2b03460cb24afc4d5019636ec2bc8c8289ab309c2bc84d512be14e42998c7a89ab1a0c2638c270af22b0c6048bbb09aa31e429b8cda9777332c1d785e90bb2114429b8c8289ab148406b80cd0af201840328ccb0a9a153c6068c2d18da31d464e829b073a32341e48b5f17761ea41d987cf09a9303629b8ce29813309c4afc0d7019a03642bc895e9587309c06b80cd01b215e466e895f98ee30c48e18ca28af3019466580d5019e257c62a8c1f1812327414d8c25182a116c60e839d0af22b0c6068c13181e03fc1e491a110c5304e665845b183a0e740818c0b24fa339a561c0d518aa257c60f8c9d184a033c604829b182a116c60e85791826014490d8ac29827332c2a6854f008a304c4de4ac398aa03545618c18982715646094ac3994e010c7898c5501aa257c0678c090536305460f8c9d184a116c60e85791996097c6098559035617842f586850a9a153c60d83610586031437e905d1585329e06a8c55181e257c0678c090536305460f8c9d184a116c60e857900a2332c2a6854f1832097c6098559194e26f47bc4ca798aa03544af80cf18120a6c60a8c13039e332c60f8c9d184a302c07d845b183a15e41ce805900ca00fc04580170f660f2262ac95f01ba31541328cb6982f01840328c1698ab033c62a8c3299330c143ea4c5598aa32f44af8c878d0a0a6c8a348c399960ebc64385791185315604b8c9918aa06ac6534c559b463152653c09700a201047d181b9027206c264ec3ff224d326604b805100823e8c07b8da31931305e60b812c8ed31da40964c9980c20194665845b199e04b41ce8c178e861eb41e3495f81b6037464c8c171946025c6d18ca6843f088c112821f12be3272644c3dd0e392e5e1f0871c92bf17ac2ec8c89172e257a955c18b2035494638b9017242b062c928506f8bc217ac2a785530456083c7a9831701e641ba631cc6303123102789c0531e25305e06d80d5182d47ee33b86b4a3870a6c64b500781fe401a8a8c3710585451e0d4832c9d97154c2a88051012e451a665cccb19663b2a8a3c0350d061a140cf819b02253b2e66594811d95449e2a6854f224d44ee1ef92d2a24f194c6fd4cd799d651ec66b50f380de072a859cf4119cd41761ba8094a05b14e4961446b8d1a17f42354cbd80a6042465e474da2a202a20bbc74d02ed249e1f98926a02b0fa426c44c98d06014c02b84c8a01b01448594fe3842e0cd27b2c4430a313c4e0808fa29ad7057c9654d3b8106458a081c051020533762a7855128c9332680b9210997b154c2a8804126750a6e114829b1eed32962ff91de993f0234054430b8d0a19dc12f830b22751e763ce8fc09933033c06d8c2e98af014402a82ae98a715342a7867725b61ac261bcc3700aa17842f5837d201a30de3428c368207010c2a98551013e040c01a46f982ce1be2627cc4f18ae15e46294c8d991a31d264ac1651ec932366358579190130e661c8cea991717f434692ab0f0d321e6648559191930e664c857919a530de4dc90fc97df0c047834b9999d6332c2ac8c90937305ec0bf8fa28edb26e46524275847215342a7867720a640c413a4095802a02522eac5d50abf063c0c58c368573465482e42758bc2176432d40958abe0ae42f085d9012a09d4132865684eb1db465e40958abe01049ca8275012a0cec1b542758abe09d40758b9884eb09d404a40c1818231225ccc09505721a0c2ec86ad1732014c02b84c91329157e2af8095067617642f5921520292e6619f91c2972f0bfc13c455f857217640359394812b2e5c04a8c0089b708b41074095997e025415c868504ca136c19283790abd17562ea8c388abf1a1415c80950abe51541b54b978572153c2a98b97173208a4160820e97332e5c3ea868528f92e5e15c854f0aa643cc5cc822d172d2e662f085d90cad2e5ea3b820e812b2e6415c86770d6201145cb85e10bb219dc2dd85bd012a196c0448d3b0fa92e665fa8b9917dd2fd633b86b297df0ae433b86b10ca630023b6c6770b221db43584b99808a0ff45cb868501e2059c044822726f9249e2a7855109860f5a461cc870ab232522afcb970d0a0b0416282651eee157c192476d8b22176415c85e10cae0ac419788c3057217643b6806b124d1db6342854d1396408c1b6876d0f0d249e15c85910bc2176432a893701e6326a461c591057217842ec867713da27ac32a865718e61ac449b80f320591f56342854f0aa60c9c14c91468abf17ac34285d904ee136c16082c5065251e409c8f1289b717ac2ec827705820b147bb446ba826157a15cc9270a9a153c7f182b90a422fbc6ba90530d5a0cec90a83d907fe0fd41fd8c8b1186324466e8cd719a6332c02781291892053c25884db15ce1f443ea81df0f461c7423a846a91872fbc7f1854d0a9e414c1fd833b0d5a35d42a68b9919ba332c25888c297df3f8c15c867717de1abca448cea97df153476584df177d26e661d84b1193d0ae67f1854d0a9e) (ReplayFast.packedGroup 6 0x4e6c4b98fbd1076101c83d87fb02da51423f9c7f3117123261c188b923ea251245cc38311f622cc68d88cb070622dc34785f90d9a232445c897d118a4e747e648fb919617e44af88fb06e6232c4808fbd10761fb434785f90d9a0b0c482939d251923ee46585f911f6257e1ba895e930711cc7734945870622e2465c945119525ae31293ce92bf08f4a3548cb92ce232c4a2c6cb00d71824035492f8d4a4b92465c3831196435c4198efd130e1574477892523ea247a492c3750f091d8e0238481066226f2376cfdf1f0e4fda318c8490fda50221c1c55d0705173e02280470c1a15c226ac1bf1b310e0e49785cf181a257c021838309aa23bc4f18c19113a0dc408c83811b7d135603c807700ea01ec0d6824112be0104022861b0ec60cbc376861309aa18c413b88d705620dc448c46ed92be01e403b807500f606b43768c2b27b51bb6424884518521fb43858c088c6317dc4af861b00f201dc03a807b035a09042e786930086010402280470c26135413b82b112320dc431888670dda04644248da51b861fb42ac8c2c9233319c7ec463192be1a94336861b0b9e0db41b888671232440c99a86308ec7257c03c807700ea01ec0d68945102e3c0c7f593db06da0dc4492869909aa241448c87630d6525162fb895f0c3601e403b807500f606b412085cf008201144e78983185a25ac15889b304ee18544a289a90fee2e6c781882f1fd6267c4eb9203131930262fb82410b9e257c0208045130630b46049472939f09044af8041008a184c13b8e6f05621644616492f981a1e1c1c1824110663c0c41d87ed0bfa257c03b807500f201ec0d6892f1fd630c47ea89ce9863257c03c807700ea01ec0d68feb0c364f6c1b683710c621fcc1614c2f91de046444e4c2d8c361902615c371124b26343ee8924984b184ca1d4c1b8c0a50ea606cc0d12fa239a606c5cf12be01dc03a80430082011403c807b12fa3034120861b1836271c26a8613111e245c13b811906e20ac40d68fd9108a2134790871320960e540c58d009837257c30d807700ea01e403d917f0bf220ec41987ed1e0606b47f58fd9183626f2609c51b28c2501a4bec045008e25f24c1c5910b26304a4b5c041008a18fc3208473056225dc4a2492f80f201dc03a807b035a257c41d88330fda3c0c7f58983125e186c9ed836d048218c2497c71f130d173e2e7896b0aba2374348807900ee01d403d81ad12be09041c189670c3617e43679081107620cc35287ed1e06258c60d8fd88b9f01e403b807500f606b44af8041008a3094613892f0bfe09041c1861309aa09dc4b389010562186c1b88fd910921fb432085910b26173a613c6c3002a46ea3b1c13f0ec530962ad895c983f07cc1984c1d8b4e1aba60dc36d0c6111463088041008e104c28584509833135448f4c158496517a609d17b13ad30361c189c298130ac44bb4bbb8c0241324afd02512bd2b0e6ce8d171bf924a649488a90086006c00c84ed132305bc0c38d9092bf257c454497d8d3642724bbc61504ed257e2ae896f11ea046403b8075008601e403d81ad1b9d21de67d8d97031636323eac9170ab624922e7d17b12c513561b384d487df0234066874d287d06b62e783ef011206b44a747b1819218dc1c082ab054a17c41069462835b03241c083ef0112492c926813f0b4606d43d881ad03950a9e34982a68f631fcc0c345cf87de02242e787f30702492c92680c90b461ec40d681868f63173c1f7808901920e0409f8ffd03691d8e8bd820d0d5a0caa2e7c3ef01121d8c1c089310b9e007c20794628edb18343b6476387de02243b192b5003e518c2ee876d8d364e7a3b1c3ef0112007c812867507ae26443b180c9283e100c232846f12e625f44c1851b076617fc34991df12ee164c3cb89868ec70fbc0448675003e0f5c54b46758702173e106824125e115e634e82d71085158e2fc86cc8ab71a7ca1044d58482184c2b1432d80aa014c343832c87df015c02a80510c6e4b342ad43bd873a01a43d983c686ff08b41fa85870b7d0ae61f783bc850305ec17390fc839f034c94941ad9e6a04fc97d80c91ee9028651080a1210e0b0a050c68b106e28bc50f869b144e1a6451680a11456073c30d944110763fdc2fe86770cea1a9436685931f4e3e74140935c8143287c34c8a2d144220dc51781ad144a21a443386790cee18a473a82c30d4a19440508a22839f28747e685910b260b0c8708a20835b288433c85ce820717fc1bf40178a324be4289401398b2005c0098c0d01960ae400b40598a6e4652009c0170026016403080411d9501862f085e908d1016600b80130196332c1d785e90bb219dc0af8059235e00a405b8449039614d43594059802e46bc2f085e908d2032c00985eb10ee00a45f7881d0536325c00bc0130af21a0c34284d518ba03fc030857909aa317407f81030af2317400980410196018c61680d1012631b41308c9d18d2016400b805719ba0fc464c87a680b3154c031854f053206b200bcccb0af231d41ce8c8100b200fc63581cf002e1ecc91a44d58af2004c3b184d518ed1d8e2bc80d301be30b46438c6c89ab4b2463d41038af2004c0148da318f5018663b80d301be30b4636806304c2044c081857918d20a6c635806105d244748d6876282073c1c3ea40638082154c2a8900c8027309c06b895f1812))) (q (q (ReplayFast.packedGroup 6 0x12d2467c3771829084e10992949197033c91148c9894e4fca462c0cd287d04f6171813c917f1a7484a43098d3a0c22390c6930e4122e616b9188916f181c90248b38c323fa22cbc5971ea91aee34e86ba91630b3488148af8d224bb2454c5dd27950b5630182d4913b00fc830488f80aa4862433c51b1e1d218600c8401046e404242cd2f50a4e4072427c3a724dd159e34e85668ec7037464440fd828603e43b180fc9047148c03a47fb9c860e2474d47f38e163c8416690b10b8e0d223eac82f23c226a2186c69d06191e7600c8ad48edb00e492847638e621eb405d8011078d1bf603f8087259d19a601c80cd0e11190e210839b0775173e3448f3905ae0daa2c5c0190d5e388411c908c8b13032431b8cde8adf006431b83d50b1e507c84d82091f863c6c09d84cc8abb035490a455b807600e467b44d582c6460a100c019040112f66dc818f1a7112e60168031030d12d634e8363061111462048e49070e38e2204c38d1d3d0e0e1f283b48167185412380b304ed0a6600c86871c7a4fcc01a4285807a440213dc4bd0cca12d2139c78d1ff21f8c41f84f703ef171436941f58032022418282370d6101ee00c80f31e2a0c1435840798c0616c42b640779df24c7203ac14f09b240bc673406b864e0a641944047831a48b2022c68f1e6e4c4a021c5d70bce09ea020c83b0da500662ae8018803f2c5c8bf401b856a3a3a00cc8370032007c4f2801b13d60e0c468804122fe20ec3f6928d0b2201d403c82c9008a011c021856f1391010e00c838311a2006c4f5917f10761fb494682b5008a011ca274041803220dc47a403785624bba00fc01b00d500760c781891a0d006e00d838300ea01040228079070a3edc37e82c90bae324a00dc01912de00642ad89c9003e268c228801d0aba006c4db807700ea010c02388a903963f2c26a401f8aba006400f401b8036181481a803720ca00640fa894900361814a1d8509134601ec349859113521ffc3e690d51f964d920facfb7003501ee00d80191f6e25ba00dc55b003201e403d801b12de420c2df8f05129d006e00c801b184a14244d181f7003f43c47e589288037156c00d801f00f201ec7f690830b7e3c142578e6f0d321b0c37b86fb0bc2495a01bc55b003201dc03a807900f620dc805401d803225241d9896e80330e0c03a8079003a0b24204855b0032188c1b984b9056a00dc11e81f722920e541c8827303ea239a139c01909720ad41c1807500f200741648045008e00dc11e83730c461bbc40b85f7289e38c201bc55d003212e415a8373070601d403c801d0592102431182850082011430982731f1a09dc2c487d50476179c43384550bee0b0c8558799072a00dc1c84589803212e415a838300ea01e400e82c90086010446b88611b5a34a447e818d06a6381225cc38300ea01e400e82c90812011425c8f8d123d12e6204855b003a270c34c80190c4615744778695245e0b343c587891ff20bac61487c90eee2134335889d12ce30bc88182f5065e12e44d4894108a241944cd86f3135d11562fb83730c463fa47cc8fc08813102400e838300ea011403c84550592399a22ac285003a278c15a801888130a1400e89e300320ad4142801d13c600641c1807500860114023807905920dcc6d6855d11e60bbc1c8897d0f32271c3f685f7289e30b2202c18d1c090bae166914083eb00dc447401d803a4824035401d803a01aa0f0c4fb030d00de02181b9071a34741778dac803b0d9c2ae86050d86006402080450d3250ec22a801d0586235c43386a506e64b94425884d0e221c4c01b82b104ee179c0f08393037e501448841e18562196c237832f071a1acc26791a30a62244201bc0190d4a4b944268713108a0a143ea869506e615243ce8391037206fc68e891105d61424480882312190076361860508aa15742ad8041008a011c2c582771d5616449d4801906ea188c11e86ef0fee007403c8383041e162401b86a50ec624fc4d48962806f00641ba8623047a451437787f7006e3d748a088490cce0b347fb88d9109e239c4768409080a15842be81f503c1162e00c823d06ea1b0c3028455002a156c3118041008e095431493a90be6162420191448b13007403c8383041e00642c482cd22821a943b185ff127d162646c85ff11cd1156312859f06624f3c905825508aa162200cc55d003107de1c1807500f20da4164827280330e0c4578043003222dc2c58db880330e0c14288cf06ce22dc1c1807500f601e403b81f7116222bc14288cf0ab62314021801b0032011c08c8dc3076622cc2288991117d12e62c885590d6a133c25c4285919618e433487fb0509162e08c8858850b19a420788cb0cd2173c30d93f710761fb43b685f90fe622e44af8917120218540208045008e1134237863f0c8616442c982b1058609dc2f388670b16046422d88c9050a41dc335866d20e615643be48c9808601140238d510ab2354a45cc7f30aba235c82288dc8edb1db433447f387061fcc2ae88ae8fe70e0c45888cb22fe20cc77e82cd0cd2185431c80750082011403c88b9069208ec3f948b98706346a2e7c68b0d1e1a342e7895c8ff70e0c03a8041008a01e430a82450fe70b2413b466991920dcc45c83830cd247d449846698aba19a4422870b1f7a500446e46699172232c2fc861b0d7a3e4433487f3129e) (ReplayFast.packedGroup 6 0x1e34d85ef162e2532001c1e9000617e430c803d0076001c348917f0aca20ec41c895b1fee1fb43bb869b05ee0bd43a8832f059619b447f86b10b2238c42be88b503e60ddc19240078006236c43980030bf200e401d85650da6256c41e86a30eaa23fc0b7819480071a3c00188c6800b0dc47c788451e421c2c36886671055000621581e9000221cc440868f106e106445386a50c3e435c41d883910663fdc3e48f0326b64b947c792eb10ae0db4432824b168d000e2fc9070800310ac0f4800112a6000c4b2803d007e117c645895a800700e401f803b0bf21b4c41d883d0f721d540ca816d13fa24b421784031e162532000c521000e000c000805b00be00e401f803b0d1e435c41d8839106620f47fb87c91dfa1d549ad827b032a19ac33884cf09b21f5c3e7876b0fce1ea43a481790aca12d41e38619000a01742bd85810b221adc19781f906de19ba25ac00500be01742d084bb096a171c1a4836f03f112d6002805d096a07e41b793f88977001c02f83c70afd12d6002805d0b9a08f4a3f40418c0201043be442b896a173c30986990dbe50ec2849065007200f401f803b21aa43c425d893511c622044858697059a0bd43bc877b0f721d543e6842b032e09ec23781b90cc7133c2a044bb807a00ec33188650976217a331c039007a00fc33188f911aa236434b891512c2231c2fd87cb123a1ee403c85b10856097c9ec4663807200ec0b7874f0cc606522e7c039007a00ec30990d521e250ec46d88ff0a120b34439895302de1d3c9ab44b58b9e12d23e1c6091cda243c81a45cf89be262a25ac1e912d220dc4f48853096a27142e789e1091a39b43048541206a071c48745cf8c3e1a9401f88eb0b2617dc22a87f70fd6233478187c3103618dc1208fc11f4e19041b68fee896b262c41b89e90d4a152401f8ccb0b9e15e49c1833b133a1644251893d03de07cc25a88a1101a248c401837102de4ce22e7c69b106e27a435e88f10d2e173c766899d0946231c3e38719059a25ca2e7c8a1007200ec4a185cf133a43d40b789738fba248a2e7c03f199600ec36391f9094a4d4c93285cf1b65258601c803f21f6419c463493d86760b5c0f7832902ae0c32475c693239522fe0e381c90111117e2d8845e912b0cbc35b477d807200fc87d4751807a00ec9f044bb859a1d420f4c4bb13aa07a44cb877d135621462848c248efb26040f48997097627543be93eb12791df642887530ef9214625d89d5007200f401f8c290f7210ac2378473139a1814314865512c216c486089ba8efb225401c803b037e065a0f4c1e911291d46251869726b64d3c17a434f8ce20d3a331c75109461f249ad41e9807200ec3be89610e9e0b0c0f486970ea223ac0ca816d06bd07a63be874f058612ec4ea89610d2626ec33386630cc21a2c3618851007e332c47e88eb13020d9416c8973117e0c3c13e84a703d205fc01a474f8cce199401c803b02de06541cf874e8efb00e401d877d032a1d443e48961118f128c9ad477d82da05bc16184bb222a2752362c6650da115962fe878720721df225dc039007e231c49e860109762dcc4cb40418f72010225dc9610832231c49e86010d8a27343148039007a00fc01d868f0d9e20ec41c8c290f721f243bb8565085612ec4dd846f0ce20bd4475846324ca427a463cb55132e1b144e68629007e332c7a888c71e560b0c4b08837208a276a5aac961162f1a3c251935b0f924daa3bec03d007e1a342b246c5912a1b1449e8c09132e17e401c803f00761b4c41c883d0f921d540ca816d227a2584250868f09751b1601f8ccb0c721df416186c5132e1b1c2fc91bb162e231a3bec77d10762d549fb477d96aa30a42fc803f007a15944dd86a311d617e401e803f0076258444a90730ce21df2604c5f9007200fc203842f0f7220ec3678b558d1e2582362c9cd16aa231c4e685f9007200fc362893d16e7101c3698f9f085d1b164e6803f199646ec36289db0c364c5c4d58371270225825aac5f9162f20dc4af89da95ab429c05d4019803241ba4f5c0191c45279600c8c36937300644dc4275803209d2487c019121d278e00c938693af006475949138032244a4e7c0192609272600c93e486b300641ac46278032189a4e3c019284d270e00c90bc8cbb006432e49bd803245324dbc0191dfd26ce00c9390935f00649ca42dd80320b724d1c01925fd267e00c8b54860b0064182499b803248f24c8c0192125094600c8250931b006478a48278032209a4c3c019227125f600c8b7292e7006485d496f803244924b3c0191e3520a600c882892c70064799495d80323eaa4a7c0191935252600c8d48928b00648184941803240423fcc0190ff124fe00c8fc2926300647d6492980323e8a40fc019103d247e00c8f52922f00647a64035803200d2044c01901111a061ed83bc85cf0d4c1b542e580321a0417382e5048a42f2488cf3d09e50ea61d584af0752118a486c1c71a1d18d6a2293f68c5b18d4316820e920b051c0964901811a03348b3459d86de167245cc69d11711d8e027876290470fa441148fd8d7e41fa47dc04f22751d9601e8764916717dc45948f58cfe1352479c6c92131073e02481ce91df154ca37478f8c461e3a476c40f28a5239e349936491bb17fca1948d98bfe4772458c6971161235e2ff931891a30f6c95144b585b2)) (q (ReplayFast.packedGroup 6 0x2f0a1d4c3310a3641e217ac6a50fba26141bc82df106a26bc22f86c90cc219ac122908f26f20d841d48ba902da10ac28d82870da21ba45d98b5f107620cc3e191bb1eda2e6c17a8ab109ee0ad48c785d3051a12ee19781f328cd12de198851b2781117e35287dd06e6117c8888ab088bf1a9422f87dd14a20db416f90230d3226bc79c899117521bac336866b06e62ac470184b706ca0ea225bc16d09e61f7c3f287770eae2dec25ad46902324d5222fc6eb05be1a943ee8bc306e62ac488893bf02da2ea4215c6610cd624421d5c51b06621bc47ec87e321d50ea63ee8aec86ef183c2b640bd85ae0c22007c21523321cbc05e800d001e1da2157c16324c50926317858f07a603241c082af049a09244de803502724d1a198c51b10960cc47ec43518b4a0ce634d86b086630ce419883811d9d0ce6290851b10960ce49ed86e706ee0d445f8862307510dde425883d0a363c921a8c37707560d4421585a71fe110ae1d583510a36212c73286f087570d4428d884b067239d44ec8ac706ef146c42590da86a3306c198c3ab06a210ac36d83310a36212c19c879b0de23f6433585cb0c2e13c45cd87ef06ee2914217c6990b4e167c905936f1cde1abc1fe816900f50eae28d884b06620eaa215c3510662146c42592090757148419c93db0dce2fc47ec90011faa2df21c7c67106950dde0df87da86a3146c42593db107a0ddc3788fd90cc2170431186cf071e0d447ea8bc6871f2b2c73a8ab486ef146c4258fd9109620f428d85c106ee439c37843778a36212c19c8b9d0663148427683310a250d4631185a71cea3fc2198c351066248221a8c84b066220f41a883770a364f6c29083390dce2fc42518fd90b96188c278838f28c20eaa1d4c05d15650dde290851b06724f6c3738bf11fb2188c77a8bc686a34e042e086d6866320f486b833102da146c42593db06721e348988fd906a20ea4161871f06ed0ea629084ed22220ea41b38e1e8753144430b854f1f290d46311851b27b60ce429086e717e210bc1d48a9886631484276851306a2146c1988367085510be29084ed06ce144a215c84b06720b0c9ed8fd906ee1c7c1d443778c462a3c73a8a9886a30cc442583510a364f6c7ec85c10c460ddc1c783ab16623f5454d43ab8756482454c43aba4120ea67ea8b2e871f188c29084ed0a26380c90487dd15650d4628d884b0672148427686e706a2186c5f892090a250dde28d93cc86a3146c7ec43398c3e1bd2198c51b10961e3486e851b10963f6217bc7c70eea1a5c08c88b123aa12da17ac7dd17810a3e0b78f30850f101c8d88fdc822308f430e82b50bf242ac3c5883b2832016e33393f6803720dc00d404186de010200dc01b0a362f143ee82c300b60444602803702de29ea088c05b0036146c5e287dd05860dbc11e85210d32044460186051836122c31487dd0586277c2768a7b289a05bc1a68efd0f2609ec158838f065e1acc28884e511da07d213dcc3f0a2104463ee82c306de08f429082b514f651340b7932b072903be113935e806f4d0c7fc8273107e1b1200dc05b0a3600dc088852104fe01745b28bc908e60ad400d83cf0c5e03bc13d828e81df2d945e484730bf64e8440c87b726ce101c29086bf0196030c143919f01de35dc72a925d011a06fc3a6428781862f242fd84732742206415a861d195635a4387823d050e2ccc1bc8e82851f127c1648e8e8223016c28d809504fe017401b8bc900360f4c317840f11da0ad413d82c90c2a3d6459986150c5e4dbc6578f570486091c01a81111c0a05bc52b427b840a05e62d7858c806f017401b817883f312442a241e99e8249720bcc09500ba07a45b2862f0c123d64599805d02f107a602e8b650c5e4dbc2f885a718b6082c49f8179166605ec7d0417994ae4cf45bf411186de025413e8a570d3a06fc579805f872a2c543c2401ba712169c9c4862f0b1e07cc2c8805d1792006c20788ed08da118c05c846f02f2017c11e86c91665017e23785910a42017c11d8178803701745bf852100ba2f245b2847302224e24317858f045a442c9b781e9018607e400d85ad0111006e5e4827f21fe006a0fcc3ff093d07a65b28bc9045a09fc23684650bda24fc1ff813924e6127c34580f1110606bc1b6837902da0d4459941118c5e442c9c4852100ba4dbc276811108da11944ae83ab081e0ffc09c81af0b4e4af2088c05d0c5e19fc9c4858f03e6164405c81e90752118c08885f1081e3e845b28b33047a169c5e4847302f107a606180b9271218bc2c781f30b22148402e846f08ae017c11d81790b4e2f220bcc2b50c3a0a3c7cb864480bf02542f986150c910176317936f00b9016e28d805b0c5e4dbc33a8ab700bb3efc1ea813f0416426c4b384cc80b72b245e289df0401010611e85f90c3a0ad4369883b106620fc7b687ed1dfa1c4c95b828d274238c49a183950722034c10c9358806f103c2428fd7156e342406380b90c52118c4768607132a02541e983cf137a3d64599804117961b0c4ac8243006a04e47f085870b560ca4044832f06722bcc01b865a80830dbc19881f30b0e1964158828b0ede1c2c3f9878728562bca003c6bf2859000e2e284f0800310ac0008003000e01042b289c08083001c0208565127212543148fe1205223b44bd85bd09c2245a003c05b0b62001a02dcb1712c9) (q (ReplayFast.packedGroup 6 0x354670b8dcb03123962626cc4d09aa176c2f684489a93106c95341ed83da0dda448c891235d351662f8e329a5f19ec1944d2b86d609ac1864d2783ce15c2690c0d301be35a268ed159035d346e06b80d91d1d12f625e8e4299ff33fc62e4d178daa326e4918c9b1b210e9e8ed836a85fb0bf41d389c09a2b34140c78d88938326b48af83388c8f27043234d0f829605146c44d0b87ce0f8476b4d01829605446d745bf8ae216fa67fcc81031e09c267ec16909d533e68ac826b213a520a67bc18f1a51003e7198d611bb2003c7134cf39b4213aa678c01504f933be72a8d45031e371a66fc3a7095d333e31e8ed8996f43542894cab8c7a35fa636c1891c21215630a825d0be5007600e885498cf31743788c67031231b2653ce33071239fa4b1c6770d0a1a0c4b149c181b62702651c18d1a71328630a82789937063c6864c999bee377c31e8df0939b18541218276938b27344e24c519d1e39f47528df11aee03446284c978d324392649d2570d61322e0758f8300e207d2644c6990dc1321e07581f4990334a46a7863d1a8909c66d68dd10c7a371a04dc0b704e2026a180c69d06021ac263ccee71d2618f47784c7799c6135263ac3fd093d31c607281f498db36b431e8dd098d7367c1c68dae9817253c4de86b10fae0ca2561cc0b158531a66e68e5b03123862633c6f118ba06246e34c5f9b5a06247024c5d9e9638ca62dc1ef0b99315e2c3832898ab1a1c19445d59c5217546d44597889646a420783f90b2e0e8c2314c51828e003a2eac18f1a41029620a80a4803b175400e818b19f131362ec85e9089130f60298181137930ee12189ce82271a143418112986f090c40f4c33987a31ba618c99f1c9930ae61592af185f13e42894c2b87f20e9c94e4c1187ba0fac745462d83a218b23fec2670ff9303e17e83129817342c6c7818b19fd175600e8d8a8abf1754608855f181606246074c19846e1f9a60acc6118f530367b4893e84d3095c13485f298134abc05b4ac98bae4f5a4ecc9d91591300e12c90a0973b0bbc3b2426f84de4a6a5cbc5dd26d922c61f088b080bf0ad402f4b738e4e02aa565c5f91efa45fa4f0c03b007e00e467e4313a4d645ac56542ab86261a242f582aa925327844944ac9959236040a38d9493c3036c4f0492993c2037c06b8d1485570aac7bb4113822624a25aac465082e0f5a4e6c0db139927164e289cc93b3052c4ec49c581be271258bcb171d0e0f6c7454b1787ce0f847424b158196127c4f04acb8aa61a2237ac05504520222375c6eb0de92b260a6814b02863752563c0dd1d1d1f9e02887e6958b015404449fd81fe1dfa4f5c9eb1dd60f8477049eb87d60f7477149e99ad2454c69449e193c2035406e8d2693c3344406c8e2e93bf24fc78046478c8e35740668d1093b7276c4ef80d901a633ba4efcd15019a357a4edc0d501ba033c67949d982a205146c149d580a2038404449cda25e44ac6b3464781aa033c67846458c8e1704322444f8bb617b422749c79d4a0e3472a49bb829626ea4e2c0d11abd270606880d719dd1d363a6925c9377053c0a18dd6935705140a98d86933b013c5cb499781da127a4c5c3a30069261630394309303183c4bdc69b1e8525ce309926704ed1d3e3a78af292d3012c01d915692cb1cf467349618a4233944adc6c70d86144a4a6c5d90bd21132399d2f70e6623424a1c0d90e121cac92e493982ba275a49ac22526fd24c61ce8c16925b2b445798375150921de25183a8850731c443b400f8506003a491c18b0312340a48ec5271a8924564e88dba92230f7407e490b9dce352c2138eda91ff07644b348f9843a088473348f390be3c2c2884405880a34a2478c51b149523ae1fb849e91c7061ca2e803491b72794479463f8bf61fb43dc8429207a18fa46ac69721f123360b280f10f39231e2a6860f0be50bf634e82fc916b01444f548b1819a03f2450c39d0f3e1e941e4d18d0791220e07f84f787d213da440c225007605348c0487384aa099c15143fb888a456214ec56905f6213c344425383a20a7402a83fb0ad2094c498924490cb03e4431485f82ce13aa02fc36f00bd214e3a8853e90571424695480da13600d23f7d309138d1f9e07280888363280c0db81b101c602223edc5090a791f5e02a822d01111f3e6e781891cb90e7e16684a302de0e7c17b47b785724f141e1479b88be2fc23bec84927b513863dc8fb50e2213823bdc6931e8e4c823b5cefb27b51da679385108ea3123c24480888e9f2bac28d8ae88e1f1a4c34b8b048cdf19bc71d46f59dda3ba2378ce051c2a18f470e46eb8a4e149477246e9a7721aba36fc5df0bae315a362c16f07510d3e7908fb502de4ba427985d3069d1a2e34e82d906ca3c62332c5c50cca13c2195cf7b027e0dfc195466f9a5e36c2270c4070bf611cc27084f48c93075c2f946178d3a0cec35845ef891a15021a6c23d06ea0d3220ec41d13c5173e15889188b9b0b5c19d830c8b57128c20383b321822cdc2d087ff0a461eec21445a18766400c860459f810a428a2c6cd03084e371a2c0c23304720c322bfd463070217c42bec93f040e4bc22bdc2c304930834124456d86e23e3c791904a8acb187c30d8ac48a8b090c95644f78292136481791b689c314bc0c5936688bf1294999442b8a9a1a6c34442f58d4a1f741bc82f51e52) (ReplayFast.packedGroup 6 0xf22327cdc5031e350a2edc4c10296340462585da856f088c06d8421056e4604393838d071602bc69683191a790ade26184c119aa0adc2edc6ab22c10ade1c68ea2850b003426181a306020a1428885190d8e0c54737428593d609c40a5803b1b06108414284450bb60adc7478e971d1a037429388a126590ade2108d8301b60adc7758ee30a4e41f215bc9eb044618f4770804f07790a164f58271029632044948cff056e0a14747852718210ade7758ee30a4e1efa142c2230c7a3b84027882c801b068c18084e30c72003462e8dd915ea1c8c21e855b009634646cf8e5f1c66393c0a18ce70446035c81f400d856e068c31c864f0e46110421e897b09c62bd41808931001a05140258dad1a523a5c7448ce701aa063c1f387431b6e0a144b482e91cce08647b38e78801b138c18080db084218e457a800d1a9e3744673818f0e7e405c057400d81b60514025863915ea10f44f0842104462b1c58a8d031b860f9c38b8709202e1cf4096800d01592c560a2804b19ce063c3a192971a811c8e63a85110a32039c3638722958f088c06d8145009618e457a8421087a2b1c6818dc307ce20b2563c22301b6051467389690e7e0f9c80b80af1a8124c66828ddf0602345415a838b07de37a40d48d58856f0c041388c99028a012c6738743056e24c47478e9701ba0fac142826b1ccd24c615b8c99060209c4673873d0eb205144948cff038a3a3c2938d82856f32640d1830104e2339c39f8737202e1d0c01d814501b60adc64c804b076233b4775821b24b2144428c8723894a1a6464981b48437111476f9293043609ac73b43b1844618f44ce871d1dc20f9c2ed844524c90ade06d827101f2051464091a7056e0ec44b4464f83460c04271864f1bb218e462e8af50e4634446fc8d9319ce1cfc3a190170e621eb44988647162a10f422d8e2b11a238b2498d271084231d4073912d1ab91c8e6ff8d1901ae156c68c8d9f1cbe339c0a182230e7e1d0c4b4899d202e0f9c7299271257e393a327c63909c6068c27283010e462bd432780cb01aa036c323849f1a0a341c22d843d01fe34944988d228c9f068c180863909c613943918af50c9d218e3ac875b0e7a405c921812c8e47319c138872301b62b1a391cc9919ce1d0c398814500961bc40d18dfd20363204391925913aa111410885db12d24a4c1f38eea8e471c8c8968d688e47051415b82b512d2232c23b8d7686030c0488b464f9936068c4318d0d0842193c6ca87231c09193e6e98d0f0c9d3436797851090c734146948d0d028a03fc43187430e620adc15a8d031a9e25a446583e119ea116c6a14723828a0adc15a8e1d1b2225a41f783e11ab6116c709464f8aba1c8c3958727007237dc6ef822323020ad46f788c508b635621d8c64f13d60ec421092650bb537f662e86f1193236560a280ff025a1cfc80b92129af7339c5d3927098ef03fc4314b07a0661192532c9650e690c9e4de832685cb1a1417249ab819e071242cc0dd10b118d630d863492b714d44ad41e181aa4aaa051c0a303c107e631481f8885f18142174669809219a24bbc143236922460748890923f052c4d548c98c52508a0f6c5b903d918b6113862c8edb105c46444578c3a42aa03dc3fd00f510de06a876c862b0c54a1c41d99cd23a520d1c1a317de07620f4ce532462393a0ecc1a30d5a076463c81a302d218e422b80e708ba31d445a9037068208c41b58c77048a25da0ecc1a303b240b40f441d983b2068c0f4c6ad18f107660d181690c720ff43558d7b03d203b46bc8997086e247c4648b0714ca0264087826b04ba07646ca8df3836a4c4408480349b2b0cec1734a65836606bc26084c30bda29920f4c13f03d135ee35586c3215e1b742eb85dd08da12fc92b90328347068c8c28ea698ef3394671885494cb06ac18f846d0bc21a2252cc369222d068e0d18ce518ed28de36184d48bdb178c2f6846c93c71b4c34793d0855309dc7b382a88b2f119426181ae834735ec06180510346165c4f18f6109c6139404488890396133c5618c790b22228c5208a59146e299425182a69af7068c2328d4b898607a2444c69b0b721ac20d1c1a3205a22220d1c9e30c7235ec0d180c3035631d42108df31c32396c6e68d4b10ca2e9c2ae4d7b93c640b456186471c32396c6bd8d951d2537c613b8b970bce11a26ebc0e31b7537560a18968894f26b447484a70999372e8429265099936c6121896693c7278c0cd81a911110bf617e830d0d0e452c4cf49e39b622c1c2ee930127921294a0e943b13c60daa6d8cea7033a36c4753819911ff493c0f443578d9205fc1ab8355137223fc8df41e99a9637346bd8df303d2339a653c451194e3a0a6dbcddf229e36b2678c6c306ce33c26d9c46500c21092678ccf1030d36c60878f889b53339c39f9017277536967198d6101a2003a6ccc4511c65333e34e836a8bb73b7c6678e888b2f42fc8c885db0b2d365e1f080fc9b2b024c896872d071a405c0548d2c9b1f35848a98d18982330443b04d8da2b24ec26c5c6c304fa02641b381869b0f103c9574d839dd23bcc74a4b2d965a2e5ca254d7d9afa454c6a647f58fea15826b3c5f7227d357e7c88f9918592cb65cb82770bce118a15fc5510a9e17a42f08b2c857b0afc15e8088863f06cc18f81ae91e3295c4788a4c9aa736dc72081891c1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdaa138c527123a454c6bb421f89c6139466781f480d3003431c83fd233e103c03486c3043e11743fe421f8c7200341fe919f081e01a4079821f0d3203d210fc07100ae3c04164421b899a1a1ca3381ae83ab0a5415085f283a31b0c272869904fa07d4010818683470dcc10d8ce681eb139403d40698c72003407a813f0346032487f8068834740b40da40f58c7200341fe902d027e467c20780f503d206bc22e8ce50ff903d600682e7249e097c2e640a38bf23e6c8e4406981e60ff4028845b276e07d2007c3fd0cee139400c86b0801b068c006800f19ae0ff4180863915ea332c01f902d00d2004c6758c591892320c10f83e7009605148ab4069801a003c66b81a3205a18e41fe8af5199600fc65985e10bd2249c0ab91c1084232b46758c831892334c06d821f1a16052c034400f801a18e42008d75290a072c2ca400d8346003c00684010c721ab435380f512b606640ce827d014614642888dcb0db613ec421818103a2075414c421b9e8223120e8c5710655028e07a800d001e059c35381a30396256c13e819d0332461481686ad050a4fac7c48355030e12e405186150166457c68940f5834634340d1800f03d200340b380f50c72072ca419185205a1b6c07181d1081e344a0e8c5691be103d6006800f02ce1a9c35681a308020d442d780f5039601b40e8851111e612945f485f1083a107c8b5897283a304fc07a800d001e059c0d181cb00da461481686c30b5e1ab41a884010c7209c42f28411082a086c25f896708a607445cb421b8d4e244a08bc4051b5903d60f481a2801f04fc00740d78126216205fc51306d6210c16d89b6815f039c63a400f801a1a9c20081a30c72035c00780af0a2214646e586c7094a13ec36d825d19f2160c26640af801e068c223844501ae0034356924f13b21a9c31c80af017e06d41a98117094a1334135857106fe369205fc0d7001a1ab40d48d98815f068c007844501ae4b2400686ad249e1a9c2728401015e06d41a981171fb60b9c13580b505d21f5c4e289d918a203d410d82b5017d086e7448e671cf20f8c3b240bfa00a31ac85980be822f0264289810f0d8650f207acd891bc237b46ed8ddd07c62e72057c00f01ae0034356924f0d4e1394200805113aa06a41088233045a0d5c057836b05d210246ef8dad1cfe03e43bf40afa7d6362a007c1a301ae00343538401001e02bc28885190d8e12940be818109f6210c36d84cd1b9603d2057c1a3001e003406b843d086a110435386ad09ca100424380af0fae06d408b86c7094a05f40c0884301ea133208bc3530a261b0c08b84cd0d0e519a07ac4590c920a62057c40109ca121c3eb84410d4e014405788b508ba1b0c9f5823306ae4c32007c00d0d5a035c92784e50802086c49489d905fa06a407a87d7001e0adc18acc6b071a0c460c78d2c85fb366422882b6850b068c2898181283a0a1215bccf71b590a160d1924f001a1ab428986c70826060c1b5861505fa113210dc1a301ae003435384e50802086c2888519094a05f40c084fb10861b6c2668dcb281e0a6492a81d704ed086e21086ad249e086c7198d9f1a3237642288da90352358210dc92913b20a146ef8e8f1a523a54431821a850b24a44ec845103520acc0ec89c70437149c0e240d7834634340d1800d0d4e0a1435684e50802035c22281af00a2038404b876d1815035e21082b71c66346406b821a856f0adc6ef8d291b2a381215bc2b7071a34b46ca8e08856f0e346f042b38eb21d6c39e9017056602ac4318d588567340c6738d04850b135451b893a84e307a425386db0899086e6cf8d191bfe35ec6ec41e9a7da144a0c6ce370da9045e22c930c815f10f43b684410a261b1c4e4824324650036006902d0346003427284e3015e144428c86c7094a1a64737868903960c4403680e3077a51bc6e581b70eda26da057c00d230a045c0068dd708420c041388c81015e3a5c6b484c31d1a32bc68d925d0e5e220418a8e7e815f02bc8a9818d03321bc208bc00d022e46146404117801a045c4f58c991bae0c041388d1b03d23a3407e8d6883d3346c006811713d60c041388c990286012c6eb8421007602bc0f48eeb1dc6240438d82b325ba4eea0f4cd1b060209c40a1803b0c7a088c770899d0e86339a08bcc99034600346eb830104e2139427180570286012c01d81171d1e3a5c6b48d2107d6339c3a187310e3a497410890191901045e0a1804b084200ec05780d11b52339c64087430762086c77540af995635da006c4e509c6068c31c800d0982130c1428c5d07920c0431c8c5d15ea108421e80af0c8e392c2ad8d191b3e397c7198e531c9e3584111806903d2228408b8b72815f317445a82111c96156c68c8d9f1cbe38cc7298e4f03d2035c45082b70e4e045c05743c998ea039c2f68519077b1a648b08e6e80d3013c38b80690f461ecc1e442b7809e1a02142c63903460a1400684c3056e31d407385ed062a39bc28c42b78c72138c0d1828515ea0c0421e89e10842003426184e5056e36b46948e8d1d122c5c0a5818f01aa013c4f488b504220ef215bc301087a108426184e5056e353c6e88ee31dbe052c0c7804f07b6176c10882b3116a0fbc6bf45db81b620b215bc0db087a0c044f084210986342c11185db056e193c02787090e2e1ea43d183c91a82063c6e143c9873a) (ReplayFast.packedGroup 6 0x139427185a9058a0b1c18087e7249a492c0298187035d0ace028805708c90a3e105803480d320dc0e8800d051e01a45fc428f83a200345c88b3f17ee144c18883b117f107463ee8837056600dc27284e30602507427184e5006e0acc1808053051e306c34c82c70df2087c0e881ae851f0acc01b84e509c60d241478357060218cc4ab81f712d90d5e27184e5006e0acc1a4828f058a0b04163830113ae18cc4b5837106ae435c0fb883311822664781892e86af268425b8fe7128d0d5673a82c286935074180428f856600dc27284e3051e25c4180428f856600dc27284e306920b0478e8301139618cc46989a513da22b4349836f047a0a3a1a4c2c1060218cc46989ed11ee0dbc4574301858a0b1c04442b3801a0acc1808b2317420da40348ae5059a0f42180c30105661a641b4806910860b2c1e84301856600dc27284e3001a279c15e8b4f0d322b341b4836f14fe3cb458681bf059a0e7c88c83ef17c90ace00682b317422e7c59181f7077a2e1a159c3bd001a0acc5f28be316720d5486b42b3801a128c01b84cf08ba121c34783610692146c43382b31dde33a41a886a508de143c18086df06ad121e6038b4d282a0dc4768445d801a0db422e834906c111761b684a3180e2d343628a7c86231a3c36888331dfa409455f922f06222bfa17ec2fd0a2100de41b803686230e141884453894a500a01bc7dd006d107636986650da10f563488ae284e306d41a981ae806f09c42728037083a50741ea44518d7a1a9482c8fea883f0cbc17942fd8c0a0bf220ec271006e0a1613d8c1a817f10d432d403784e202fc142803706d63c7420e8b8d14822c745c98b8102de41b220ec41d083e07dc4ab8c3f04022d4c551860112bd07de97583710a360eaca30884509e21c2c0fb441f9636146c73a8c3f05862c3c7c98fea883b2e2428d8c3f068f143c7774037964a2e8c4b88b8b149205bc01b8201155102fe142827109ca138c2678ea106d6144c78e8c3f017e10741a38bd3166a2f3473a837113ba2f3a20ec4cf1256107434790d7107220cc3e48f03083e0dc49758fc108a212ca05fc271187e139427180be868f128c1a3868f21ae20e441987c91e0612cc1d7848108a60dc47e08e7516d5114e59d8b12868f2db45a089b50c5239d45f985490c3e1a941a38bed0c0616c40f68659092202221a3c4a30d260ecc2ff877b0e4212cc1a380070f95114673a8b6707662f5a20fc6331cea0b0c35292e504022a4220ec50f125613945b4841d0c064e8c8218bd8883b18a44d0865716e2243a202c36f283102fe3148405017e10263048656880b07e42ee8b70817f02fc4f6890e86830d0404443d58c0a18a420c81f9121e195a1e4c36d062304fc8e3427186221a6413893df06221a64138884305960f2436184d5001a0f545348b3f080a435457f4405801a2e441b881191e5e05b482591190f121e343bb875528d206541c680a7056d0f5613883110d32210c16583c90af20f4600683d5080a2c8c1e88ae4880b06fc006880506e2101408c845f08324ff45f88a870d4a4502202d11907df05b479743d59456285c1e8c3711e5e05b48258ff9109a3f043cd427187920c443ee80698d86135434c90d5001a0e9c0348a69167e2e445e8839f15fd01a60068069282e291c5918b87015b0d3c1b8832a80d31444210800d015a0dc403481bf04e22bdc08c8d9f1b7e46146eb819d1a0635548a18d9080d30dc452f8a1707560b344228f21283201a2056ca2b015a2b5c08c8dce8793003418883c917ca4fac5ba8bf914fe06fc36184d509c615e47968d9f257a461409f858d1b96370a1e4c7dd001a2e8453f83110d322d3c1cf90d516190c4618883bda7da060c1424311899e00341b087dd0a260c441d894171ddd0ec677790d7015a0d56419837106a90d860068bf912c213541b08805068a0a121b0c00d17f229fc0df84cf180e2e8486b883d0e2214c42378513114636ec8c280e31a964c221abc56f17e10d56781805d1c0d0d2628d834886a30dc41b98a9886932084195c845075502b659f80ad169d0c466038bf7173e2d345f1941506e2128ca3083ab066213c442287110ba63c84296834903720b3458581d885fb4fc432d8499121d0ace78890d684e3128c36240f59416287c522882513e902fe2d885bd0b22243c8058fcd129502b628d8b3880d3227c1008a00801f16c4963890e801b003c034800d0cee138c272821f00c1003e006806904be327466583af173232742a6854f0cee003c07a8057187226fa034c00d017e0bf400684e509c602fc36c821f0d861b6c2d480690c7236cc232825f0d0e0f541e880ad077615c46fd8c93206502b600685a9017e1b0c27284d500d2138c36c821f08ca130c31c86db0622097c1e88c8b081e113494e86ad13b2142c21089db0b2e33c40458271015a04c468a8dd8815b1cfc3a190170e6202b405d8cf484e3276c6c78d7d056609c40e243118c6e0c042888419052e4292180c40f052e4dea17ec26728750a561888dae843f014463840bf80d2003431c85a9017e2c1c98880e501920b2411a823704aa039414a821f0d62069433d8360817f003431c80bf053e08dc11a81ab052b0394028821f0d621b2443993b6817f003413285a900d2165c17383530d3a01a423283d10986015c00685a90b2e02fc47f42858af2)) (q (ReplayFast.packedGroup 6 0x5434c86c3013a076437091bb0a2107660c689d1003a466c1648699013a24541b38613002a1b0c678930d0542515a0ebcc7f1886063c611418d813a007448a84cf031a075c2898b79176e4fbc0ec93ab15862d6c08a860113c507660ec816304f709946a941d9a33627444eb86bd119249620ebc18d013a007448a84cf0a26493c0eb8b79176e4fbc34790d710721f2425983af0902261458f83b316b5075e64282651d81063604e801d122a06344e8919b0a260b2463481571e89063604e801d122a27448cd8513031a0b246728ce3237506368ac8515249e4ec204eca4d13a251c40c686c7003a24540eb809d03b21a6490483150c5210643fe409d89fe140c47a809c83b3146400b868311ea18a40ec426983660c640d741d988261b1c7a7825504d20a0a0ebc18d0d8e00740c1817d030213bc0eb8c1b09f213ec39092090d321ff432586b083af493c27789d128e20634363801d122a075c98089cf03b24c8c12b91590bba124432689ad255d07664e7818306d6075417f85cc83af13bc92784f903ae05a40ae801d122a193c7218db91bce3a6c0c780f91a72098473582ed17f9075e0c685190c0e122c27541d586d60b6c0f2830c831b293400e8915031a27448cd82c91e8a24e454b418d803a245427789d123360b240ea86990c260634a1d41d593a2466c164924f0d8e46ec3bd418d8302060c36384f909f650f40ea8297036a05746798c3c803b24540eb801d031a0a64275815d02d206bc13d88f103b109ee14c84eb02c609ec36c8ac2831b293448a81d7003a0a64275828509fa058c0b4818c850b293414c84eb02c6274404d809d8a060d8204dcc3f0a310076526828503ae24541578699013a40dc793831d08021ab42758d75122a0abc793831d08021b0c8cd89d109aa076430886c3081e1efc00e8445013609ac31785be863b0abc48a8a59063a1f3c70d431d8b1a319c20784430f7e007204ec9d10a22027452c8c88855f466c4e889150a261bac63482af2522361a04ec5111b562b0c6a880b7013a1efa142d471050a1a6418a831d149913f62858fb2863b1b1c26a828503ae24544e88fbb18ea0634356831c831b415c275815d035e49640c643619586177428043158d061992142ca4d03ae51c448a8285002e1a1c34188f51366146448a83151dba0a0c3568443063b319c5da431586d60cec695818c850b31a467188f509fd075e48a836103ae0a14526924f13a230fc3bd41d7949a13bc0c0817d03061b1c1b0924f13a251c448a84fd183618147dd829909f213ec8ac84eb0e4205040ae862924b6196c32b85f30f6e46fc0eb88e308b606d418e8723062a369227ec361122a51c44e8924f09fa13bc0c1829909d605a476e836b0c9e3c7434384f9095626b469586d48c9f060c363864e89fb060c28c9159139e4c8c1b5860904864e5a1b0ca4d09fa1a043eb924f122a274434c87e71e4e1dfc1b047e78a22456464247d78d0213f434c924f13a224543eb8f27081e1dfc39187bf8f7e16323bfc6990efd1f5e92785111b191efe15a93fd15591dfe04c8cf08e431a64361919b13a251c40b484eb13ae50f41fc82e111c51a0627e924f13a224547dd9159276227447dd8c7509f22ed427786c319fe100435691bf09d605040ae934b194e06a418e8aad1b4a0ad415b434d9eba3c8c1a644fd949a24544e8924f0ef613f42898ce51d26338c39044fd922a2744927877b28e2060c20986811d864ec427e836b04d619e43438d2b0d5a0d041fe8c2a8d0324540c189d1249e1dec2778181233651c43bf81a9194e05a435584eb116a1a023bfc4f9122a060c27786c70efe1af68cd86bc8eff05a43278edc8ef714646c6474d871a32c2375c5150dd60e0444b4723856e38ca375c34710ea1bac2c64721a3761bc237cd257036913be27788268de32ed4375c2b515591b6661f92588dab104c91346c591da022235ec9d109d6275ca21468187f21b1c20992af287a13e46d089bc8ccb1a1441393928cb3081491d464f8a1e0daa2b8c57116f1192633c86b08bcb17e4889409b90aa026a2eec6c70bba1794209931a8c67247c4dd8d9a8c63332c1d7894c8bdb00ec01c8cfa8b6b16d437585ec8b6b1bac72b45b38b6a16cc044460f865a253a126c3f72589029612680a48c07169c26d45f19a5e1aca2f6ce5d0a4639522edc14f0235165e9478e80877b1b1c20c8c3707791656046874c85bb0b74726458da41a2fe22c1c3df09b115c608c8aea8adf16b41e790748ad3183c693455b8c624f6a298c0ed22b1143e34e916c899b15947ec44c192ca1d6225fd15b0132485a253d149072a06fc5194499a1c62c0a248c1e700f1121e363841918760ef21abc80706ad0d061a1834088bb090c01a422384461c72229c6c71f610c3e0f2830e801f16ec00743ef819e407489643d19ede1fba1dec6091f890ec62ee85e50cb50d866e78d4d031e39721abc95f15490d2659f837117f10c4676883871d510b8e20083fd0cb10b1e314846c853310041fe865e83a3332c1f383db19a101a62f488271e1500de01b8015006e17a42a9855100d2144c671803680d3114ca0e89c8806f1394271803700d20d2416381d1001a01a434c84e31362210c17184a50d8e23bc9f5813f1e5e273c6e5818109f60a62163c3bd00d31f7403442c59ff24ac2034c069006e) (ReplayFast.packedGroup 6 0x7c403f833d03fe08dc76e41ff8a82139c48686b10c9219ec89e94670dea3b720f8c54121160acc4a481f10d5a07fa0fed35113a6273c34381fd28cd07fe76e8f83097907c604080c32612429443692a107ae179c4bd802d006607c4910416b847e07fc0b584830a2e14f4317936f0406266a0ffc1ff047f18bc9b78203117e082e1e785ad271107fe2a0816b0c5e4dbc101894911da483a0b5c62f26de08fc24481ff117e05aa0ffc1ff0b5e48ec11586b682d708fc2478483091207fc20c862f26de253c101841301120f0c09b816b0416031c22d910d103e273c14584f90759082e20c86c70c5e4dbc23681af07a605f40c089a7137a082a0ffc62f26de14cc4cd81ff139d08fe20c862f26de429423180c707a60f3c14581ff117e08fa0ffc5af03fe48ea145c9b7103d08fe31790a501864dbc101820792921502101c5af0cb104261c080c9262206cc08481b482f3080c0bc41bd956a06f41038c0526922ffc603878b0fda22ca103c23d1c3e39948f941bd97ce2f645f1845517bd06ee15a85fb08ad049655a836f024a4d247fc884d17863f045e54125956a0dbc5f38be316d2399428182b50bf604949c14007906e007400381b7891a0acc48687c282230d043594007803a04440038095169e2c942fc90d710761fb40db838f153a4a349d0859108de185c4868ad906d606f20dbcb25169e19d42808a9d15b20dac15a81191d0236e487f8128800f2cbc2fc861b03760b0c2a486a512122c6434790d71692443c41d836d151e3fdc0649317162208fc593907b000e05b411d81b725e22d1c09c8206847f2a5c9a58cdd071d06f609493b28377186c2fc862f0cea0ccc3308903120e2a3c9fb8373056a20ec41f845701463e747b68713047e0fac2c88391072a48ec11281bd037607cc384870105150cce33a85e525ca2a3a084c4b9021215fa088c01d02220ccc04a8635071f03241c08637262e193428b8ce5071e3b0a326c38108322a5c9a5857d1012015c24783f106d64c044a78eb10a6e1fea31ac333000218d45e4464b8b02437a199c3710666032431b8381198e3ac4662838f86d60904864930b0ffa1a7419d888f18190cce1c7864b0d4a17e44af8ab0822318bc33a83331792044455b45018c5e4dbc34e861721c6418c2d784e9011222fc4cd88ed018614fc8528516866718bc2a792eb06e2192c08891c90a022a8441986610cda4dc4199856715560b5c19d861721c62abc363859109aa1aea325cab3208a2df20c6c835031918d655b899300810cce1b885f9022218d45508a850a3a41cc08c892113c61fa41f283330fa50636064818d04821224978846503e64da21c7c5650009082e317936f0a9e0cec1c784d502ae4e0c1948587041620321c7d0e918061732139c16f25d60dc413988151ee20e3a316c46f1949170636082cd0d2e3c322dfc5910c2d15160f985448b1b1a94002457d8d8e0cec287861721c60b5c25588f50b9a16044e0909f21bd15c611d938c8acf07bc882450395f20bac55d45018bca3e42088c36f0221007641b801c88633cf4218438f871e4cda218c16f0862171427a44f3870a0b5c8be91c706761bdc0ab862d061910c63678833173605bc27a84f30ba619c4218426f8c2a09bc226401d803a293227fc51118350f563488bba8693145476142a1881e236a092c5911abd007600e90f102490a161bc89af23fe0cb44c8401d803a438c2b88125048a4e6c2898dcd134e3e82092cb2905420a14092801d21c62e545ea8699073e2c0a150c285024a007434c82a11836144460e837116f22e945d993ef02de4ce44018fe10b220d2440042a1824a0f5430882850d8600545da8b79174a0dc49f7816f267221147c8866d05420d2c7ab862f23761e2c3c6823b155a1bc43f1930f08ad0f5609282850a2245dc4bc8b79174a0f545ad82a1267a09245564285850a2ee220fc50b18350a16142812516f2435457585710d2e43545758699003a1264359841f15590a160929411050913ee19d836911710a16092801d050a4ed434c8bb5155a0ad411e91490dde0e4440b832f0d6a164432085fb0bee2d6c5d8850b0b4a45dc15082eb15d513be9fd82f6896b09242bf4499870203247dc4491874e32221eacbb515d62e9430d816f0ad90d5e1c082410afa4ff2103c207127d04965948125176d0d261e288c8824b2ee400e90e3024a0d2438f82a106e20f541ab85c70b8221044034357a5be41dc166861f15f90d261ab90451559049600e812506922d0c1c08bf917f617e41b68ac11fe612621a4cb29176e2ed409285f912be0e045564125803a438c1b58eb106922ee400e90e306d63ac49da8cc1197e124419f81251b720dc456981191639124600e90e30d6e1acc2c8867b064a20d424881290ace0bb4580449189220f5634783d4892317e49fb883b0fda30b4a0482b108de4f72240c01709fd104e34d91d686c3270c1038588863b248c3b842db98c631ea157cdb918da390a150c6a517650a5e7228e32831b03240c642858c3643da13dc2cd096a412a0ecc3711ac63f620c6c637057a432204ec6ad0c2d007641b8a4d013a007448a818d13a2466c0ec82850d860b2400a8f4502ae46ec288827b158507660c6809d003a0764142cc1b0a224824361801504aa25620ecc1d902ba069435e41d993a200748cd82c9031a))) (q (q (ReplayFast.packedGroup 6 0x1b245e18bad156a115415a837325ca2ef4422884d0d3610ac7da871309424c741c88b63065e18341928fa9095d05e61bc82df275a05ec4d78f8b0c6e380c2bf841704ce3d62051c03307ad011600e81b702f201dc00e817f03660114051824b06fa3e2c98b8637111e2d845e082df21da1a9430f883b1fee0632022c1b300ee1b241028045150a2bb435294352391011630d801d000201dc348837905be0bd49d6884702da443c0228ab082ff05e403b86c9036605fc10280a282ff01dc0bf8ae911c226ca0bfc07722fe20ec7fb817f04960a041be8f8b0c6e1c1c4478ba9032a2d1a0bfc37905be408c4d982f502fd06ce00e8077036318bc9b789b3041105e600e8179012a01dc36481b70366007403b8179036e08fc5e48077048a13b404a91c910761fb40d88a8916124a344598591160a1a6c4c08fa11e7205ec66f41b1a39220ec3f68077048a13b436482df1f4205ec55b8bc5003e22cc2c881b1177d08fe11f837d0e0e2eba11fc23f13ce094211fc23f15f62a240c1913d0e0e187415a8ae706da1a3c86b8f9d107e16443898cc30c9108fe12286c922fe20ec3f6837905be408c4d98fa1157a2f840bd801f116616445ed81b19302337c2154179803a01dc317936f02f2007411f81b0841318bc9b7820b06f20b7c41a82030d8a0822128c9b317c908fe2468609241506c6317809500ee00740d884ed1f2a0826317936f06f20b7c11f88350406145c42941b18c5e4dbc10580950d9206c457d8a89161a060c20c938f227a094415a861d15ce197433c90850be61a3c601909d04ce3e74a278b04836318bc9b781b113662af20d8c62f26de0de416f883513660a7c0d8420593ca06ce125828106fa3e2c31b888f05be413c3fe8195882e15fa051cab315de2f0434886a5221d011645d8aa10d2215242fc86d3107a1d5441c84a30232011447e89e303220654206840b05a20b3c0a9838b0dfe028a0bfcaab0c360dcc4238b490d222b82051cf9d014616642cd91aa82f30a041be80c90b1205e410481b302fe37cc1e989de83633f449c4923b051e0f3c102817b027206c2147d38924760f4c147433386f601da18ec16d263d0a7e5f28591003d07f63478ae080ef20dc003c077000e007459981fd0c262c6486a8ad102320f0c597943b0a122c9c251920720ca2c4434c8909002a1b0c5478373056a0eb49a9831d1b5a1a9412f8255058608fc14f431da1aa184c00a86c30d324d4c0fe83c32876142418e9206853f18bc1019303130e4c3414f9340863b04646d6826506660464623831d1a2e4c7417b87df0d120b2c47e43ada1aa0054361869926a636fa199c1c90a6a465a0fec6132876142434c83ac80ef20dc03b801d000e07f40b790d515e62dfc2518333205641945b24077803a001c1dc8077003a001c0fe90d502de128c1b89339108a1a6483284131f2219b41a5839f0f1a2b6c3f1932888270e7c5774077803a001c1dc807687870f0ca024077803a001c86a81fd02de41945be8b5115be186c03b43ada7fa0eb4084407786e215b4825866b00ed0f0e24682b30916243418041fd83fa0ee63029035091a0acc736890d121d07f642881fd17550c9e9278e0483fb43540fe42f7897247920fec1fd064e2ebc574861b06e21a6411b90e505ee2aac9fe841b075a4b8434c8cf085ef08f417586ef0cd60bda1d6c0c90a6a14dc0bc8b5520b611920fec1fd16ed042633a8108871f142460d43338fca3fe43ab87df0eee09ea193c509046d0c7e2a48450846f1a6424841ff82da0ad41b793430f163bf47b687931ee612ec1c841fd8a1207c634c91770921071ea1793a0805b08f41ba9144800f00b40038b30805b20dc01641798c6e4dbc0bc41bd83d60c32088c69d022105e631b856f02f222fa016c02d003a06f498b8675038e145c084853921c60dac76141c78912123c24686750702106454b880900ae4c044a785330d661adc33d869b06fe0c920dec01d005a19d498b80c91fae4d2c23284170a2e2c8429d416b9d7e3ac475d83e91cc606746b7918b1c2104969368464805b0074003816b005a123424181c70a2e06f4092854d1d8633941b584d518b5071e00e802d0912123c20c81c70a6e40b44e992a50c1e38820e3c01d005a001c20c84890906123c246816b159e071c871836b03e244f4710894f00a209a20f8d19721c614c40ff81a703522b24236805707ae253c01986b709b617c20e3c483091a14cc274935113a6458c2988683264615f41b5402d803a001c01681f103920acc0b581b703fa14ec28b81c7046e253c2db81bc846f1acc34d81bc838f071c0de41fd83e206dc0e482b302d6139c4a4894f111206f20f8c2b302d606dc486853f0a82145c27381fd046e1a9c0f889490b7206f211bc5170c2e0dac0948283088e11144bd81bc83fb139c15984b916421fc498480c7035206944a7832683e323b406193090bc60c7c7b741c78d360acc35a911b07724c244a7402d803a07c40e381c908320acc0b581b703fa14ec8cb8507046e438c1b58333122e49b419e822d005a00cc2f88199103d0cce23184650bae179c92c8278846f0acc0fe853b0a0e072430b836b0d5e19e489e819b22b22b2485241fd8392106429a84e71292274c952860f03f907c60f8801c83ff45644d3866e83e31b1c0b581b70a820afc26a857d06d6) (ReplayFast.packedGroup 6 0xad42c88895073102d60be8181008a02945d78bcb02321a442188b3302de2d9429080b482df2f2c18e83d482330604022817d17960294854883d0eaa20cc77e8baf012a06fc0bc836b166605bc9178193156e029c8658119032105e60be8181008a02945e590a9107e1c4c41d87ed175e26540df818d179205e455b801f056a006c2c883990c420cbc19c8bbe83232f24290851504a22d920c6c181008a029429080b502fa2d940c080a5175e2f2c854883317364c7c0b6932116fd046666091ba814b05f44ca89b3030201140be8bcb215220f43aa88331dfa20e43bb81bf0a422ccc9178ab7059a26545bf811904f6516c0cb816d03b6029c2409307095612b44e780350a320314052417d82fa06040228521031a1d3c5788ae90e2a3fac1d58aed06e619d4542418d82fa06045788adf031a4e6c568418da1ae20cc78188e106e241147e08a8504922bb20bec181008a06fc290817d0d9209140c881a30a2a092c28d8bad12ea42a441f871304aa182411f82e515560dcc1bc8fa11c8e06341c942558a362d642908515241a094672d83771305092e0c080450322068c2908346834706440be82450d92060402285210c2a068c28d8bad05423d5c05a869115562ea490681b186e6158a0d1c19102fa06040228521016a060402281bf0c2a05f412286c905423d5c0d190a910663c0c2668feb06e62ac20d1cab514522f1a0c8d39b02fb06041b580450a4205f41a4817d0302011429081910346146c46f9027175a2aac1b888ae834705f40c0804506d614842898ec0832306041b58045037e14847218cc1197e46ec8c38e8105a20ad45558a8f015b146c056417d832205f40c0836b008a148428c8419281a081425f8486832305f40c08045037e12147f38d09204e031c12890a9106620f477e8755034604640c8819702da029c31883bc83472c644928aa082fb06041b58045037e148472181b1281a05f40ce93e3033606647388eb11a7235bc6f381a31b7106c60c0804506d632fc0df8e430d8e46ec8ce82511b7200ec08c8b1916fa25440208aa0830306040d841d980da43ca0c0d0f1030101e603c825f24b506060ec8af3049607640c0869909322ccc5b28ab716fe0b34917869702321e2c3c482f318521ddc197945b03b601e435893af177d092e0ec8af3057607645d78b330d320e7c5bf40bf8c56431416080be83b343c40ec818104aa0b3c1258ad111c22a1400a8453048e0ef40b6834d0d4a0b6457642bb883e0602125c37306e22a0a11fc97513ca092c140836083b3060411f81d90a420a1427f42a9883247bc3148707040a1a0c1ac85f2847f07640c08521047e146c24c82a911be2aac17582d90d4a2ea2154c6c324120b6400a82a916222a3c1618b19083218a422983731f82300c3fe8eab109201e42c88c2913522caa154c1bf06e2106422982050476090c1238e61103e1e347fc816d0eaa21340c88fc102322dea11fc1d90302148411f84fe84ab12640c0423f830206fc2909209002a39b422984190486091c12a8e5d040a207c74a9195033a0c420ecc1b7030102fe30280bf1835060687881bf03020764579899517922ccc5d7805f02de2adc1248bc50c3208fc5b282a90ea61de43c5827b16fd08fe04a86c3237507660c0852105a2186c15d81d915a21d3c56d8ae9047e1bca0ecc1bf0a4207644848b271622237c11f8a291fd615ec54741d98c3606fc166837100be07645ac8aab27fa0aa420b8799072a0ac43d842d18a422cbc5d5920d01590aee0c085210c360aec568874f15d20d3c42286f2857706040df85210576237c5148c27151d0aee30d8181037e0b3402f840f03b24ff455541d98a3605bc0ec4181837e06045798bc91666017ca088ab6830306040df82bb15de2b4456d83710bf611cc8bc941115090aee0c081bf05762cbc58885fb08e60b44a088a8e85a30dcc8bc42bb830206fc1b882d113120b345be869702321a6488c816d227a12842e486a5057609242778ab285a306fc1b8805f05a20b3429086c308320c9408c911902da141433c868326a6371c6cf83778b3e4b2a192d3fd15410b46237847326962a7a0c0c1bf0d8600540c08af317922ccc02f91bb156d0606308850b002a0b444708ad106e213f44e7816d0d4206045428aed0d4a0d32168c015037e1b0c1928b1905a20dcc8dd8a8e864b00540df86c306e20b441bb8b7c85a3142c08c82d106490dde02f91bb15410aa63dc85fb08e64ff4201842d014e1fb41208613281618fc15882a8864b3674a2c8dbc85b3189421742d1934e049c2568f3e858b0dd41629418859f14843a78ae915a22a14496816f0f1e0ea20dbc629081e1b0c90480150ffa30fa05ac4851fce18a420790f11f2a332c4dc8631075e06dc05a851318110a7e2c886b084a31854363840f15e22ad44c78b3105d639940c08f57036e30da11fc849108a138442542098bee1fd2102c05100ae0b1a0f3c40109d506de06392a8830318540c0817d08321b1c3178f570486273c4db84f907a6238c21e84628367079c2b4932706ed06c603b90f1032b20dc0bfc045003a01dc1bc82d90d9220d48be90230d3a185c8718501045a10043a883d082f3233c0bc4045808a00740bf81b7178d05fe00e8077008a2f2c0d8817e831b0cbc8f1417f86f20b7c81181791cca4eb40bd816d0e0e)) (q (ReplayFast.packedGroup 6 0x153433b86af0a9e1acc0c9893720a632740a4809a8327064c0a48ccb075e17a42ec844d002a14620c9c18f02921a0c0c68cbd23fa131c00e418f82921a0c342867727260b6c00a8512823f12c408f40638676018a0c6c0151ec9052667183c1029105ae29982be82931a0c29085d90cee060435786b3047205940a4801f039232d448b84c500ed052666583af029217a42ec8537089a19dc35986af0a2e05ac264920111ca09d20c0c5410a9a17642a786770d5e1acc49b8c9d0d72414a0bec52102fd05ae29085e10dee05fa0a4c14909be05aa0a4c683029232f4263816b8a42178437b801502fd052629085e10d0619dc37b86af0d6608e40a480e902ca005448b84c502fd052633b86850d064e4c2a081490886005428b41498bc215342a786770d5e150c35983ff047232740769053284a25fc72882da827719dc9278c650d65049e011806f02450486342900f045a0ca2079c5790a21039688489768167290c637408d984231ea015c02b004200a412389c280d3153c3638419220d007e00f8069014a01160228069232a007c07480f1011a1a643ee80b3002a00dc97d82370a221b6c35786c3027e131c25481d9192a132c11f829d208d02ce64b808d803e01a404680a589be0724052408d8166007c0228069065e465464a80f101c604fc3ee836b011a1b1c25292fb1ef64fb435686ab11de0a847408d6f1d7634e4763847d1d6902362898de51d7234dc74c808d1ad902ce00f804500d203a48ca84df014b04fc04cc4cb0496131c02b86e90b1501a604c801f09be02640348045003e00dc35590e4813f496468e40698132007c26f80371d86007c04c84e3008a1aac26f81690a261b1c252941d00d2027c10f813f0df1027e00f80b50132137c01b84bd003e02d404c84df006e0d1c289941d00d2011435588430a321ab49648447088a3d0c17d865f1c863aec7408e6b1d8e3ad419c863d0ab22faa04cc045003e026411a813f0496132c02b809f0a8203cc3d383f10112029436186af0c26194c91f8ebc814b011400f8099027e132c02b809f0a8203cc1f893f500c61f740be409f803e011404c813f0996015c125809f01ca1ba44a7409f803e011404c813f0996092c03182690242052404f86c3098e1a0c252819704ce09c41d3930d0a22116421085b513b633bc0c98d47031e395a04fc04504d2048400f813f036a018c0524099808a007c04c854101660144073809f1e0a1e7409f845b1999027e05980990a7a150400f806302d606a404f81a504a2402489987a70276049c127416b803e02d40318180824f01442659133098e145c0d1843508c2300a059c0990a7a1504290801f008a02d403180b30d321f6c2868f0507fe04fc13491e909961e9c22c87dd13c205243618647261a181436d860b0baa0dfc093818d050634c410a93748167026400f8249027e14f42a0824b0996402489981b50f4e145c22c8441086a3abc9864099803e02cc04c806302d502ce00f80b500c6011412482950d861a64357813f0996131c0da8683094a12a40cb8353074e061c309851101664c3414e845923650a5600f813f0492007c05a806305ca06d41739322849309a402240a585ce12f204cc09f0149018e00f80630132029609f87dd25f60a52031c249003e04fc09e81af0996131c031805124b219fc30a80a4852b40841284249803e2f7418e84c6832f1da4991417d86d612f20bcc0c71a9101160bc801f029a01120bcc01f008a184c08c416b803e02d468b408d99ce023406993c6829b137c86841198d32481c01b86b2808b065c00f817d059e04640228e9b1bce36e40a68ce70e8e1f6476185210a6a14dc75f90151d7501160228119003e16a40bc4119803e05f408c89d9008a05ac25e826101d63b0c25e82af1c86379c6dc8e6b25920fec0258ce7043a3aec75a874303d3037494941198232007a0bcc2d103d105ae14a82651d35011600f817d003e04fc761834f003e092429a853702d646742f6804503363a6c7408de71d7e36e475d8d21044203e41f4832482d714d416885350996015c29b81c90a4209ec28b842102f20db40b54295852a38e2124c249069e3a6c74081e9033a0d3208cc31d02310d3e1248edc83d3007c0f48ec2869b0e1c7584349a59212f21a3c1e91aa504ee988813a86733b142938eba831f063c6e44325828e4a0a188c3111d1d0c7633c867f0d064d4a188ce8d1ad23a243998e0485e7177c69942e5985e131a168c19d02f10b3e05a801e8577161c26d427b9e1601a42ee414d829a09ea150c057074626da141cd1f1b4e063c7124149923e052213dc1471b09095662b86b4806b00d44b38eac84a3132c02b896e814b031c05282a2849719e4263424982fa007a0a4c9bb0c6605246c0423f972e185405989cd131611320d1c517016627344b3413ba8ae04ea09ace3f026a38320cbc13f003d064e1f4847b16de4052093c1271c7d04ee810896f0276061a0c8c4e509c602220c6c04b0092355a0c0c28302fb1f741b54179827e44847c4416f98c231ba09ac18b1a69049e6da818f1a69046688b84c6816b04a4093911702690296121897c803f20dc00f40459c22328c6dc401f82fa2bcc0be8181008a06fc0528baf179642a4348883d107e1c443898119086214b459984cf02de2d9405a8bc90d9202548dd8ab7003e) (q (ReplayFast.packedGroup 6 0x287c20385fb005a3cec1008a3c829303cc286811914761a6487181490d5e1acc2db9055129d05e687880f28293101c357859114921c3c53a83b30c5a150208cd0e3003d04461a482ae81e720dc07981190222298497e8a548223150400f8179092e124c08841198a82046424d849d0292438c4a789b30d6e0dac3298edc82931504162811981e6150408c85070926125c23781110292297c53185f903a220ec3f694090b22253c35b4119a69a04620bec69d0d660be412a411981e6148408c850702fe292a08cc54102fa0b3c28b8a53032a11bc871811910761fb4a0485910d6e1abc783869b274e26cc51e836b27790b3e0be8a56858b125428b40f389da150424185168027004c079402b802600aa15fc013084909be009826e8557004c18742a98026143a151c01310a90a86009931a853b004c3fe429b80264c3214ac013181d094e00982528507004c9f4427d8026458213cc01311e909d6009857884cf004c26a4265802651b212ac0131085093e009943c849b004c2e8424980264b0211fc013237508e60099232846b004c13e423180264922116c013054508ae0099256843f004c945420b802646f2102c013237d041e00981068407004c2f941b180261a220a4c493092e044400f406b8fba292a002c33b00d500063478203216e000498b81490aca1a940028a2b036227c2101ca53144221ec43e8041262e27da0feca5327ee20cc78182df06f24c5c41a818525ca0bd4317820304161b12021c4450085078e19d825525b1075e00986c9237507469fb917f03f9068e7f58a50832f0dcc1b889f08293052453b41958bf2180451c418d831a28e20c9c7a108fd05e629081790a2d063e20b84b480d70b5c194402f805e01aa0c6c86b10de287402089f282930524161418b856a0e5a0c0c521032905e697d817e82c3004c0b04069883244f4234886d0956179c034416f83e63e920b5c41902f2207a0a4c899008227fa09dc463165a18bc077412580263ce208cd3f722fe044e3478a0a80d301a4092402d8c4600b2060c623058902ce36482a88137053408c408d8316454a040c0cd0b2901ee09f867280c7051c7f140618866093202cc0491285011604186fc806f1a4c2d540158d261682009c0450026005429c8036802b00540288060808b0054264804510fd00de00a81d9002500560318013006e40b400a403797ea004c00a80f100b100560318037002a004c33b8535010201ec43086b080f7005401b80130a6a17ac2ec807a8103004c64a85d9002617ac03dd18504f100de33b80370d65018e00a8cb8806f19dc35785e10bd2004c13a88e508c500560098037205a005201bc01500320afa00ad0e300c5004e65f8ce30102006433b801302c62fbc00a816b0101006626f8036802b13ac20086b0802719dc0098015003232743584015802a19dc00986b0802b020400984010032332c1d785e90bb20994226807b002a332c1d785e90bb20994914407b98a602040228ccb0a9a13a4059830080333004009c081008a15342a785510cee05a435680c1011a026c29983fd003200dc6478b2103a2044c03d80531136224c4468013191a313c46181c112d23112089d2c90d5a03042f585d904ed026e04086ad018201142f085e90a9a17642a785530aa2195409d80371642026c5378a711872335c98a829b08cd026e665903b19210236040808d0a6600dc1fe8cfc811b04ec2a78551010200dc59086ad0182011466583af0a9a026c132808d18722e64537409b81021ab42f085d90caa0114341867d0a9e154c33b8cd714ee227c61c831b04564c5404d80c5022504ee0f1808197ea487404040c199960ebc341867d0a9a19dc11882ff0625020667181810182063433b86af193a0202060d1fd0302011466583af01822902059c89310f20ecc438409b862e0aaa046c67d00aa0a6c18d896281030cf419d882880c726bc9984045810205240228d6b0bb2018c0a480810b52178433b865b03261ac4a428dba808b0114040902d00c501160408063029216a42f086850a9a17642a786770cb601140c9864b0d610206031808d0166026c05980810292063465c40b380c602340b1808107fa052404ac03709d50236040808d016630cc9648cb8811b018c0a4808107fa00dc04a8cfd011a1a14135830d003d02562a7855100c6052401b8b210bc217a409d855f02da075c0c786f7012a011400e83650a3605bc46f8ba9283e1a9459e8aaa831f05242898063029200dc0b7c67728e20c5209dc149031a020204dd24f02dd02060a480450c2e020403186ad0292332c1d785e90bb2026c226818f023200dc28c813b1829063e031808102c610040a484ea8137018c0b184010d5a05242f086850a9a17642a786770136049c2758c87006e196c18481218466437a04dd11700c5020603186ad02921784342854d0bb2153c0228581061a437c185865a80c7052404d80631ad6052433b808102421ad2040c6770d66018c0c7808100da09d20c9c14902430cec022406397ea026c632806323f6026c0ab812080c7026c0318bef02dd026e5fa809b031e038c0788060831f05248ca409b8292332c341818f0136023466d8cbd098e31046708c7b096214945bc409b832619dc35786b3126e026c2a6854f20a632740a485e9008a0d0c10281490bc219dc18a82fc8137) (ReplayFast.packedGroup 6 0x43c0088e93024e00b2138c271021d0afe4eb8e8c84e3445c34e8caf020e48aa087c0111c6603740a285211b5a043c15b825d89820712087cdad002238cc06e852105e63a4493c810f1c0908b6740827100ed043e0088e951c6603740a28521195e339c3a187470e7a1ebc39887910eb2071474082fb1d1a08b46b494290a3e14741b984ed1d06043c1a9801f00ee1a7415f422da4b2185412e822c85f7244417d924685e70044237866280233a4c29a8e910022381407f852105e613dc747412982be04a434e820a85f735a4210925885f33a34173d2651d1103f69798dac80233a4c9798dad00223a241798e8f0a6a3a5474883e9033635a469080fd19ce3a343a192650f5e108495c4011875e4bcc00894370a6a3a4a008c19b05e63a3c17383e30a4235a4690847b0f821ef43d2872b076a004405d42e78842109c17342f38a6e3a4a173d3e31a510b9606e80cf1d1e22d46b442db86320c6c0d28e831cf235a4152828903a90b5600c859685a7493c6d642d182ae377a103c219062e39e2076ccaf01da10fc1324085810a32bc0c0ce930057368c57a86090055009671a80250b7616f426f88bf0bdd009626f8268801f3f842dd85bd0b621254832800f004a22fc3ca8181116e000452a402580ae014c83292d9040d003e00784950a82009483284df040f060443f40259fc2125400785bd040e150435380eb284a16c40e686ad004a4acc42782a9024a0e9c76e4025a0ca1254007854109be00040c08a54801f3f842dd85bd117e0b4ca128fe10b621254013800f0a6a49bc959400f80ae008c0108025004e014c24a82d305e603a47f085b120ca438c16887730d52003c283881d25b20dac2578124801f3f8403782d3284a03a424a800f25650b4e7f085bb0b7a0b4c7f3894485a73f842dd85bd0d4e1aa445f82d180a601542f841498666052202cc03900b10b3e26f853c853f00b429e40e581ca339a134c0531ce508361b78e9c80f701ec1418b1c80f701ec2c8820d0c2e2b8a03dc20d15c60b5c19d807b274a007203dc20d15c60cec1348b91100e2e541b8829f059e30b46af88190cda3c842028b7900f62a92167c2691722083457182b5154a0da403d817f14810a7e5ca820d15c60cec1348b91053e0ad455282c5870222e214fc20d15c60b5c18481db04d22e441b88807185a357c40d86610fd615848248b8c8527099c726428f8c2e43a487185bb238909a69738269041a2b8c403895f154a0dc438f8b8f13ba4b8a134c20d15c62e4c302920704d20072106c2e904190a0e3ee801c84d30064871420d803e29020a4c14902fd07f69c48057051d07e6174801e83cf07f4519801f03ce4c9458841e79466007c0f381f9070245f40f9820d16be16fc7d241e786da0dc40f341f9868a07e454f826916c2482416c883716be2d94352836905d62b6a134c1fd056a1a641418b5b04d217d490386dd0a122d441b48a3316b20e7c56d42838c3a0ad41b7823d094d09a634c861d06de08f48a486ef0722205c197829f1c6107e65888a9f16c607e45ae85fd12be07f641b8b6483f32d8c5888a9f12661a6c0fe81f9056a2d8461a862715b62d9417586a505aa2d7a0fcc1fd06de07e20fec5910b622d84946881900b73c84385805b080907e611e883716ca257c2fc8c3516c207e44928ada83f3188c3c58ff91eda21347e0828d183e2d7a0f3d08f1621078e16b90e30c2e20d40f341d583aa27e40f1827513ed078e4f78837140a27c41b882cd13ee078c0b6834b1ff221347e0805d13fd078e0ea8f2f13f107564f88837140a0dc40ea81d113f620dc502887713e907564f88837140a0dc40e889fb06621f8c0ea84a313e907564fb89f1027e05cc0b88837140a07444fd851b239e216c42b84f1081601746fa89ff02660c7c39f82d30e0507464fb81f903aa28148f5852113e2473c975837103a2172434e86a505ae04fc4ff84df03c507568f58fb7140217e485a81d483f319b44fb91ed13ea27c48f591cf10ba0dc45a588470c3e280424689a313fd07568f591cf13ee20dc50286cd13fe04fc26f93e683a327ec0e892fd13f1074679d818506d613b40ea8a050df60db40e885171d8507564fa84ed13e23cec1b881d1027e02d426f92d90a2e499414941d1a3d627c44f782cd239e3b344fc89f50946170c41b8a050d4a42e44ff418d8552007a0bcc01f000e0b5c8094149803e1a2c0034109848e1172000c6cb029200b426f8181106e00044d9851714ae07f43478a3c80031b2c0a4802d09be060441b8533031a145c529810902f2000451e418d8d96052401684df030220dc29984cf0a421b1c283826714a64d2c0c68179914e05e20c6d1c9107e1c4c41c87c910761fb47b6818d147a07443478ffa83a3186c0e88db91d76390c4fb847508e2052c1b982b526e64a3421182250721074636386cb06d60b5c19d82a903aa34ac27c816a82f3281451788ab0081052601684e709d20c0401684e90a66197c1d881f9121d03ce30d9096805b17bc01680f30a12046452f90f114461a6435990e3065e283c95d8f3b0402292a016c8370bde05240bc811901e6143428486c30d32438c35786b3065e0cfc01681d10f2a3d2409f879d09524b64073845904d2184c14141d1941a294c34b84a314424aec1b882cd1e7606562e486750d4a2942016ca471462))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c740403980723a5203fc01f03a9011e1fa82bb0b0e028a01fc01f14fd00e60748ddf005200e47488167007e381407f80471ad2014407188b513ae02247478e8d07f23a2494c87b30e8e04ca023c0b9007e00e4748804707fa0fe41f98310808f03a46ef803f1c0a03fc01c8e9102ce00a465780470112032c896872f0e8204b467381471b5a39fc10f91ae808f00fc0748ddf1c0a03fc008805700da3a3403f8743008e465473f407f8e621eb492e92f711a234a474780ed1d1100fe07e819b1ad200fc7478d2100723a440748ddf0052050c07c89111d1a015c1f992751a52013e89b925c807f0674741819b1ad200e47488167005203c41fe89d7158a022473c82a505123e1445e403981d2377c008803f1c0a066c6b4803902be36b467388230e863a3c398925d010a34a201cc03f1c0a4bcc01c403f81d2377c01f8e8f01d2377c07f91b70e7e1cdc078816d099e00448ca91931ad639fc08b8dad22de48b474994371cce10f447591350c52102201fc523110500e60ce8e83033635a40748ddf099e00a46d680f910463a3c078810f01122b141348e79054a0a2445e4029802201fc04181cb061200fc6d682db00723a440aa80291c0a06740d381a91c66377c74a8e931ad21494067882310ca3a3c39e92c90eb20adc0e2403f805234ec7024039810601fc00881cb05b60cbc17e8011233500a60278039005200fc2218e92807f3a3c01f808d83f63a3a01fc03f1ad20b6c0a8802902da004400e91f1011a3a4c65b801e811b024c42c8e94807f0b6c0dc8039005200fc1978caf011a11841518edc811b10ec74940878886111474781e91d1100e6014842105b60cbc694803902b238cc2ae87270e82329c0d5805998ee377a01cc04f1ad234a40148421011900a60b6803f05b6084403f8087002232bc0c083211ad205647198151019e00a413d8d29052e497474a803907de1cbc39685250e363a4c7488267023d00a671980cf02a20844041807f1d1e08b402c80b7005244b4397871b0076048c6d6405980b234a213dc99708b20992116c3e305cd0606041807f002206040e58e32830300fc22d8e8f05b60844041807f00e207ec92c816d1c8a0544008845b1a52346c01c8e8f0e4a071444584270eba108c49a8e8908e23a5c15c85b314d1047e8ae8dad1d1203ec93f403f807e013e0ac8e32808f03a44828dde807f0ab4702803f1d1a0b6c1978211010601fc0388087037209ec69482d31ad2011c74783dd25020bfc6ef4047810e01c403f808304220b6c746803f055a381413d8d291c8a0b4c6b480d50072013c008849f1d2a060474b82330b66399c02383df07b63a449d18e88808f035401c8151195e108c38e85250e763a44023811e83030b6c0dc804f065e084465783e103023a446538267035608b2169c0d5007205441798e8f05a645c474b42f387ba0162169c011121e127a13dce9305a60ab403f8071010e0044657802b04f63a3c00e852905e50b4e01f80110a210ab6180803f1d1a01fc8ac8d2905a638cc15683df07b60f847488e891d2e16e49d142d39a52035401c8ddf05b6084418581a91ad24974397874111f621941698e90861706e4184c2db065e329a180c2db065e03a40d38ca685ff06ac653403f807e3a4a179d19b1d2100fe746804f05b6084401f8d2900720bcc71980e91bbe051c17f8e8f1a360f7438e82ad0e86381407f890485ff0b6c1798e3301d2377c0a3803f1a5200e4746843d1d120f6c1ce82ad1c0a03fc60b83db009e084482042ad85b603a46ef81470422066c6b480cd055a19a2179c03f1a521084746804f05b60cbc1088083002206e40a880d505e63a3c21e8e8907b6227421b8e0522c650dc8cd82fd80323b72179c0d500723a3402783dd0f8a07ee2938e94807f3a3416d8443088a3a3c744803f05e638ca01fce8d073a0b6c0748ddf028e00fc690819b03f63812179c15101ba00fe02783e3007e084438487a925310b6e73f807f00e2021c4a740ed802235e431480ec85a338cc15b829724723a02116cddf1baa36b20c0c15307da14942114177803233f20acc0111ac9047e1338dac822f00446578181022d043e6d683d907fa0fdc1f88e911d1250dc746814f073a0f1c3d58737023a07e408f40e98022067c6b48159039604046d681991c0a03ec00880e901e234a408b8e8f021e454c2768e9308421442080c101235d043e0cf8d691a42024c0bb80ba8187055c6d640119d2600446ef810f1d2214d429981571d1e36b40618d45034a35a426f822c8187043c74885351c6600446ef81571b5a052c2998e8f01ba14840e287590ebe1ea43d780c309ba130c746929924be491c3218e88818700446ef810f1d2214d42998e8f02ae36b41168d69035606946a285211c66037470280fb029607143af87af0eb21d247418e051c663a3c06e93dd018e030c0ea82d11a52023c1b7817485a34964934842124a63a22116ce331d2a00446ef852101ae38140d38837045a09c603b817f1ebe007a116c0111bbe069c16d8ca681af052c0c480d6821f00446ef8053099e00b40cc8e050022377c02984cf005a14dc7478521033e35a4690809301761cbc80f810f1b5a053c80a410f85a20046290812b00223a4c0878e8f0a6609c4016805104d208b2138c0111d26043c7478533005a09a443f410f84e2) (ReplayFast.packedGroup 6 0x1407f40ed800a03b2074c00501d1038600280e082ef001414f4109800a04220b5c005031d00060028000805b00140164169800a05aa0adc00505b9056600288cc806b001401a4155800a0a2a0a3c00506ad04ce00283408263001415e412b800a321a093c0050f8504960029274823f00144304117800a07d208ac005139d044600282008187001445440b7800a267a04ec00506090226002901880e700144c64071800a259a037c00512b901b6002894e80af00144a44055800a2502029c0050ff10146002893e8073001440f4027800a0222010c1111d8500160108005003d008e2ff809c80430454452806f00da00e40e58023033a20ac442805520be224c02b8021004e0144029807310f2049c1df8693056611bc03880b710e2101c1d981031bd6370469f8d7111623b52038c03900da01bc08a88a520ca072a02ac03900da01bc0e5805700a614d4265887e8073008c1c081d5070a22b401c8869022a229402b8055113e18144b5889b0a921a9443f8115114a1a64011836d0d8601bc036807100e6026c19d822b10f2030c1784055807221a4011838103aa08f41c288ad0c460db402b805500a2014c15a914907220cbc10d887e80730de4011400580aa014c0024023822e0454452806f00da008c01093110396280c0c38509023e227ca1d80390dbe217208fc115114a01bc03693110396008c08b802114060e3c0c34117822a229434c832d0249045608b889f022a00e40ea4115823e05b408a886900aa162208ac117113e17e408a88ad00de01b4038807312be3c7c0d6885c823f04544568117113e186c2fc806f00da0154028805300e201cc98f886906e2257c42e8381265e06b4152832f0b9d045e08f81d9022a22b4446805100a6045c0d79311113605b41b686a50c3e42b47c78885108a060c790870b102a21a208fc05700a21e5a08bc05700aa18942c74115822a3edc44f41158072409442e40398c7201b4038827f056a00e2087c95f03a903fe34e899f036103f630a8243040503b620788ed118e07b41238243032225f2074c6150406091c6d840e18d3a091c08481071861035e2fd8473038e48ba061c4a10b810276251840720d1023611082250c8102169fe87ed2742075202cc0590039020600c817c80b320dc536805913f6223410040598d320dcc02c8a6924120b6400c8a670d5e164489183c51f8d016630990f121aa026c5128a11065e4aea026c6c3055213e48bb4049a41218142d88ec90ad605dc737403985920042014c04d20a100460248d6901023a3c22d80291d22016474a80391c66149400884cb003902060148e91007238cc02c80951bbd00a601c8e330102023401c80491ad200a445a816302d239fc6538dad009235a401c81a91c0a351402c8ddf007238cc673914f0e7e0bbc80b8e81010a399a040c0591bbe01246b4802901023a3c45a816302d236b46738dad1cfe01246b480391c661cf43ac809d01aa34a404b8da31d25027602c8ddf009235a401c8e330712487c74181a91c09020601c8e3300b2377c0a280491ad200a406e80811b5a02740d48e83071239fc0b48ce70e861cf43d78759038a0adc07082fb057d027602c8ddf010200e471980dd1c0a351480d4081864e058c01c8e3300b2377c04081e11a51020602c8ddf009235a401c8e33005203844ea89d707f23a347449299234231da02cc0c31d2a00e47198011022a016406e80d51d1e34a407680811d2250dc292807a810300e4719802902ba0b9202cc059009235a40d28e05007238cc0c4814b1d2a06ac01481c5194e1494293815b1d2222d47474059807238cc0a58115009235a474a81a51c0a1d6c3ae8737203e469402c8e91286e149474985831d1a499421084450e4a34a202cc0491ad200e47198e95035600a4008815d116a3a3c29382d50039012601c8e3300b2381404080491bbe069c2cb40499d2a020401c8e3300b2381404e8e93249e36b40a58049019e02e409581b501ae130435681c51d2e149c7478d971d1a457474483e7040e3752040c09d00323a54008801d00b2381401c8e331d2601242938e8f2592020469440d780723b7204ec09d1d29028e21e8510813b00e47198e9102a6012429289ab0eba407c80a80391c66012474881530a4a26ac3ad901700b2381474980cf1d1e4b2464f8d288093016470280491bbe3a5401c8e331d2600440ab82b725923a3c2938083827e0072024c0491cfe020c748809d003d020e02c8e05007238cc74980491cfe0b4496480951d1d012601c8e33028a007c74980591c0a033c0248083249e3a4404a8e8f1d020c1c73388f901461d0c09840a3a2ea48941ef8e8922ba3a3204ac1450a520fa4043c131205e1362041c0591c0a00e471981451d2636b415b803b19ce4b2474087431d1e020c13588f8810701243b18087039e0be202cc03900b205b405c81ae80b3055c0418ddf1b5a03ec01c8e33029605b46a28059019e004489680a30e560c643ac8e951dba071406b85251d1e3a44087815d0129028e01c8e83194e0a2418d8e78810700e47198093019e020c39780ba810700e4719874118ed016601c8e3311961cbc3a0808300b1021613592131a51020e0418039010a0c6c65340858646020e05c808307020a92041ce79007238cc465872f0ece084c73381d502da00e4719801f18be)) (q (ReplayFast.packedGroup 6 0x236499481ab0ffe1eec3e6842900fa03640d49014818701fc3fb80c32182011a00ac0150946011a00ac01500fe1fdc06190c1149240ac77c881281871dd41668b5728b628ea00ac07f1dfa204c51d807f1dfa204c04685470d7e101c2ff880f14920ecc01b90c111b22cdc00a87ff07da1eec21480d90c76064a05ec3cb07410236023808d0137007c51d408d894601fc34a8407076623743ea89a9054e040c3fb87ff07d2148c5cd87cd264201f446a808f250e036439480a880ff007c50d407d89460ecc473814f096501a6203815280bf007c523404d82ae43a2023c01f1491010e62a84c6800f2a340238a9b000e20cc86b400780fe2a3c00382751521001e78180071526010c54c8a8f106e2a7428d8feb06a9011e03f804315322a3c302833b0135010e03f8043152209d4547404380862a6c03f8007152620dc54e851b151a0134079404380fe001c5498837153a146c026877d151e001c5498837153a146c30d807f03aa06fc36182e9151a011c545840f009a3c5c198846f08ee11e4388908912360b0c26986a500be2a548bb81ef213e03b41b4804280bf3fdc61485f70d26164c7d387650ac101361e48a8e808f29cc0c18a94800f20dc290800709be04640ea4007800e075200dc4210005003636186990361000e01c804700d201f450d86c3047e281430e82b520ca000c1b38a2f245e0dbc977878b065e3db440881f314ae04fc809800d2241000e34c806900fa286c361823f140a187415a9065009a184c8f38a4914c6128c0018a7b0a92006c16582df145e017c917836f03721e2c3c685c1041a3db43f687e30172204452b8577267e19140b685272185006e11f8a050c3a0ad420781b10036179c7bf8a2f00be0b340dc81ff041a295c05c933e803703a452b4003847e281415a85731eae18bc00d823b048a28bc917836f0f161e3422b87e3000501f6361823f00d2281430e840f0c721a741b482d721d2099c19d90cd055229249c182312092076c2c8884f1ae629d4317869304de11bc10440698c721b0c11f8613003e1a748bb836905ae43a4285815704ce13ec19d90cd05524e0c155820b04620de41949049057643fc6b98fc71eae0bdc12d8e01056a2ada026c6c314da007400f805d06d20b5c0d290e90556083c0b09012808f43c401c86990c36103c361823f0c72184c023801f05d245dc1b482d7067643a486682a90a1641241498157041608c40ed9383028243fc6b98591109e3d5c31780e104b60a6c137839b026a098c700846f04420cd43c087a3009a0f941db83830d260822026cde313fa382a023c61b081e1b0c11f81d506e60ad402680470a16274c9a881150d0e090c07e81ff23ee0b0c22a870d0a8a289a023c6c3047e0754832805900fa07541b982b50d3201a41d58047109a133c3898cc30d6901f65078a2305d603fc35288f100ba2972023c3730662146c1d587e30e221f342958849108a14b423c84771eda1fb479081c1056a186c9b9891900fa128c02384f126b6174c2e2840d0522023456a407d831e282a034c1d5056a0dcc2c880690b4a01f442488450fda3ed47908c2d0b8a02f428d84f1094603d205eca0f0f0a288a03ec3ab1f822972034c0690756283c52d8d67144501a615a8849108a1fb47908c2d0bee284c3c28a26809b4194361823f03aa1a6430d86390c2645dc1b482d7067643a4285904905261ad40ab8231065235cc0f9837f1eae3f1c11d88f1051a3dac9ed40478cc2199c34b9141140d00e601c833b21e200e4197801f1412287495d81d5022228ca01cc07d008e14840d6807d008e148431c801f08321a64361917706d20b5c86c8013009a0a4c155823100721ad42cf80c700d101f6309809b1465011e31c86130d86053434c81c315ba45dc1b482d721b202f400990c70556055c08382310a220c0c061832900a201f42cf8d7321fe161402382a10275070e0fc8058829b053486a801f141105360fc814d146506d686a801e835b14448bb801e83571a4c7fa84b280a301449fe41538bf6186c28d8473096e0cc43b58f170ab61f8c3dd815307da135c0e184f526ce06a666487d0834b0cdc0f580bc832314849068bc8831f1e1450f4187803e23c20c1c40708e618fa0b7c18702de063c5c5819103062b820c7cfb7030e06ac5c4416f82de20dc5c5416f830e2e240c78b870bf206a458d861b12be2a8c0b7883b10661fb478183711f8209049c68b8482df061c5c4818f170e06a458d917f0f0e2b845c1837102dd063e0c78fb71715063e01286e70a4206940c3c18706d2063a0c3c1ad03522c6c36581b51716064457081c70bfa061c5c141b59f6e06d20e3c1b503522c6c1b8895f15460b0412091cd170627748dc8b84836b06a458d8b870bf206ac5c5895f15460644570833b058906b664b8b88835706a458d895312aa2e1c0209025154506a67d78a3f06c6007a0d2c17f147d0676348860120ed0646174818e82df30d42b3893d0b2205bc5c24187830e14840c14187830e2a8c0c8834500ee28fa0c8c38105ae04fc7e490ef03e60dc45c284391f49061e5c4895f171217f40c38b82830701ec2898a3f03062c6c1af8363211e06747ff418383062e220c3c187031f007c51f418797121a8c58d818396ee044402e8aa3170a188c2c64181822207520bec623283503fe16680c0800b) (q (ReplayFast.packedGroup 6 0x3b0c29b85211c2236e407d8ebf029e35bc75d83e901a644b48c5872f08421ce403b801f023a4ef4932846480ef0ba41ae80770bb503ce07980fd8a6a3b0a07ac6ab04f903ce09f8139033203cc8d78db881e746147088fcf1946003a076c3f309d5038e660826680ff01fc76140c59d3608740628e6a80ff00b403f40e1843a3a6a06dc157055d033e66080dd01b6033c75d8e811ade496430a8257047103262938ec325923aea062ce9b1982085c11082251cf63a04763927b04a502261f9885f0986379c0b38cc10112275c69c80e31ade4974397874119ce099c6dc40c3a4ba35ba05ec19b1add02a618d8e7a81370f7c1f28eb707463ad2048c5371d8501561178054811b0ff48b4407d8452015203cc3f9023e4b5c119803303a6049465092368047222c443802300f229a41418a2500fa01040ea407da04a01f403c8a6914da0a0c51280230bf2257a03fc283144a01fc0ea8a11059a008c348807914d217e41b793fe80ff40940118a1100f229a402d8a6c80f300743ee807900fb0754088801c80f328947db8a6d0046411403d406d82fa1e3c77b406ba2f6285202dd17f00b320cc3858f030071011e0888046808701640c0804300b300e4385800f011a43c4506917f14a9010e1b98fc100721f7402e8f210586016c9178a7921aa285201cc0430d921f7401c86371c060a047c5816b053900e602187dd007220640ea93a10bf2026a021c00f008601747e0803910321b9c08881d5274217ec2fc800314f100e63b78059001e010c02e803880870dcc0c0403980d611bc30d86e71f823e3c16186610cda00e452e8111027e146c0ea8a67056a204426f879525b207cc0e483cd00da010a01ccf351e5e05b48358a790036142401c847314cd01ae9ed8feb22a10166364846f273601ac1bc87dd048a3ca47d0809114aa05b4335866105ea0a1c0f386151ead008e02c8a6a802b29d400a8a62801f029c0238a531442003c31486c306e20b6490481b721aa294403c81e71cda28343528fc1149e099417588490bfe1a540ea8c2919b2434c011400f80fa29540238a5314420dc40078a4d03ee292c12681d50c4608f4377883321ae28f203eca5503ce01fc0ea807d149e1a34300804714a628841b886cd0e3e294203fc60112be288203ec6011442043c0238a53144201f41b8939914a21a940ce8f1d141901f60238a530c3e4e64528404780fe011c5268a0d144202a40ea807d14aa0b341ba823d05d65064352878b14a2419431781bb03cd02a603f8a0d14420dc40238a4d059a02a452a82370a12292c51e84a30d2e0652054c3710c3617e434886cd0fe6202c52888190ae1029e41b8a56813743c452a4091a5ca0754888817b0c6e03240b58468811b4c9403fd0d514aa01f62fc8a2112be075412083710c3628f434793630d9a20ec52887ed2719011e04688450e16212403f81d500fa29542fc804680ff01fc51083791e5201fc5108379011a21143858a5522fe423c506407f90f621f403f804114a901fe04688490fda186c37382b5281601fa046c6e70a4202440ea809b27b63f044788a5127362884317823d014e295404681bb0005029e04d93db0dce1484478939b144202440ea887b10fa010204dc1970123026c04886750345024637385210121026e7e0867514a102363738521109202340ea867514a2068c7e0809191e24e6c1b88a20811b21243c586e70a424b94a24866d11e24e6c2028a2080fb1b9c03e807f8036079a03ec7ed0c3617ec120938d0fda474c2c884730bf6186c5289385149e1a7c0c1835b149620c454b40478dae28f201fc537005900f6361840f0c520a7461f4023858209049e94015802a008c303855509da121446488e91fca003c0db851280470054011807f007e011c03e803d0c2a0914048407d811a01f2048c01f22fe20ec3f686c9030a22cc7ab8a7a811b005400d803e808f008c023803c80fb007c540404783ae0052011c01f002a29fc00d80231502229c2ce8037a62e0742011c01514fe006c2768a810a26185400a8555008e1c3c2fb86cf10662e6c207883b0fda286c25184ed004611ac1d7844908de2b2c9c285cb0c3a29ec27881d51faa061a011c5910b2600da00ac047002a008c01ec01f145d008e04d83b3080e01fc122803d0fc21f7c3f187c9107a01f48488023150100f612293770135008e1b386131fa50056046807f002a156401187c7007a2d5c51d807d8946235201ec0230f8e1ed404680150ab201fc0ef8557007a0b3434a8407008e128c87d88d500fa12cc21480d907da22ac38b9017242202a404891d08047011c03f808d002a00f42ab81df0ab2030c5cd882f2652008c25184070d2a22ac5408fbd107620e43dc87c9085243ec03e84b307d6148c06c9288804701fc16686950a8e1afc2518719011a00540618b9b2652101c2ab85910046203c2ba803794f6438452b402380fe00540618b9b264205cc0b89329047608f40ea88ab0c262e6c990816d0946101c046855900fe07742ab803d03b61a5452b8037004612cc1f587cb0f7243ec05380d904ee4844160872714fe1e7c3828593017900de267803681873bf45cd8b571476204c2e9938a806f4c1c09f85a3018a094200ac0150ba6030c5cd803716ae4e2c51d4037818600542e985c700fe1a540238b9b09460ecc01b88d72182) (ReplayFast.packedGroup 6 0x20dc01d8a1a80c7018c60d8a1880c7211441b8a1b007e283c28d8821141501866128a18807f00fc79a8a0c80970094506403f8096282c41b8a1b007e2832025c419106e286c28585091412008c0258a17008617ec239808510910156365805386d60022027c04b14163edc01f8a1a8097283401ed20900323b2460d86990c0a1b0c01e86290a22476420c8f2f0eda080c11a8108807f286402e8a150d4a187c3ee8b4b140d00ee2b985a700d6065a015c67f01d100a6299803e804f1a74363820b02b5001605b8005055601c2010c0190d65004626f809880171da42894009804200240678e42801300840138d6f01a23a040668d3901a63aec06580110012379c0058db91d8614dc1308c9500c20bb407240278042019406580111d7e00246f3800b004e066c04b92591c223b14761844324d23aec9de8523200d009e01080110012379c0058db9028634e406c8ebb0122066c7088ca3011e3b0c097874b277a13b405140218052004475f80211d76148c7624021804200a429080111d7e00246f3800b1b723b142928e431d8603c4030812f03f20392010c0111d7e00a476285231d76039c2928e430012379c0058db901f2050c01d804b236e1cfc3a1873700421c740138eb5277a45540fc811c804f0fdc013402180223afc0048de7001636e407c814309a2008408e4027842203140b28026805300a401080111d7e00246f3800b00ea36e2010c0111d7e00246f3800b1b7203e40a1806707d20f941f6809b1d763ad4763802102b23a6c09687450f0600ac1768334805748dc21e8ec28053004475f80091bce002c6dc80290e8245ca014c00b1b7200246f381430eba00a40e28e4280533b0c0148ebb0a6e008a014c02b00523842015c0111d7e00244418de6805311bc014819b08c900a60088ebf001636e40148ec3277a00246f380f924ca10842228d390056176c174804f00a6384402a8727015602f202ac0091bce002c8948db880a703e49388ba7236d013e008807e8057002c6dc800914ca379a014c0091bce002c0978db8802300246f3800b1b72050c01485210056390c067825d009e004475b404f805200ac00580211d7612f402780671c86033c29080091bce36e407c8143122204b46b7874324b21ebc9424011801600ac25e804f07e6004413080eb013a03847354011809e00ac72180110b2e3b7410a83171cf5013e014804f00a63aec2998ec280a700a40158e43019e14840048de7001636e40a183dd07c63adc75a83a304ba00ac00584bd24823b0a027c02b1c86033c0048de7001637546dc402b81fa00a601480091bce002c6dc802b07f20fcc75b8ce71d6a3aec3a187ad253100ae0148ebb0012379c0058db901f2050c01d804b005604b43a287430f06014c74d804f00c639ec03e801101be088438e83dd1d6e359404440538012379c0058db9028600ec02580530d5a004476380df07d6088a027c2e90012379c0058db9028600ec0258e9b05da015400880df04421c7494983eb1d6a01e4763402b809e38440148ebb1c8603740048de7001636e407c8143005612f476280c9003a007c096869d09ca1d0c09587af00223b743568ec707d618f423f402b80523aec0158e42809f390c0058db9031200a475d802b8046149c7624029805240b4721402987fa013c0398e110012379c6608ec3005600a469c40739c22002c6dc8cc101263b0a027c00b009e40b4010404f809e01dc0398d3880ef10840048de7001636e407c8143025a1d0c3d6873f202e02ac6b78ec3087a3ad422d88d11d6d013e02793c280e74b24761404f8012379c0058db901f2050c34c8c8924123c9c96480af1a72013c6b7400b80163304094402998ee1cfc80b8145011e15743a5842109da1442005ce4319823b14005852504ce3afa005c0e302ee002475f8de71c86051400e84cb1d86002c75d915d1d6a0f94043400b8012379c04a8ebe801304fc03b8e431d8a002429385251d763b0c75f815d0119002609f801d01063afc06a815d027e01dc72180c307e60024356854b0d4e01cc74d8eb51d7605441c683e30ec23a04213812b1a7100260418ebf00ee390c06780c307e603540ae8ec70c2e02a45ee8db90076052c0e287590eb61d7439590170e6e036c04583a31d6a0f9c7618423005214cc004800b064239ec75d926102360c6c69c82ed044e2752045c13f164207f404580c7017635ba06dc0771c8636e40a5861707e604fc660803101ee042c086929f023610ac07a8f6705d9030e0418ebf1d6e03cc75d8eb707ba030a054c225043202a2061c0771c86033c06a815d09ce036c35686a71d3605441c681c51d021d6460c812b0e56030c69c40db80ee390c30b8bdd1b72052c0e280db0eb903ce03b8e43019e020c75f80731d8e0f84079814b1b72185c5ee407382ba01dc0398e4281e7020c75f80d500ee390c0e2875d02ba01dc72180db00e71ab40398ed281b73b1c30b8bdd1b7200ec44080290151035609f807701b6069c41b8270810701dc26781770105033e06a80cf1a7102a60548e9a80ef04fc03b40938056328a03bc1991c2203cc75f8ec5033e06846b781011b723b0c03b80ff1d7603c403080931946007c221869d21ca1462049cdb901f63afc0a78093023a1cd43a48175068a003a030d3bd00c210f44759265058d03fe291801c80ef)))) (q (q (ReplayFast.packedGroup 6 0x2d143688ab910663c0c77e8fc1288e2fc47ea8190801300540088837003600840c88007068a1a3c21880088043004441b8007002a1a3c36888331dfa044400a81f7068a2b349a480088037001c1a280150022006c279801f0011006e003801b17920054003834504ea015200dc01500221a3c36888331e0614843738371168a3f045f8845f002f19d45594007906e005c0b680150d1e1b444198f03100a4c7c008801516722d3c28d8021165e3f540039449169d005e402801500221a3c00d8027002a004434786d110662e6c8618837002d009e36888331736430c28d8837169d006e59c87dd1755005e3ee81908023004441b803f14a5004600d80170fba004200bc0170037008c00e800b8016007a00ac02f007600ac00a8029005a20dc01380ad0fba006a017c02909be438c00f802c805700a425286c7031a00b2010c51b006207dc4229474803300c4195400f8fba00fa006c00d0022003c005c69d21c60cec16b827500320a4c0058ce48023003400784df21c50006010801100022d140ea80470222294a010c0110012008c0008837114e22ac53f804103aa18dc006861721c60cec16b859109ce13a4019813119ca0e9413386bb14e900460048011004500260158021001100ae41b80010bf2012c45388ab008200dc0ea4009906e00040158009001a0204007402b94fe07dc52f4025805632ea010c011001a004e0e6869d0026438c16b833b00420a4a008c025001d0006007802f008a008c0088001059d004602280230392003416b90e309be139c0088057026606f2022c045106e28ba022c00f008a287c0178049145601649b140498d4a0b0c73a800e808b028450f802f0ca2288c12a82d700a9010e3ee803880633ed4385841c802f137c08c4011802207244e84011a2ca14e429a8057002222448d781ed006226b46264011a2ca015c0af8f5b18e6459429a91af006214e4273805702be3d6c0828045002209e400b8117008631e46728204808b09e4225844f008a081494e4043921628e2002d24f0009005e6dd92f30a4214d40a44005800a005a01fc00502fd00f60028d2a807700145fb4039800a2952017c005145900b60028a7c805700142894029800a2f1a013c005180d006e0028b4c802b00145f14013802a006c16b8137106a0e04009401ba1c6005419d801b21b2097c14c84ea80370054183828e802b438c19d82d7061a058c076896b002a048c0ab802e802b0cec16b830d02c6099c2f1860905c613aa009c2d706760ca478e86090d3a07ac00980ef0c0618944b586b5002a436412c825f25a240b4474801b052a080c22d806f035d006e00286c70a2632a43a68c7c802b0fcc8e2401385c24d82006c053000b325c1b38369003e003c0168005106e00f408880130052007c006867b0c26009c09f912100321b94288801b14be29fc1a8804d148d004e16f800d906e004c254800c8027001401386c3003e00a4009801514c605bc34c86970362128400d8a5f21e202fc01d8a23007e1a949ea4015800a007c0158043004e0054016804880570014014801f005643c401c804d0036291a01cc37100710136251802d0046146c19883ab0fc621142788f210ba6398401cc01b145500ae016803c802700b40138511183600b40138511000a00a400f80230c261b0c37183670d3206c42508039002629fc517804f1476035c0ea81b300a1004e01680230a36004c50e82cd018200aa01cc02d004e144430986e306ce008c5118a5f146a035c015c14703a9004e28d8f0918261f8c7da8a2b109600e2002c36922ee009c01686c3002600ac00284110a2100ae8bb8027005a1054288401386d245dc34e802d0d860aa419d82d70026069427d90e90702404c01582790d6a0aac2c2820e8087006c53f403590be438a013c043006a00a436182a909f212ac19d850b0832184c1b492d502d2013401381550162027a021c03522ee00a201ac03505d200b400f941103aa01740218285106e28ac16691410d4a1e6c529405d85d2007c30280b3005a00f40074043906e29fa01ac41927fa00b441b82e9003e008c0ea8285006a28bc06b801b147500d630e82b5005a008c0218849108a1fb4790940b245e00d2027c4ed003e0052016d0f1009e07c426f80a50059013e0da90f1001d00fe1b88373000d00ee16c8a5c802f09e400b40378222003a01ac01b143900ce29a80008053007c00140119f020eec1fb853a8007283409f805d142a20dc50d803f141e0044011851b1fd621247fb80290372000c42587110a5a133c26583c510021644125852f08de21343898511081e3f5c35a804f03aa0cbc50b8373031500a602e8a1500521f745034029906e286c01f8a0f0022008c28d8feb10923db430f8111016a07541ba806d02da06bc09e80b9018e447c01a82b1006607dc15a8a19142e182408486c30c5208e432d4011800600a45068795141a0724008813f1419000e0018a07006e43c450c4037822600ec50b8837143601649fb40038076285c41b8a1b007e283c01b806114320dc403488370005018601d8a17006e044c01f8a0f106e286c28d86ed141a1a9402e8a14806f008c0308a090076285c41b8a1b20ca28642fc895f006d0186030803b142e17ec41b8a1b0097444c021403b8076012c011403b807e283c41b8a1b0a36018c7f58a150756) (ReplayFast.packedGroup 3 0x3fac0088a50801f000c007890d0029000e00683790005006600980a680070064009800d06f6423c001805b14ad006601c80138fba0032000c0130001005e31c8120802b049c00040118e3e0002007c48d0001002628d8018800f003c0bc4001800220dc0088521000e003c52340018002001c5914001800e20dc5d08009002a09cc0004011906e0044003807b1742005c3ee8b22802f002428d8007002a00c4422811102fa2a9a008c8370022007400484ed0322005400c871506e63fac00b8bf08023001c5d0400980120044003827500bd0046003816e80132df4003c007002a0044290868f003620dc0048be506e2)) (q (ReplayFast.packedGroup 2 0x519c2c28f630492093a002c01f21c6001413340018002007a003c01f21d2003441b8521007e04fc00f82d70d3a0cec86686b125b2001c9a281e50575003600686c7004900160028ce4801b007c13390e2801300f468b4003801a010c007800d2736006401180130dce000c4788a4b001200c41b9884503aa) (q (ReplayFast.packedGroup 1 0x137c867400180021f741bc81e3003d000600f80012326002c01a4001800a0004003801f05ae1a7419d90e30c2e173462d803d0012097c13680172762) (ReplayFast.packedGroup 0 0x1801f0d3a00042908837007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31856 : (runProg 6 (evenMask 217) (s31856,get4 s31856 0) p31856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h86 h91 h96 h103 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z948 91),(R Z4780 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1864 68),Z5864,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z7333 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4017 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R Z4903 u78 78),Z1134,Z1134⟩,⟨Z2056,Z6342,Z2056,Z2056⟩,⟨(R u121 Z2941 121),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4382 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5401,Z1326,Z1326⟩,⟨(R Z2345 u111 111),(R Z6745 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3318⟩,⟨⟨(R u79 Z640 79),(R Z4601 u43 43),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5761 u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2639,Z7038,Z2639,Z2639⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z4817 u43 43) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R Z6014 u46 46),Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z7403,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4041 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,(R (R Z5268 u43 43) u106 106),Z1164,Z1164⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R u121 Z2979 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4408,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1381 91),(R Z5546 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2454,(R Z6819 u30 30),Z2454,Z2454⟩,Z3359⟩,⟨⟨(R u79 Z737 79),Z4644,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1680,(R Z5785 u106 106),Z1680,Z1680⟩,⟨(R Z2692 u60 60),Z7086,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3621⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4861 u78 78) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1964,(R Z6154 u46 46),Z1964,Z1964⟩,⟨(R Z2881 u64 64),(R (R Z7449 u30 30) u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z315 79),Z4224,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u86 Z1212 86),Z5297,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2219,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7763 u30 30) u46 46) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,Z4498,Z546,Z546⟩,⟨(R u124 Z1435 124),Z5570,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6862 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3425⟩,⟨⟨(R u32 Z777 32),Z4677,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1763 u106 106),(R Z5807 u43 43),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2721 53),(R Z7148 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3986 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1114 86),(R Z4881 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2022 103),(R Z6254 u30 30),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2914 57),Z7492,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4280 u43 43),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5374 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2275,(R (R Z6690 u46 46) u111 111),Z2275,Z2275⟩,⟨(R Z3207 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4569 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1499,(R Z5676 u43 43),Z1499,Z1499⟩,⟨Z2582,(R (R Z6945 u64 64) u128 128),Z2582,Z2582⟩,Z3475⟩,⟨⟨(R Z885 u22 22),Z4713,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1828 4),Z5831,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,(R Z4787 u78 78),Z956,Z956⟩,⟨(R u53 Z1881 53),Z5954,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7352 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4022 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,Z5207,Z1146,Z1146⟩,⟨(R u103 Z2061 103),Z6354,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7666 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4388 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,Z5411,Z1336,Z1336⟩,⟨Z2377,(R Z6769 u30 30),Z2377,Z2377⟩,Z3327⟩,⟨⟨Z653,(R Z4608 u43 43),Z653,Z653⟩,⟨(R u32 Z1612 32),(R Z5766 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2658,(R (R Z7052 u64 64) u128 128),Z2658,Z2658⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z4821 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),(R (R Z6028 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7424 u30 30),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4046 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1178,(R Z5276 u106 106),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R Z6480 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3093 124),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4418,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5552 u43 43),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2472,(R (R Z6828 u64 64) u128 128),Z2472,Z2472⟩,Z3376⟩,⟨⟨(R u79 Z745 79),Z4652,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1700 65),(R Z5791 u43 43),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2698,(R Z7108 u30 30),Z2698,Z2698⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R (R Z6166 u64 64) u128 128),Z1971,Z1971⟩,⟨Z2891,(R (R Z7460 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4234,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R Z1233 u96 96),Z5306,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2239 u123 123),Z6602,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7770,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4510,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1469 u30 30),Z5579,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6878 u46 46) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3441⟩,⟨⟨(R u79 Z793 79),Z4690,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1789 u43 43),(R Z5813 u43 43),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2726 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3996 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),(R Z4885 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6294,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u57 Z2920 57),Z7514,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4291,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,(R Z5382 u43 43),Z1288,Z1288⟩,⟨(R u124 Z2287 124),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3228,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3228,Z3228⟩⟩,⟨⟨(R u68 Z592 68),(R Z4581 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1544 86),Z5685,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2602,(R (R Z6981 u64 64) u128 128),Z2602,Z2602⟩,Z3503⟩,⟨⟨Z899,Z4729,Z899,Z899⟩,⟨(R u4 Z1836 4),Z5838,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z4792 u78 78),Z970,Z970⟩,⟨(R u117 Z1903 117),Z5970,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4027 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1153,Z5227,Z1153,Z1153⟩,⟨(R u103 Z2066 103),(R (R Z6398 u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2953 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4394,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),(R Z5523 u43 43),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6781,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3337⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4618 u43 43),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5770 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z7067 u64 64) u128 128),Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1950 u46 46),Z6078,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7430 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u86 Z257 86),Z4198,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1182,(R Z5280 u43 43),Z1182,Z1182⟩,⟨Z2151,(R Z6520 u46 46),Z2151,Z2151⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R Z4478 u43 43),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R u32 Z1405 32),(R Z5557 u43 43),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6840 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3386⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4660,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1723,(R Z5796 u43 43),Z1723,Z1723⟩,⟨(R u124 Z2703 124),(R Z7128 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3954,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4871 u43 43) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z6186,Z1975,Z1975⟩,⟨Z2901,Z7472,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z340 4),Z4250,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),(R Z5331 u43 43),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2253,Z6646,Z2253,Z2253⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4555 u43 43) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R (R Z5663 u43 43) u106 106),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6887,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3454⟩,⟨⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1802 103),Z5819,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2732 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4004 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1122 86),(R Z4890 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2042,Z6314,Z2042,Z2042⟩,⟨(R u57 Z2928 57),Z7534,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4305,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1310 u30 30),(R Z5388 u43 43),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2316 u46 46),Z6719,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,(R Z4588 u106 106),Z618,Z618⟩,⟨(R u32 Z1557 32),Z5697,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2611,(R Z7012 u46 46),Z2611,Z2611⟩,Z3540⟩,⟨⟨Z914,(R Z4770 u78 78),Z914,Z914⟩,⟨(R u68 Z1851 68),Z5843,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4797 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5990 u30 30),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2807 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4031 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z5231,Z1160,Z1160⟩,⟨Z2072,(R (R Z6446 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7693 u30 30) u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z459,Z4402,Z459,Z459⟩,⟨(R u91 Z1373 91),(R (R Z5542 u43 43) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6792 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3352⟩,⟨⟨(R u79 Z732 79),Z4632,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5778 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2672,Z7074,Z2672,Z2672⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4845 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z6110,Z1957,Z1957⟩,⟨Z2859,(R (R Z7443 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z281,(R Z4218 u43 43),Z281,Z281⟩,⟨(R u32 Z1202 32),Z5288,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2160,(R (R Z6554 u30 30) u46 46),Z2160,Z2160⟩,⟨Z3105,(R (R Z7755 u30 30) u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4489,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1423 91),Z5562,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2498,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2498,Z2498⟩,Z3415⟩,⟨⟨Z758,Z4671,Z758,Z758⟩,⟨Z1750,(R Z5801 u43 43),Z1750,Z1750⟩,⟨(R u124 Z2707 124),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3982 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1107 86),(R Z4876 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2009 103),(R (R Z6230 u64 64) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2908,(R (R Z7483 u46 46) u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2267 u43 43) u60 60),(R (R Z6672 u64 64) u128 128),(R (R Z2267 u43 43) u60 60),(R (R Z2267 u43 43) u60 60)⟩,⟨Z3203,(R (R Z7807 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z577 68),(R Z4562 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R Z5672 u43 43),Z1487,Z1487⟩,⟨Z2576,(R (R Z6916 u64 64) u128 128),Z2576,Z2576⟩,Z3469⟩,⟨⟨Z859,Z4704,Z859,Z859⟩,⟨Z1818,Z5826,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4012 u78 78) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1126 86),(R Z4896 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2050,Z6330,Z2050,Z2050⟩,⟨(R u121 Z2933 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4373,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1315,Z5395,Z1315,Z1315⟩,⟨Z2328,Z6736,Z2328,Z2328⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z625 u15 15),(R Z4596 u43 43),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R Z5754 u43 43) u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2623,(R (R Z7030 u64 64) u128 128),Z2623,Z2623⟩,Z3568⟩,⟨⟨(R Z938 u27 27),(R Z4776 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1859 68),Z5849,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z7295,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R Z4782 u78 78),Z950,Z950⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u117 Z2780 117),(R Z7339 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4018 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,Z5194,Z1135,Z1135⟩,⟨(R u103 Z2058 103),(R (R Z6346 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2942 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4385 u43 43),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5402,Z1328,Z1328⟩,⟨Z2346,(R (R Z6747 u64 64) u128 128),Z2346,Z2346⟩,Z3319⟩,⟨⟨(R u79 Z641 79),(R Z4602 u43 43),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u91 Z1597 91),(R Z5762 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,Z7042,Z2645,Z2645⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4818 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1925,(R Z6018 u111 111),Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4042 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R Z5269 u106 106),Z1165,Z1165⟩,⟨(R u57 Z2089 57),Z6470,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2981 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4413,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1384 91),(R Z5547 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2459,Z6821,Z2459,Z2459⟩,Z3372⟩,⟨⟨(R u79 Z739 79),Z4646,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1689 65),(R Z5788 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,Z7087,Z2693,Z2693⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4862 u78 78) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1965,(R Z6158 u111 111),Z1965,Z1965⟩,⟨(R Z2883 u64 64),(R (R (R Z7452 u30 30) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4226,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1215,Z5298,Z1215,Z1215⟩,⟨Z2224,Z6594,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4505,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),Z5571,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2506 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3427⟩,⟨⟨(R u32 Z778 32),Z4678,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1764 u106 106),(R Z5809 u43 43),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2722 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3988 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1115 86),(R Z4882 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6278 u46 46),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u57 Z2916 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4281,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5375 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u124 Z2276 124),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3208 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4570 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 Z1531 86),(R Z5678 u43 43),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2584,(R (R Z6958 u64 64) u128 128),Z2584,Z2584⟩,Z3488⟩,⟨⟨(R Z887 u22 22),Z4714,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1831 4),Z5833,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),(R Z7249 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R (R Z4789 u78 78) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1888 53),Z5958,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),(R Z7354 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z175,(R Z4023 u78 78),Z175,Z175⟩,⟨Z1150,Z5223,Z1150,Z1150⟩,⟨(R u103 Z2062 103),Z6370,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2946,Z7671,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4389,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5413,Z1337,Z1337⟩,⟨Z2382,(R Z6775 u46 46),Z2382,Z2382⟩,Z3331⟩,⟨⟨Z654,(R Z4613 u43 43),Z654,Z654⟩,⟨(R u32 Z1614 32),(R Z5767 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2660 u123 123),Z7056,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4822 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1946 u46 46),Z6034,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2836 117),Z7426,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z250,(R Z4047 u78 78),Z250,Z250⟩,⟨Z1179,(R Z5277 u43 43),Z1179,Z1179⟩,⟨(R u121 Z2126 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3094 124),(R Z7733 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z493,Z4420,Z493,Z493⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5553 u43 43),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6829 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3382⟩,⟨⟨(R u79 Z748 79),Z4653,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1703 65),(R Z5792 u43 43),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,(R Z7114 u46 46),Z2699,Z2699⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4868 u43 43) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,(R (R Z6168 u64 64) u128 128),Z1972,Z1972⟩,⟨Z2892,Z7461,Z2892,Z2892⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨Z1235,Z5308,Z1235,Z1235⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z6626 u64 64) u128 128),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3158,Z7771,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z557 4),Z4512,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1470 u30 30),Z5580,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3445⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4692,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1790 u39 39) u43 43),(R Z5816 u43 43),(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,⟨(R u53 Z2728 53),(R (R Z7167 u46 46) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4001 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1119 86),(R Z4887 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6298,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u57 Z2921 57),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4293,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1290,(R Z5383 u43 43),Z1290,Z1290⟩,⟨(R Z2290 u106 106),(R (R Z6710 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3230,(R (R Z7842 u64 64) u128 128),Z3230,Z3230⟩⟩,⟨⟨Z595,(R Z4582 u106 106),Z595,Z595⟩,⟨(R (R Z1549 u78 78) u96 96),Z5688,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2607,(R (R Z6991 u64 64) u128 128),Z2607,Z2607⟩,Z3505⟩,⟨⟨(R u86 Z901 86),Z4730,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1837 4),Z5839,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z7268 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4793 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z5974,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7382 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4028 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1154,Z5228,Z1154,Z1154⟩,⟨Z2067,(R (R Z6400 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u57 Z2954 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,Z4396,Z436,Z436⟩,⟨(R u91 Z1369 91),Z5525,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6783 u30 30),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3339⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4619 u43 43),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5772 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2667,Z7070,Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z4840 u43 43) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,(R (R Z6098 u64 64) u128 128),Z1951,Z1951⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7433 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4206,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1189,(R Z5281 u43 43),Z1189,Z1189⟩,⟨(R Z2157 u46 46),(R (R Z6530 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z7744 u30 30) u46 46),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R Z4480 u43 43),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨(R u32 Z1406 32),(R Z5558 u43 43),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2491,(R Z6842 u30 30),Z2491,Z2491⟩,Z3390⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4666,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1729,(R Z5797 u43 43),Z1729,Z1729⟩,⟨Z2704,(R Z7129 u30 30),Z2704,Z2704⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3966,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1103 86),(R (R Z4872 u43 43) u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1976,Z6206,Z1976,Z1976⟩,⟨Z2904,(R (R Z7473 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z341 4),Z4252,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),Z5333,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2255,(R (R Z6650 u64 64) u128 128),Z2255,Z2255⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7796 u64 64) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4557 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,(R Z5664 u106 106),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6893,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3455⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1803 103),Z5821,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2735 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4009 u78 78) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1123 86),(R Z4892 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2044,Z6319,Z2044,Z2044⟩,⟨(R u57 Z2929 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4306,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1311 u30 30),(R Z5389 u43 43),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2318 u46 46),Z6725,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z619,(R Z4590 u43 43),Z619,Z619⟩,⟨(R u32 Z1562 32),Z5698,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2613,(R (R Z7015 u64 64) u128 128),Z2613,Z2613⟩,Z3547⟩,⟨⟨Z917,(R Z4772 u78 78),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5845,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4798 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5994,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2808 53),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4032 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,Z5233,Z1161,Z1161⟩,⟨Z2073,(R (R Z6448 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z461,Z4404,Z461,Z461⟩,⟨(R u91 Z1375 91),(R Z5543 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2404,Z6797,Z2404,Z2404⟩,Z3353⟩,⟨⟨(R u79 Z733 79),Z4634,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1659,(R Z5779 u106 106),Z1659,Z1659⟩,⟨Z2673,Z7077,Z2673,Z2673⟩,Z3618⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4848 u78 78),Z1023,Z1023⟩,⟨Z1959,Z6122,Z1959,Z1959⟩,⟨Z2865,(R Z7444 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4219 u43 43),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R Z1205 u22 22),Z5290,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2161 u46 46),(R (R Z6556 u30 30) u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4490,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5566,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6848,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3417⟩,⟨⟨(R u32 Z770 32),Z4673,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1760 u106 106),(R Z5802 u43 43),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2709 124),Z7137,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3983 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1108 86),(R Z4877 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2010 103),(R (R Z6232 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2909 u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4273 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5354 u43 43),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u60 60),(R Z6674 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3204,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z580 68),(R Z4565 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R Z5673 u43 43),Z1495,Z1495⟩,⟨Z2579,(R (R Z6931 u64 64) u128 128),Z2579,Z2579⟩,Z3470⟩,⟨⟨Z864,Z4705,Z864,Z864⟩,⟨(R u4 Z1822 4),Z5827,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4013 u43 43) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1127 86),(R Z4897 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2052 u39 39),(R Z6334 u46 46),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2934 121),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨Z2330,(R Z6738 u30 30),Z2330,Z2330⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R u79 Z637 79),(R Z4597 u43 43),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1592 91),(R (R Z5756 u43 43) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2634,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2634,Z2634⟩,Z3569⟩,⟨⟨(R Z941 u27 27),(R Z4777 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1860 68),Z5852,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z7297 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z952 91),(R Z4783 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1877 53),Z5868,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2781 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4020 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,(R Z5199 u43 43),Z1137,Z1137⟩,⟨(R u103 Z2059 103),(R (R Z6348 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2943 121),Z7660,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4386 u43 43),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,Z5407,Z1330,Z1330⟩,⟨(R Z2347 u111 111),(R (R Z6763 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3321⟩,⟨⟨Z645,(R Z4604 u43 43),Z645,Z645⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5763 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2646,(R Z7043 u30 30),Z2646,Z2646⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z4819 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R u117 Z2833 117),(R Z7413 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,(R Z4044 u78 78),Z225,Z225⟩,⟨Z1176,(R Z5270 u106 106),Z1176,Z1176⟩,⟨(R u121 Z2121 121),Z6474,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),(R (R Z7722 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4414,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5550 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2461,Z6822,Z2461,Z2461⟩,Z3373⟩,⟨⟨(R u79 Z742 79),Z4648,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1692 65),(R Z5789 u43 43),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),(R (R Z7094 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4863 u78 78) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨(R Z2884 u64 64),Z7453,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z321 79),Z4230,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u86 Z1221 86),Z5303,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6598 u64 64) u128 128),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4506,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5575,Z1447,Z1447⟩,⟨Z2507,(R (R Z6873 u64 64) u128 128),Z2507,Z2507⟩,Z3428⟩,⟨⟨(R Z780 u15 15),Z4685,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1765,(R Z5810 u43 43),Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3993 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1116 86),(R Z4883 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6290 u64 64) u128 128),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u57 Z2917 57),Z7504,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4286,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z5378 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2278 124),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3209,(R (R Z7836 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z589 68),(R Z4573 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1533,(R Z5679 u43 43),Z1533,Z1533⟩,⟨Z2585,(R (R Z6970 u64 64) u128 128),Z2585,Z2585⟩,Z3489⟩,⟨⟨(R u86 Z895 86),Z4718,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),Z5834,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R (R Z7253 u30 30) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R (R Z4790 u43 43) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1891 53),Z5962,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2785 117),(R Z7357 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4024 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R Z5225 u106 106),Z1151,Z1151⟩,⟨(R u103 Z2064 103),Z6374,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2951 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4390,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z5414,Z1338,Z1338⟩,⟨Z2388,(R (R Z6778 u64 64) u128 128),Z2388,Z2388⟩,Z3333⟩,⟨⟨Z657,(R Z4614 u43 43),Z657,Z657⟩,⟨(R u32 Z1623 32),(R Z5768 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2661 u123 123),(R Z7058 u30 30),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z4824 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),Z6042,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2843 117),Z7427,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4048 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1180,(R Z5278 u43 43),Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3098 124),(R Z7735 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4473 u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5554 u43 43),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3384⟩,⟨⟨(R u79 Z752 79),Z4654,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1706,(R Z5794 u43 43),Z1706,Z1706⟩,⟨(R u124 Z2700 124),(R (R Z7117 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4869 u43 43) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6174,Z1973,Z1973⟩,⟨Z2895,Z7466,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z335 4),Z4245,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5309,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z6628 u64 64) u128 128),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4553 u43 43) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1471 u30 30),Z5582,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3446⟩,⟨⟨Z811,Z4693,Z811,Z811⟩,⟨(R u103 Z1796 103),Z5817,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2729 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4002 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),(R Z4888 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6302,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u57 Z2922 57),Z7531,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4294,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1296,(R Z5385 u43 43),Z1296,Z1296⟩,⟨Z2295,(R (R Z6712 u64 64) u128 128),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,(R Z4584 u106 106),Z599,Z599⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨Z2608,(R (R Z6997 u30 30) u46 46),Z2608,Z2608⟩,Z3536⟩,⟨⟨(R u86 Z903 86),Z4732,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1838 4),Z5841,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z4794 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5978,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7387 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4029 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1157,Z5229,Z1157,Z1157⟩,⟨Z2070,Z6418,Z2070,Z2070⟩,⟨(R u57 Z2955 57),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,Z4397,Z440,Z440⟩,⟨(R u91 Z1370 91),Z5526,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2398 u78 78),Z6787,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3341⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4620 u43 43),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5773 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2669,Z7071,Z2669,Z2669⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z4841 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1952,(R (R Z6100 u64 64) u128 128),Z1952,Z1952⟩,⟨(R u117 Z2847 117),(R Z7434 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4213 u106 106),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u32 Z1191 32),(R Z5283 u43 43),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2158 u46 46),(R (R Z6532 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z523,Z4481,Z523,Z523⟩,⟨(R (R Z1418 u27 27) u60 60),Z5559,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2493,(R Z6843 u30 30),Z2493,Z2493⟩,Z3412⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4668,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1734,(R Z5798 u43 43),Z1734,Z1734⟩,⟨Z2705,(R Z7132 u30 30),Z2705,Z2705⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3967,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1104 86),(R (R Z4874 u43 43) u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2004 103),(R Z6218 u46 46),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2906 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4257,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),Z5335,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2264 u43 43),(R (R Z6652 u64 64) u128 128),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7799 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4559 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z5665 u106 106),Z1479,Z1479⟩,⟨Z2560,(R (R Z6900 u64 64) u128 128),Z2560,Z2560⟩,Z3456⟩,⟨⟨(R u65 Z845 65),Z4701,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1808 103),Z5822,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2736 53),Z7191,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4010 u78 78) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1124 86),(R Z4893 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2046,Z6322,Z2046,Z2046⟩,⟨(R u121 Z2931 121),(R (R Z7545 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨(R Z1313 u30 30),Z5390,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2319 u46 46),(R (R Z6730 u64 64) u128 128),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3237⟩,⟨⟨(R Z620 u15 15),(R Z4592 u43 43),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1568,Z5704,Z1568,Z1568⟩,⟨Z2618,(R (R Z7021 u64 64) u128 128),Z2618,Z2618⟩,Z3563⟩,⟨⟨Z924,(R (R Z4774 u78 78) u106 106),Z924,Z924⟩,⟨(R u68 Z1854 68),Z5846,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2753,Z2753⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4814 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4034 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,Z5234,Z1162,Z1162⟩,⟨Z2076,Z6450,Z2076,Z2076⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7697,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z462,Z4405,Z462,Z462⟩,⟨(R u91 Z1378 91),(R Z5544 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R Z6805 u64 64) u128 128),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z3355⟩,⟨⟨(R u79 Z734 79),Z4641,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u1 Z1663 1),(R Z5781 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z7078 u46 46),Z2678,Z2678⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4859 u43 43) u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R Z6130 u30 30),Z1961,Z1961⟩,⟨Z2878,(R Z7445 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R Z304 u39 39),(R Z4220 u43 43),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u86 Z1209 86),Z5291,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2162 u46 46),(R Z6562 u30 30),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7759 u30 30) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4493,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5567,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3422⟩,⟨⟨(R u32 Z772 32),Z4674,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1761,(R Z5805 u43 43),Z1761,Z1761⟩,⟨(R u124 Z2710 124),(R Z7141 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3984 u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1110 86),(R Z4878 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2013 103),Z6234,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2910 u128 128),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4274 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z5356,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2273,(R (R Z6686 u64 64) u128 128),Z2273,Z2273⟩,⟨(R Z3205 u128 128),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4566 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R Z5674 u43 43),Z1496,Z1496⟩,⟨Z2580,Z6934,Z2580,Z2580⟩,Z3471⟩,⟨⟨Z873,Z4706,Z873,Z873⟩,⟨(R u4 Z1825 4),Z5828,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4015 u43 43) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1128 86),(R Z4899 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2053 u39 39),(R Z6336 u46 46),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2939 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4376,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1319,Z5398,Z1319,Z1319⟩,⟨(R Z2342 u111 111),Z6740,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u79 Z638 79),(R Z4598 u43 43),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1593 79),(R (R Z5757 u43 43) u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2635,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2635,Z2635⟩,Z3570⟩,⟨⟨(R u91 Z945 91),(R Z4778 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1862 68),Z5859,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z7303 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z954 91),(R Z4785 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1879 53),Z5871,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R Z7343 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4021 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1143,Z5204,Z1143,Z1143⟩,⟨(R u103 Z2060 103),Z6350,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2944 121),Z7665,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4387 u43 43),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,Z5408,Z1331,Z1331⟩,⟨Z2376,Z6767,Z2376,Z2376⟩,Z3322⟩,⟨⟨(R Z650 u78 78),(R Z4606 u43 43),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1611 32),(R Z5764 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2649,Z7048,Z2649,Z2649⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z4820 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R (R Z6026 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,(R Z4045 u78 78),Z228,Z228⟩,⟨Z1177,(R Z5273 u106 106),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R Z6478 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3092 124),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4416,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5551 u43 43),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2463,Z6823,Z2463,Z2463⟩,Z3375⟩,⟨⟨(R u79 Z743 79),Z4650,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1694 65),(R Z5790 u43 43),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2697 124),(R Z7097 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4864 u78 78) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1970,(R (R Z6165 u64 64) u128 128),Z1970,Z1970⟩,⟨(R Z2885 u64 64),(R Z7457 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4233,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u86 Z1224 86),Z5305,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6600 u64 64) u128 128),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4508,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1464,Z5577,Z1464,Z1464⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨(R u79 Z791 79),Z4686,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z5812 u43 43),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u53 Z2725 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3994 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1117 86),(R Z4884 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2026 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2918 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R Z5381 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2285 124),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3211,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),(R Z4574 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u86 Z1535 86),Z5682,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2601,Z6976,Z2601,Z2601⟩,Z3501⟩,⟨⟨(R u86 Z897 86),Z4720,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z5837,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R Z4791 u78 78),Z966,Z966⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5966,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7358 u30 30) u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4026 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1152,(R Z5226 u43 43),Z1152,Z1152⟩,⟨(R u103 Z2065 103),Z6394,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2952 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4392,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R Z5522 u106 106),Z1339,Z1339⟩,⟨(R Z2395 u106 106),Z6779,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3335⟩,⟨⟨Z663,(R Z4616 u43 43),Z663,Z663⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5769 u106 106),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R Z2665 u123 123),(R Z7064 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4825 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),Z6054,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7428,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4190,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1181,(R Z5279 u43 43),Z1181,Z1181⟩,⟨(R Z2131 u106 106),(R (R Z6492 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z7739 u30 30),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z4474 u106 106),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1394,(R Z5555 u43 43),Z1394,Z1394⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6839 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3385⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4658,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1712,(R Z5795 u43 43),Z1712,Z1712⟩,⟨(R u124 Z2701 124),(R (R Z7127 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3911,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4870 u43 43) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6182,Z1974,Z1974⟩,⟨Z2897,(R (R Z7467 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z339 4),Z4246,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z5312,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,(R Z6638 u46 46),Z2242,Z2242⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4554 u43 43) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1472 u30 30),Z5583,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6883 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3451⟩,⟨⟨(R u1 Z814 1),Z4694,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1797 103),Z5818,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2731 53),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4003 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),(R Z4889 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2030,(R Z6310 u30 30),Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z7533,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4298,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5386 u43 43),Z1302,Z1302⟩,⟨Z2308,Z6716,Z2308,Z2308⟩,⟨(R Z3233 u64 64),(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z609,(R Z4586 u106 106),Z609,Z609⟩,⟨(R u32 Z1555 32),Z5693,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2609,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2609,Z2609⟩,Z3538⟩,⟨⟨(R u86 Z908 86),(R Z4768 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),Z5842,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4795 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5982,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2806,(R (R Z7392 u46 46) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),(R Z4030 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,Z5230,Z1158,Z1158⟩,⟨Z2071,Z6442,Z2071,Z2071⟩,⟨(R u57 Z2956 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z453,Z4398,Z453,Z453⟩,⟨(R u91 Z1372 91),Z5527,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6789 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3351⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4629,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5774 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2670,(R Z7072 u30 30),Z2670,Z2670⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u68 Z1015 68),(R Z4842 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z6106,Z1954,Z1954⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7436,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4214 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1200 32),(R Z5284 u43 43),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2159 u46 46),(R Z6546 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R (R Z7753 u30 30) u64 64) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4486,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1422 91),Z5561,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2495,(R (R Z6844 u30 30) u46 46),Z2495,Z2495⟩,Z3413⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4670,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1735,(R Z5800 u43 43),Z1735,Z1735⟩,⟨(R u124 Z2706 124),(R (R Z7133 u30 30) u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3981 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),(R (R Z4875 u43 43) u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2007 103),Z6226,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2907 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5336,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2266 u43 43) u60 60),(R (R Z6670 u64 64) u128 128),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7802 u64 64) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4560 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R Z5671 u106 106),Z1481,Z1481⟩,⟨Z2573,(R Z6907 u30 30),Z2573,Z2573⟩,Z3458⟩,⟨⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,⟨(R u117 Z2737 117),Z7197,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4011 u78 78) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1125 86),(R Z4894 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2047,Z6326,Z2047,Z2047⟩,⟨(R u121 Z2932 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,Z4312,Z387,Z387⟩,⟨(R Z1314 u30 30),Z5393,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2320 u46 46),Z6733,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z621 u15 15),(R Z4594 u43 43),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 Z1590 91),(R (R Z5753 u43 43) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2622,(R (R Z7026 u64 64) u128 128),Z2622,Z2622⟩,Z3566⟩,⟨⟨Z930,(R (R Z4775 u43 43) u78 78),Z930,Z930⟩,⟨(R u68 Z1857 68),Z5848,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z4816 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z6006,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z7402,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4036 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R Z5249 u43 43),Z1163,Z1163⟩,⟨Z2082,Z6462,Z2082,Z2082⟩,⟨(R u121 Z2977 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z464,Z4406,Z464,Z464⟩,⟨(R u91 Z1379 91),(R Z5545 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),(R Z6808 u30 30),(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,Z3357⟩,⟨⟨(R u79 Z736 79),Z4642,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1677 1),(R Z5784 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2691 u60 60),(R (R Z7081 u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4860 u78 78) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,Z6134,Z1963,Z1963⟩,⟨(R Z2880 u64 64),(R Z7448 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4222,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u86 Z1211 86),Z5294,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2217,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4494,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5568,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6859 u46 46),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3424⟩,⟨⟨(R u32 Z774 32),Z4676,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1762 u106 106),(R Z5806 u43 43),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2715,(R (R Z7144 u64 64) u128 128),Z2715,Z2715⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3985 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u86 Z1113 86),(R Z4879 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2016 103),Z6246,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2911 u128 128),(R (R Z7488 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4275 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5373 u43 43) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u124 Z2274 124),(R (R Z6688 u64 64) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3206 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4568 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,(R Z5675 u43 43),Z1498,Z1498⟩,⟨Z2581,Z6940,Z2581,Z2581⟩,Z3472⟩,⟨⟨Z879,Z4708,Z879,Z879⟩,⟨(R u4 Z1827 4),Z5830,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4016 u43 43) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R Z4900 u78 78),Z1129,Z1129⟩,⟨(R Z2055 u39 39),(R Z6338 u111 111),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2940 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4381 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z5399,Z1325,Z1325⟩,⟨(R Z2344 u111 111),(R Z6744 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3317⟩,⟨⟨(R u79 Z639 79),(R Z4600 u43 43),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),(R (R Z5760 u43 43) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2637,(R (R Z7036 u64 64) u128 128),Z2637,Z2637⟩,Z3581⟩,⟨⟨Z947,(R Z4779 u78 78),Z947,Z947⟩,⟨(R u68 Z1863 68),Z5862,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31856 ok31856)
