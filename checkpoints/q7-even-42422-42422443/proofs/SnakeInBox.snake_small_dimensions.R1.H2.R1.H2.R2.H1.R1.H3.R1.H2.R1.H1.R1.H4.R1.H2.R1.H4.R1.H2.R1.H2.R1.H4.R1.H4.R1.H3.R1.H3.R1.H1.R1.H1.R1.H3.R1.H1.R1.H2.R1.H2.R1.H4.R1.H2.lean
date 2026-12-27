import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s22667 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 918833285130780700) (lf 286725) (lf 286725)) (node (lf 8781505959783715651750) (lf 9298113888429124780108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 1044956072177893432) (lf 119311307530389) (lf 119311307530389)) (lf 3514795)) (node (node (lf 774698310208405636) (lf 783720896786710572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416614568) (lf 140749837197368) (lf 12416614568) (lf 12416614568)) (lf 1712289) (lf 3359055)) (node (node (lf 12416393367) (lf 7896044228741662457902) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 7674674278363839266836) (lf 69823216705591) (lf 69823216705591)) (lf 7584194637) (lf 3506557)) (node (node (lf 1035923583015338118) (lf 954875276826345526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 1044931881311469616) (lf 6107537483) (lf 6107537483)) (lf 2007221) (lf 8926216246))) (node (node (node (lf 7158066364012550996100) (lf 7516635164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318457376912) (lf 9298113889528636407886) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 1153049061244076102) (lf 48934106488855) (lf 48934106488855)) (lf 3522845)) (node (node (lf 5435957261) (lf 927836086473244716) (lf 5435957261) (lf 5435957261)) (node (lf 103916399583387) (lf 120957017620492) (lf 103916399583387) (lf 103916399583387)) (lf 129757942939812) (lf 3277145)) (node (node (lf 10403070090) (lf 1135002771931217966) (lf 10403070090) (lf 10403070090)) (node (lf 4228325425) (lf 972865490509299734) (lf 4228325425) (lf 4228325425)) (lf 7449927759) (lf 112159112134684)) (node (node (lf 15637749925) (lf 117655261069366) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 120960239009872) (lf 121509793800333) (lf 121509793800333)) (lf 7852597337) (lf 963882479369502796))) (node (node (node (lf 1630343) (lf 1035940071326973980) (lf 1630343) (lf 1630343)) (node (lf 31339638464533) (lf 1144030862041104468) (lf 31339638464533) (lf 31339638464533)) (lf 5973401685) (lf 3522861)) (node (node (lf 14161191059) (lf 918828888023990316) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860077) (lf 792721504877281294) (lf 68723570860077) (lf 68723570860077)) (lf 1108013067185733798) (lf 3391851)) (node (node (lf 157234323734550) (lf 837768492777685044) (lf 157234323734550) (lf 157234323734550)) (node (lf 13758931139) (lf 792721505682587674) (lf 13758931139) (lf 13758931139)) (lf 13577312605488510795824) (lf 810742499852582956)) (node (node (lf 11745452171) (lf 9298077849736501100602) (lf 11745452171) (lf 11745452171)) (node (lf 14027448463) (lf 1153040263003439142) (lf 14027448463) (lf 14027448463)) (lf 1711436586065756220) (lf 8926396506))) (node (node (node (lf 1646745) (lf 1144030862041055260) (lf 1646745) (lf 1646745)) (node (lf 9002857884217955877012) (lf 1144052852273938522) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16980353229) (lf 3359035)) (node (node (lf 954862087049461892) (lf 9372080991117006307372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138551150198964) (lf 140752253468686) (lf 138551150198964) (lf 138551150198964)) (lf 909387) (lf 3539315)) (node (node (lf 12148056227) (lf 98963563429940) (lf 12148056227) (lf 12148056227)) (node (lf 5973286983) (lf 1153030366593335322) (lf 5973286983) (lf 5973286983)) (lf 2023603) (lf 95666438012974)) (node (node (lf 6936768500368374268044) (lf 102262098313274) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 140752253747248) (lf 941365585509941392) (lf 941365585509941392)) (lf 1720444884832141374) (lf 1135001672419213340)))) (node (node (node (node (lf 1138821) (lf 98962086723612) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 963882477960216652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 1153030369009254462) (lf 134705007206597) (lf 134705007206597)) (lf 3211529)) (node (node (lf 1171471) (lf 7895990184446622285868) (lf 1171471) (lf 1171471)) (node (lf 101716906541208) (lf 140753058463843) (lf 101716906541208) (lf 101716906541208)) (lf 17248788689) (lf 3490127)) (node (node (lf 14563877013) (lf 9371783754641110941742) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 1153040261795479572) (lf 69823216672815) (lf 69823216672815)) (lf 7315497005) (lf 3408255)) (node (node (lf 3825541159) (lf 1135019264605519926) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 972878685319921720) (lf 13758980235) (lf 13758980235)) (lf 974951) (lf 7516635143))) (node (node (node (lf 565253) (lf 927843783054671900) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 113257214591054) (lf 3959857203) (lf 3959857203)) (node (lf 14564384979) (lf 1153049061915164752) (lf 14564384979) (lf 14564384979)) (lf 3473695)) (node (node (lf 11879456911) (lf 1035922479140749356) (lf 11879456911) (lf 11879456911)) (node (lf 9224227824150620029082) (lf 1153018271025725452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731273252903) (lf 3440987)) (node (node (lf 102264984453258) (lf 837768490630168628) (lf 102264984453258) (lf 102264984453258)) (node (lf 175926021685304) (lf 6789149499130388987926) (lf 175926021685304) (lf 175926021685304)) (lf 7449731119) (lf 8926216220)) (node (node (lf 8560118009301034123428) (lf 138546787336246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 17181671584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1693418338862694456) (lf 1144026464464650316))) (node (node (node (lf 1187975) (lf 954876376337989660) (lf 1187975) (lf 1187975)) (node (lf 101716973740181) (lf 9372081013107238862932) (lf 101716973740181) (lf 101716973740181)) (lf 5973385241) (lf 3522863)) (node (node (lf 12013756563) (lf 7896134299634698403884) (lf 12013756563) (lf 12013756563)) (node (lf 8389107765) (lf 936836692953399310) (lf 8389107765) (lf 8389107765)) (lf 62129454243913) (lf 3285391)) (node (node (lf 10805772432) (lf 7822338320538517733428) (lf 10805772432) (lf 10805772432)) (node (lf 7822338331541218279556) (lf 936836693758705690) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974947) (lf 963864887183458348)) (node (node (lf 90671650296583557193433100) (lf 927843783860142138) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893165199) (lf 7674674293757002055728) (lf 13893165199) (lf 13893165199)) (lf 141304224653501) (lf 1144052852743716988))) (node (node (node (lf 10403029131) (lf 1135024762163740700) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 140754333843470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2089175) (lf 3506491)) (node (node (lf 84023517546404981246148614) (lf 810743597954924590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 720660612706942996) (lf 4228341815) (lf 4228341815)) (lf 1007659) (lf 3424633)) (node (node (lf 6641602578041397330052) (lf 9371981916323250487348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 1153049058291286042) (lf 7047028805) (lf 7047028805)) (lf 1126035163149123762) (lf 837768495663366196)) (node (node (lf 8707709976289488437388) (lf 1135009369001164858) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 7674692312553558081592) (lf 6107586627) (lf 6107586627)) (lf 141304358953151) (lf 837765192095219740)))) (node (node (node (node (lf 1138823) (lf 1144013269854748700) (lf 1138823) (lf 1138823)) (node (lf 7583703087) (lf 1135019264605634636) (lf 7583703087) (lf 7583703087)) (node (lf 8117540287063797563540) (lf 7969930296323065118788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195157)) (node (node (lf 783705509597364358) (lf 810742494550982700) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178124558541550665754) (lf 720658413146783756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1153042465383121056) (lf 3359063)) (node (node (lf 1269787) (lf 7896134300734210031662) (lf 1269787) (lf 1269787)) (node (lf 12819316910) (lf 7010456384819777716246) (lf 12819316910) (lf 12819316910)) (lf 16980484301) (lf 3539327)) (node (node (lf 3825606697) (lf 113257214492726) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 120958896832572) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 139646903238710))) (node (node (node (lf 1613957) (lf 1035930175722176540) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 9372081009808703979598) (lf 12148170915) (lf 12148170915)) (lf 14430134471) (lf 3195173)) (node (node (lf 14026940557) (lf 7527109346167288709164) (lf 14026940557) (lf 14026940557)) (node (lf 1548349) (lf 1153040261258608652) (lf 1548349) (lf 1548349)) (lf 135805726957799) (lf 3318163)) (node (node (lf 33537050976269) (lf 98962086740020) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 7010591492808599076886) (lf 13356277955) (lf 13356277955)) (lf 17114718415) (lf 7516422151)) (node (node (lf 3959808043) (lf 138546787516470) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 8560081975002093977638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007707) (lf 963886877416013908))) (node (node (node (lf 1187973) (lf 113257214492700) (lf 1187973) (lf 1187973)) (node (lf 103916265447589) (lf 1035945569556414550) (lf 103916265447589) (lf 103916265447589)) (lf 977398781112287384) (lf 3473717)) (node (node (lf 46732801187861) (lf 9371900847131911159852) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810925) (lf 1153012773601722382) (lf 68723570810925) (lf 68723570810925)) (lf 15638257865) (lf 3457393)) (node (node (lf 12013838499) (lf 7822347327737772490804) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1153018271965249562) (lf 56630687948871) (lf 56630687948871)) (lf 811059) (lf 95666437537838)) (node (node (lf 90673421238059478307602444) (lf 954865381624414266) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843434573) (lf 990895283926171696) (lf 62127843434573) (lf 62127843434573)) (lf 9445872513900345131228) (lf 837764092583575580))) (node (node (node (lf 11476787339) (lf 138546787336220) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 138001327063100) (lf 1515577) (lf 1515577)) (lf 1810649) (lf 3440961)) (node (node (lf 117657878806662) (lf 95663551856686) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228309039) (lf 855771900063236116) (lf 4228309039) (lf 4228309039)) (lf 1941707) (lf 3539321)) (node (node (lf 56628540203047) (lf 918836583665713206) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 120957420437542) (lf 13490512069) (lf 13490512069)) (lf 958517) (lf 1135006071070359604)) (node (node (lf 91277957943850287122169894) (lf 7896134317226884448332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 1153025970560024632) (lf 14295916691) (lf 14295916691)) (lf 17114783935) (lf 963865983540641820)))) (node (node (node (node (lf 1597579) (lf 116553870131228) (lf 1597579) (lf 1597579)) (node (lf 797232803100295312) (lf 9372081008709192351820) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834291348) (lf 1153049061109858372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3375389)) (node (node (lf 927837190347636870) (lf 810742498443296812) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105016045559987) (lf 792721504743063564) (lf 105016045559987) (lf 105016045559987)) (lf 15637979301) (lf 3490135)) (node (node (lf 6107127827) (lf 963865983809404974) (lf 6107127827) (lf 6107127827)) (node (lf 17047216302) (lf 828750302433181718) (lf 17047216302) (lf 17047216302)) (lf 8523751535) (lf 8925921308)) (node (node (lf 12416524455) (lf 116555749425206) (lf 12416524455) (lf 12416524455)) (node (lf 12249124496039062568972) (lf 140750240350270) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7986667575) (lf 1135009369605242938))) (node (node (node (lf 581639) (lf 927853678659469340) (lf 581639) (lf 581639)) (node (lf 837768498751226002) (lf 9371909876321398472788) (lf 837768498751226002) (lf 837768498751226002)) (lf 16577650839) (lf 3375405)) (node (node (lf 1812127763) (lf 9297996777246626889772) (lf 1812127763) (lf 1812127763)) (node (lf 8389107771) (lf 720658413281001486) (lf 8389107771) (lf 8389107771)) (lf 135805189808295) (lf 3424615)) (node (node (lf 1812127759) (lf 7527109350565335220276) (lf 1812127759) (lf 1812127759)) (node (lf 14161633475) (lf 1153030366324899862) (lf 14161633475) (lf 14161633475)) (lf 62129856716849) (lf 138546786828295)) (node (node (lf 11611234467) (lf 7822338323837052616762) (lf 11611234467) (lf 11611234467)) (node (lf 12322920481182758551566) (lf 1153022670817132582) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2056379) (lf 1144030862511161428))) (node (node (node (lf 1253521) (lf 116554273030172) (lf 1253521) (lf 1253521)) (node (lf 6936804533563976614036) (lf 9372081014206750490710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12765696388194831515674) (lf 3424567)) (node (node (lf 117110136316053) (lf 1135001672419590188) (lf 117110136316053) (lf 117110136316053)) (node (lf 139100906021045) (lf 1153029266276384782) (lf 139100906021045) (lf 139100906021045)) (lf 893027) (lf 3359091)) (node (node (lf 88253503491431971867082756) (lf 963869282344288308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 7010609509406131847194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056437) (lf 954858787440328750)) (node (node (lf 103915728511141) (lf 963872580879171642) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448525) (lf 1153029268558086192) (lf 14027448525) (lf 14027448525)) (lf 9335178535360133824700) (lf 963864884028997660))) (node (node (node (lf 1155085) (lf 1144040757645852700) (lf 1155085) (lf 1155085)) (node (lf 466999) (lf 140754334122032) (lf 466999) (lf 466999)) (lf 1777873) (lf 3260741)) (node (node (lf 5972893717) (lf 1144009971319881774) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 7674638249566820237332) (lf 8523341871) (lf 8523341871)) (lf 1663147) (lf 3391869)) (node (node (lf 127005338427555) (lf 102260621656118) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 855780696961564720) (lf 15638012101) (lf 15638012101)) (lf 2072821) (lf 102263507337270)) (node (node (lf 105015105904783) (lf 7896161338824648720460) (lf 105015105904783) (lf 105015105904783)) (node (lf 46734814781461) (lf 990906279579484216) (lf 46734814781461) (lf 46734814781461)) (lf 17249059068) (lf 1135002771930857500))))) (node (node (node (node (node (lf 548871) (lf 927840484519739420) (lf 548871) (lf 548871)) (node (lf 8781442908838841073806) (lf 9371900864724097204300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330785989) (lf 140752253812792) (lf 121510330785989) (lf 121510330785989)) (lf 3547567)) (node (node (lf 918813498284261508) (lf 6862972516317008347180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416614552) (lf 140749837393976) (lf 12416614552) (lf 12416614552)) (lf 2105505) (lf 3408207)) (node (node (lf 14563877015) (lf 837765194242801710) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 990893083023835156) (lf 69823216705583) (lf 69823216705583)) (lf 7584194605) (lf 3539325)) (node (node (lf 1384489) (lf 963882476215304246) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 140749300826160) (lf 6107553867) (lf 6107553867)) (lf 16443416757) (lf 126452763508790))) (node (node (node (lf 106501) (lf 138546787041308) (lf 106501) (lf 106501)) (node (lf 97318323159184) (lf 9371900865823608832078) (lf 97318323159184) (lf 97318323159184)) (node (lf 12618104419557713788998) (lf 8560262142076933308496) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3359007)) (node (node (lf 5436219409) (lf 954857684640120876) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276699) (lf 140748226920460) (lf 105015911276699) (lf 105015911276699)) (lf 134155989450916) (lf 3293529)) (node (node (lf 12483518610) (lf 1035923579323858990) (lf 12483518610) (lf 12483518610)) (node (lf 4094107697) (lf 120957017702422) (lf 4094107697) (lf 4094107697)) (lf 7449927727) (lf 116557158711324)) (node (node (lf 12416589993) (lf 1135024762163740726) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 140751448309840) (lf 130305886822541) (lf 130305886822541)) (lf 7047159865) (lf 112159112249420))) (node (node (node (lf 204807) (lf 112157702848540) (lf 204807) (lf 204807)) (node (lf 33538661720085) (lf 9298194957620464107604) (lf 33538661720085) (lf 33538661720085)) (lf 48934106603545) (lf 3359023)) (node (node (lf 10403111059) (lf 918828889500385324) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860061) (lf 828750301896310798) (lf 68723570860061) (lf 68723570860061)) (lf 1108016365720617126) (lf 3457387)) (node (node (lf 157234323734542) (lf 837768494254080052) (lf 157234323734542) (lf 157234323734542)) (node (lf 14295802051) (lf 828750302701617178) (lf 14295802051) (lf 14295802051)) (lf 974965) (lf 94566925910060)) (node (node (lf 12550758563) (lf 9371864826031473524794) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 140752253665318) (lf 13893198023) (lf 13893198023)) (lf 1711436586065690684) (lf 138547391594586))) (node (node (node (lf 1646761) (lf 117653784674332) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424645268) (lf 1135033558256975974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 139103053717709) (lf 3391803)) (node (node (lf 954862087250813060) (lf 6862999539014284247086) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551150198956) (lf 1153049057485979662) (lf 138551150198956) (lf 138551150198956)) (lf 909355) (lf 3252619)) (node (node (lf 11611218085) (lf 1135006070466101300) (lf 11611218085) (lf 11611218085)) (node (lf 7047028807) (lf 1153035864151556122) (lf 7047028807) (lf 7047028807)) (lf 2056403) (lf 1135002772535476270)) (node (node (lf 8707709976289488486564) (lf 1135009369000984634) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1153049059767681072) (lf 5839167571) (lf 5839167571)) (lf 1720444884832075838) (lf 1144008871808172060)))) (node (node (node (node (lf 1204357) (lf 1035926877187244060) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 9298122895628379537484) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1153035866567475262) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 3154255887) (lf 783720899202629676) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 140754334580840) (lf 1531963) (lf 1531963)) (lf 14832771233) (lf 3244369)) (node (node (lf 12416458905) (lf 7822338317239982850094) (lf 12416458905) (lf 12416458905)) (node (lf 8523341879) (lf 140752253517844) (lf 8523341879) (lf 8523341879)) (lf 2072813) (lf 3441023)) (node (node (lf 7046766631) (lf 1144026463994478646) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 120958628397112) (lf 13893198019) (lf 13893198019)) (lf 974935) (lf 9060614198))) (node (node (node (lf 1155205) (lf 954865381221548060) (lf 1155205) (lf 1155205)) (node (lf 3959873587) (lf 1135020364117262414) (lf 3959873587) (lf 3959873587)) (node (lf 16577667287) (lf 140752254074968) (lf 16577667287) (lf 16577667287)) (lf 3490079)) (node (node (lf 14026940559) (lf 94565516623916) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150619963546) (lf 6936804511016068513804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108203214782563847118798918) (lf 3473755)) (node (node (lf 15944730714125) (lf 927840484519755828) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926021685296) (lf 1153012774138593302) (lf 175926021685296) (lf 175926021685296)) (lf 17114718439) (lf 6040027143)) (node (node (lf 1400875) (lf 139646433181750) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 140753058922600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1693417238545760312) (lf 954876379626373198))) (node (node (node (lf 1253511) (lf 963883575726948380) (lf 1253511) (lf 1253511)) (node (lf 103915996995749) (lf 117655261102166) (lf 103915996995749) (lf 103915996995749)) (lf 12691760790363645214744) (lf 3375413)) (node (node (lf 14161240211) (lf 927836088755142700) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 120957017636878) (lf 4094009373) (lf 4094009373)) (lf 7047274569) (lf 3375473)) (node (node (lf 2617548835) (lf 7896125296833490157620) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 972865490777735194) (lf 1630279) (lf 1630279)) (lf 974931) (lf 94566926385196)) (node (node (lf 90673421238059478307651620) (lf 927843785336537146) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714383) (lf 990893084902883376) (lf 16040714383) (lf 16040714383)) (lf 141304224522429) (lf 783720896249823260))) (node (node (node (lf 11476770955) (lf 1144031961552699420) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 828744801452490774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2089167) (lf 3522875)) (node (node (lf 83573018345606) (lf 837765192095285294) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228341807) (lf 792721505279934484) (lf 4228341807) (lf 4228341807)) (lf 614443) (lf 3449251)) (node (node (lf 1368103) (lf 1135006070466281524) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 828752502127525924) (lf 5973352521) (lf 5973352521)) (lf 2007157) (lf 954862085975212084)) (node (node (lf 1433647) (lf 1144016568390123578) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 990895284463042616) (lf 6107586579) (lf 6107586579)) (lf 17249067247) (lf 918829986595848220)))) (node (node (node (node (lf 1204359) (lf 102258474139676) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 1144026463994593356) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406036) (lf 8560226106682844512324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277077)) (node (node (lf 927820697673220230) (lf 7527082324569524437036) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 94905178124558541550600218) (lf 7969669056758351577100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 843875) (lf 3408215)) (node (node (lf 3959660571) (lf 927837188266770478) (lf 3959660571) (lf 3959660571)) (node (lf 139650796044462) (lf 7969687076654419230742) (lf 139650796044462) (lf 139650796044462)) (lf 16980484269) (lf 94567060045852)) (node (node (lf 7046832169) (lf 1135020364117164086) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 140750106132540) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 954865384510095418))) (node (node (node (lf 122887) (lf 102262098051100) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 963886874530332756) (lf 12148170899) (lf 12148170899)) (lf 14430134423) (lf 3162407)) (node (node (lf 11879587985) (lf 7822257251347178405932) (lf 11879587985) (lf 11879587985)) (node (lf 4094124085) (lf 140752253452300) (lf 4094124085) (lf 4094124085)) (lf 131407277777095) (lf 3514795)) (node (node (lf 1279055281468424212) (lf 98963563135028) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 13624713411) (lf 1153022669743390742) (lf 13624713411) (lf 13624713411)) (lf 17114718383) (lf 9060614172)) (node (node (lf 3959775267) (lf 139646433361974) (lf 3959775267) (lf 3959775267)) (node (lf 1695823) (lf 1153018272770555942) (lf 1695823) (lf 1695823)) (lf 1007675) (lf 116557158760532))) (node (node (node (lf 1253509) (lf 1135020364117164060) (lf 1253509) (lf 1253509)) (node (lf 103916265447573) (lf 9298194958719975735382) (lf 103916265447573) (lf 103916265447573)) (lf 1558312547387064394) (lf 3522869)) (node (node (lf 83418980732527781374738436) (lf 963864884297777196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570810909) (lf 1153018271159943182) (lf 68723570810909) (lf 68723570810909)) (lf 15638257833) (lf 3482023)) (node (node (lf 12013854883) (lf 927840486801653812) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 6936804518712649908250) (lf 127008023109831) (lf 127008023109831)) (lf 679987) (lf 837765197128482862)) (node (node (lf 97318390292645) (lf 954865383100809274) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523155985) (lf 7969849220534656024624) (lf 44535523155985) (lf 44535523155985)) (lf 9445872513900345131196) (lf 918828887084204060))) (node (node (node (lf 13624270987) (lf 139646433181724) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 16846127264) (lf 3825655861) (lf 3825655861)) (lf 1810641) (lf 3473729)) (node (node (lf 1677910037) (lf 1035923578652377134) (lf 1677910037) (lf 1677910037)) (node (lf 516151) (lf 972865490375082004) (lf 516151) (lf 516151)) (lf 1941675) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 927843783054671926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 140748629737510) (lf 14027399367) (lf 14027399367)) (lf 8389566549) (lf 1144013269854748677)) (node (node (lf 91277957943850287122169870) (lf 927853680941187148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 963886882651390098) (lf 990899682509619256) (lf 963886882651390098) (lf 963886882651390098)) (lf 17114718399) (lf 95663551791132)))) (node (node (node (node (lf 1335443) (lf 117653515976732) (lf 1335443) (lf 1335443)) (node (lf 97318457409704) (lf 7896161339924160348238) (lf 97318457409704) (lf 97318457409704)) (node (lf 1761367) (lf 1153035867104346182) (lf 1761367) (lf 1761367)) (lf 3440925)) (node (node (lf 1187857) (lf 9371756731943835041836) (lf 1187857) (lf 1187857)) (node (lf 105016045559979) (lf 828750301762093068) (lf 105016045559979) (lf 105016045559979)) (lf 15906414757) (lf 3539287)) (node (node (lf 6107127819) (lf 963865985285799982) (lf 6107127819) (lf 6107127819)) (node (lf 139650796044462) (lf 846764700942696470) (lf 139650796044462) (lf 139650796044462)) (lf 7584211023) (lf 9060139036)) (node (node (lf 15637749927) (lf 1135023662652096566) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 140750643003460) (lf 112713566560397) (lf 112713566560397)) (lf 17114783975) (lf 1144016568860000314))) (node (node (node (lf 1171591) (lf 954875276826345500) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 1035944469373599828) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 3391789)) (node (node (lf 10134659219) (lf 9371783753541599313964) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 1153003977508569102) (lf 33539064504349) (lf 33539064504349)) (lf 1108016365787996358) (lf 3457383)) (node (node (lf 4228079639) (lf 7600896326860307644468) (lf 4228079639) (lf 4228079639)) (node (lf 1613893) (lf 1153035863883120662) (lf 1613893) (lf 1613893)) (lf 62129454063665) (lf 138547525812252)) (node (node (lf 12550774955) (lf 7896125300132025040954) (lf 12550774955) (lf 12550774955)) (node (lf 12322920480632667160590) (lf 1153025969352065062) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2072701) (lf 117653784674309))) (node (node (node (lf 1384593) (lf 1035944469373550620) (lf 1384593) (lf 1384593)) (node (lf 9002857885867424759972) (lf 126451354222682) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12765696388194831515674) (lf 3473719)) (node (node (lf 810731505810817156) (lf 1144008871808548908) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021037) (lf 1153030365788028942) (lf 139100906021037) (lf 139100906021037)) (lf 893003) (lf 3391859)) (node (node (lf 10773096719422698307588) (lf 963869283820683316) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489772093574) (lf 990895282449776666) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2007251) (lf 963865986695086126)) (node (node (lf 103915728511117) (lf 963872582355566650) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 1153030368069730352) (lf 14027448521) (lf 14027448521)) (lf 2089087) (lf 94564040146972))) (node (node (node (lf 42334217805837) (lf 138546787516444) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655833) (lf 846777891659677752) (lf 3825655833) (lf 3825655833)) (lf 2105561) (lf 3375437)) (node (node (lf 5973155865) (lf 7527109347266800336942) (lf 5973155865) (lf 5973155865)) (node (lf 1040447) (lf 1153018271562596372) (lf 1040447) (lf 1040447)) (lf 1126030764565676202) (lf 3416479)) (node (node (lf 783718705347707014) (lf 102262098051126) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 936845490254381104) (lf 15638143177) (lf 15638143177)) (lf 16980549845) (lf 112159112134710)) (node (node (lf 105015105872015) (lf 954875277229064268) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 1153035866164822072) (lf 48933972254741) (lf 48933972254741)) (lf 3162371) (lf 1144009971319816220))))) (node (node (node (node (node (lf 286739) (lf 954862082686615580) (lf 286739) (lf 286739)) (node (lf 8781505959783715651726) (lf 963882476483821644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510599237829) (lf 1153049060304551992) (lf 121510599237829) (lf 121510599237829)) (lf 3383707)) (node (node (lf 918828891447050372) (lf 7527055302971760164908) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716906541208) (lf 140754334384208) (lf 101716906541208) (lf 101716906541208)) (lf 14832836817) (lf 3440975)) (node (node (lf 10805780629) (lf 837765195719196718) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1153022669609173012) (lf 8523341883) (lf 8523341883)) (lf 8389501005) (lf 3359103)) (node (node (lf 2751782949) (lf 112156226453558) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 846777895753318456) (lf 13893214411) (lf 13893214411)) (lf 2023543) (lf 7516635141))) (node (node (node (lf 172037) (lf 139646432886812) (lf 172037) (lf 172037)) (node (lf 1466419) (lf 963883577471844430) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 1153040265822011472) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3408159)) (node (node (lf 9731956877) (lf 963864884029079596) (lf 9731956877) (lf 9731956877)) (node (lf 105015911211163) (lf 6936768482219049484300) (lf 105015911211163) (lf 105015911211163)) (lf 134156257886372) (lf 3359067)) (node (node (lf 12483518602) (lf 9298194936729743179822) (lf 12483518602) (lf 12483518602)) (node (lf 1441185969646010416) (lf 140748227002390) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8523735119) (lf 117656670355484)) (node (node (lf 15637815465) (lf 126450683035702) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 120960775880792) (lf 130306960629901) (lf 130306960629901)) (lf 1693418338862825560) (lf 112159112429644))) (node (node (node (lf 598023) (lf 1135019264605519900) (lf 598023) (lf 598023)) (node (lf 93091568025198314593337380) (lf 1135023662652325972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5973401625) (lf 3408175)) (node (node (lf 12013723795) (lf 9298077842039919706156) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 846764700405825550) (lf 4094074925) (lf 4094074925)) (lf 1908841) (lf 3506539)) (node (node (lf 157234323701774) (lf 9297996781644673400884) (lf 157234323701774) (lf 157234323701774)) (node (lf 13758963909) (lf 846764701211131930) (lf 13758963909) (lf 13758963909)) (lf 958547) (lf 837764097616855084)) (node (node (lf 1417261) (lf 7822347331036307374138) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 1153049059096592422) (lf 13893197967) (lf 13893197967)) (lf 14020088513050675347516) (lf 138547391594608))) (node (node (node (lf 7379454317793767374980) (lf 1035945568885194780) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339772796967) (lf 1144052852273938544) (lf 31339772796967) (lf 31339772796967)) (lf 138553297895628) (lf 3440955)) (node (node (lf 5838675991) (lf 7822230230848925761582) (lf 5838675991) (lf 5838675991)) (node (lf 138551150149804) (lf 720658413683654676) (lf 138551150149804) (lf 138551150149804)) (lf 811083) (lf 3375481)) (node (node (lf 12148088997) (lf 1144013269855060020) (lf 12148088997) (lf 12148088997)) (node (lf 5436416069) (lf 1153040262198132762) (lf 5436416069) (lf 5436416069)) (lf 2056371) (lf 1144009971790233646)) (node (node (lf 8707655931444491223180) (lf 1144016568389943354) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 7010609525898806263864) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529086) (lf 810743593928343580)))) (node (node (node (node (lf 1335429) (lf 98963563118620) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 9371909871923351961676) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206549) (lf 140752253861950) (lf 134705007206549) (lf 134705007206549)) (lf 3260681)) (node (node (lf 5301739535) (lf 783720900679024684) (lf 5301739535) (lf 5301739535)) (node (lf 32439015923739) (lf 720657313635139596) (lf 32439015923739) (lf 32439015923739)) (lf 17248788641) (lf 3391829)) (node (node (lf 14563942553) (lf 7896125293534955274286) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 1153049057888632852) (lf 8523341871) (lf 8523341871)) (lf 1941709) (lf 3473791)) (node (node (lf 3825541157) (lf 963883575726948406) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 140749837697080) (lf 13893197963) (lf 13893197963)) (lf 974903) (lf 138546787041285))) (node (node (node (lf 1220741) (lf 963872580610506780) (lf 1220741) (lf 1220741)) (node (lf 3691405347) (lf 1135020364117442638) (lf 3691405347) (lf 3691405347)) (node (lf 14564384919) (lf 1153049062452035672) (lf 14564384919) (lf 14564384919)) (lf 3522847)) (node (node (lf 10805715085) (lf 1135001672419295276) (lf 10805715085) (lf 10805715085)) (node (lf 9224218816401005428890) (lf 7231952416195958210572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108203214782563847118798886) (lf 3490139)) (node (node (lf 33537051025429) (lf 954862082686631988) (lf 33537051025429) (lf 33537051025429)) (node (lf 175926021652528) (lf 8560081966206000955414) (lf 175926021652528) (lf 175926021652528)) (lf 16040911055) (lf 126452897726492)) (node (node (lf 3154485291) (lf 126451354222646) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 1153022670682914852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1024123) (lf 113258624057422))) (node (node (node (lf 1384583) (lf 113255738097692) (lf 1384583) (lf 1384583)) (node (lf 103915996995733) (lf 1135024762163773526) (lf 103915996995733) (lf 103915996995733)) (lf 14564384981) (lf 3391797)) (node (node (lf 1220629) (lf 954857685043019820) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 140748226936846) (lf 8389107757) (lf 8389107757)) (lf 7047274537) (lf 3408241)) (node (node (lf 3422871587) (lf 918833286070501428) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 120957017735194) (lf 56630151028807) (lf 56630151028807)) (lf 974899) (lf 1135001673023848492)) (node (node (lf 90673421238059478307651596) (lf 9298086856935755857978) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 8560118009296671146032) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 139104664395965) (lf 810742494416699420))) (node (node (node (lf 13624254603) (lf 126450683035676) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 140754333909014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17114521807) (lf 3375425)) (node (node (lf 963853893275631750) (lf 927837185984872494) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516155) (lf 828750302298963988) (lf 516155) (lf 516155)) (lf 109412288176133264657432618) (lf 3473785)) (node (node (lf 56628003282983) (lf 1144013269855240244) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 120957286219812) (lf 7047094345) (lf 7047094345)) (lf 1024117) (lf 98964972716084)) (node (node (lf 34637904994343) (lf 9372080998813587701818) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430150867) (lf 1153024871048380472) (lf 14430150867) (lf 14430150867)) (lf 141304358887615) (lf 927837185984806940)))) (node (node (node (node (lf 1204363) (lf 112155286749212) (lf 1204363) (lf 1204363)) (node (lf 7583703081) (lf 1135019264605814860) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 8560262135479863541828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162391)) (node (node (lf 7600842263877932630150) (lf 7822230229749414133804) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178115550791936065562) (lf 720660612170072076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15906709701) (lf 3424599)) (node (node (lf 6107144219) (lf 9298086850338686091310) (lf 6107144219) (lf 6107144219)) (node (lf 17047216314) (lf 1153006177068728342) (lf 17047216314) (lf 17047216314)) (lf 15906480301) (lf 98964972404764)) (node (node (lf 11342766245) (lf 1144027563506122806) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 891817190561988670) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7986798679) (lf 963872583764852794))) (node (node (node (lf 188423) (lf 1135009369000722460) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 963886876006727764) (lf 12550824099) (lf 12550824099)) (lf 118211661586583) (lf 3260711)) (node (node (lf 1204243) (lf 7896044227642150830124) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 1153049057351761932) (lf 4094124077) (lf 4094124077)) (lf 135805324288167) (lf 3359079)) (node (node (lf 1279055281468424204) (lf 1135006070465806388) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14161584323) (lf 990895282181341206) (lf 14161584323) (lf 14161584323)) (lf 16040714415) (lf 138546786828293)) (node (node (lf 3959775243) (lf 1144052852273938486) (lf 3959775243) (lf 3959775243)) (node (lf 44535523106831) (lf 7305739406784581795878) (lf 44535523106831) (lf 44535523106831)) (lf 2072827) (lf 116557158940756))) (node (node (node (lf 1384581) (lf 1144027563506122780) (lf 1384581) (lf 1384581)) (node (lf 134702591025301) (lf 1135024762163953750) (lf 134702591025301) (lf 134702591025301)) (lf 1558312547387064346) (lf 3359031)) (node (node (lf 83418980840614172431630340) (lf 963864885774172204) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570745373) (lf 1153022669206519822) (lf 68723570745373) (lf 68723570745373)) (lf 128108541313192) (lf 3506545)) (node (node (lf 801734203301724323) (lf 954862083089530932) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7896134315035445444742) (lf 990893083426488346) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 111830139851395718072385586) (lf 918829990421299246)) (node (node (lf 103915460059301) (lf 9298113878533520130106) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901283135817486237712) (lf 990896383437815856) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9445872513900345000124) (lf 927836086473162780))) (node (node (node (lf 11476885643) (lf 126451354222620) (lf 11476885643) (lf 11476885643)) (node (lf 3825655861) (lf 140754334040102) (lf 3825655861) (lf 3825655861)) (lf 2105565) (lf 3522881)) (node (node (lf 3825410071) (lf 95665028251694) (lf 3825410071) (lf 3825410071)) (node (lf 8523341879) (lf 120957017686036) (lf 8523341879) (lf 8523341879)) (lf 1958091) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 954865381221548086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 828759099197292592) (lf 14564270279) (lf 14564270279)) (lf 8389566517) (lf 1144013270325116980)) (node (node (lf 91277957943849737030778894) (lf 9298086866831360507980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 1153029269094957112) (lf 1744981) (lf 1744981)) (lf 9445881521099734106302) (lf 1035923578652311580)))) (node (node (node (node (lf 1597587) (lf 6040240156) (lf 1597587) (lf 1597587)) (node (lf 797232803100295312) (lf 954876376740692046) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 1153040265150922822) (lf 48934106587207) (lf 48934106587207)) (lf 3473693)) (node (node (lf 5435957263) (lf 837764092583657516) (lf 5435957263) (lf 5435957263)) (node (lf 105016045559963) (lf 846764700271607820) (lf 105016045559963) (lf 105016045559963)) (lf 134156258181316) (lf 3178841)) (node (node (lf 6107389979) (lf 9298122879135705120814) (lf 6107389979) (lf 6107389979)) (node (lf 4228358201) (lf 855771900197453846) (lf 4228358201) (lf 4228358201)) (lf 7584210991) (lf 102263507337244)) (node (node (lf 11879653541) (lf 1144030862041055286) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 120959567921222) (lf 121509793849485) (lf 121509793849485)) (lf 17114783959) (lf 927853682350473292))) (node (node (node (lf 1237127) (lf 963882476215304220) (lf 1237127) (lf 1237127)) (node (lf 29140480991253) (lf 116555749474388) (lf 29140480991253) (lf 29140480991253)) (lf 9076770979996205891734) (lf 3440941)) (node (node (lf 10403094675) (lf 7822338316140471222316) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 720660612304289806) (lf 68723570860085) (lf 68723570860085)) (lf 1108016365787996326) (lf 3506535)) (node (node (lf 4228079631) (lf 7822257255745224917044) (lf 4228079631) (lf 4228079631)) (node (lf 11953868501719538221060) (lf 140752253534230) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13577312605488510992464) (lf 139647037456412)) (node (node (lf 11745452195) (lf 918836584605384762) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300559) (lf 1153030367398641702) (lf 114912858300559) (lf 114912858300559)) (lf 1711436586065756268) (lf 117656670568534))) (node (node (node (lf 1646737) (lf 116555749425180) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759956) (lf 138546787516506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832804045) (lf 3506487)) (node (node (lf 954846693886673028) (lf 1135001672419770412) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139100905971885) (lf 1153035863346249742) (lf 139100905971885) (lf 139100905971885)) (lf 892971) (lf 3424627)) (node (node (lf 99517413499043) (lf 9371909858729212428340) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 990896381961420826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007219) (lf 95666437832750)) (node (node (lf 103915460010125) (lf 9298122885732774887482) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 1153035865627951152) (lf 14027432137) (lf 14027432137)) (lf 1720444884832141422) (lf 1035922479140667420))) (node (node (node (lf 112711552835723) (lf 139646433361948) (lf 112711552835723) (lf 112711552835723)) (node (lf 466997) (lf 120958627897400) (lf 466997) (lf 466997)) (lf 1777825) (lf 3440973)) (node (node (lf 10268893333) (lf 7600896323561772761134) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 6936804515414115024916) (lf 34638576148527) (lf 34638576148527)) (lf 1941613) (lf 3441021)) (node (node (lf 1035920284480454790) (lf 1135009369000722486) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 972874287273410608) (lf 1663051) (lf 1663051)) (lf 16980549813) (lf 116557158711350)) (node (node (lf 131404458745999) (lf 8486457149184428113996) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308436063486623812) (lf 990910677626060856) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293443) (lf 98959670804508))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963869282075574300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 8486466156383682871372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704738771093) (lf 140752253845564) (lf 134704738771093) (lf 134704738771093)) (lf 3178761)) (node (node (lf 918828891648401540) (lf 7822203208151649861676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416516248) (lf 17181925596) (lf 12416516248) (lf 12416516248)) (lf 17248788697) (lf 3457359)) (node (node (lf 12416393365) (lf 9297996778346138517550) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 1153035863748902932) (lf 4228309039) (lf 4228309039)) (lf 8389500973) (lf 3383707)) (node (node (lf 3288670247) (lf 112157702848566) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 855785095008075832) (lf 13758980291) (lf 13758980291)) (lf 1040503) (lf 8926396470))) (node (node (node (lf 303109) (lf 918836583665713180) (lf 303109) (lf 303109)) (node (lf 3691421747) (lf 9298122896727891165262) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 140752254009424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440927)) (node (node (lf 10805715087) (lf 94564040228908) (lf 10805715087) (lf 10805715087)) (node (lf 9224227824150620029098) (lf 990888684440387596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892455) (lf 3391835)) (node (node (lf 102264984453258) (lf 1135002771931398190) (lf 102264984453258) (lf 102264984453258)) (node (lf 1441185969646010416) (lf 6494001593950499291158) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8523735087) (lf 6040027141)) (node (node (lf 15637881001) (lf 7516930102) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 140751985180760) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1693418338862825528) (lf 1135019265209892940))) (node (node (node (lf 79791760605869320014184452) (lf 1144026463994478620) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93091568025198314593337364) (lf 1144030862041284692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5973385289) (lf 3457327)) (node (node (lf 14161207443) (lf 9371864818334892130348) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 855771899660582926) (lf 4094074909) (lf 4094074909)) (lf 7584161895) (lf 3539307)) (node (node (lf 1288063580033433614) (lf 9371783757939645825076) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14295867589) (lf 855771900465889306) (lf 14295867589) (lf 14295867589)) (lf 958515) (lf 954857687928700972)) (node (node (lf 24741897609229) (lf 7896134307331279798330) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 6936804530807277813808) (lf 16040714439) (lf 16040714439)) (lf 141304224719037) (lf 139646903238768))) (node (node (node (lf 9597722763) (lf 117655261069340) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 828739303894351884) (lf 31339772698647) (lf 31339772698647)) (lf 1761487) (lf 3473723)) (node (node (lf 5838921751) (lf 810743596478529582) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 7969669061156398088212) (lf 1564735) (lf 1564735)) (lf 811051) (lf 3408249)) (node (node (lf 12148121765) (lf 1035926877858742324) (lf 12148121765) (lf 12148121765)) (node (lf 5973286981) (lf 140752253567002) (lf 5973286981) (lf 5973286981)) (lf 1728691) (lf 98964972421172)) (node (node (lf 8707709974640019669132) (lf 1035930176393625658) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 7231970454783723536440) (lf 6107619411) (lf 6107619411)) (lf 17249067255) (lf 95661135872028)))) (node (node (node (node (lf 1597573) (lf 1135006070465789980) (lf 1597573) (lf 1597573)) (node (lf 62125695688749) (lf 112157702963276) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406084) (lf 1153049060707205182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 5301985295) (lf 9297942734051098345516) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665770) (lf 6789068428839538032652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 17248755921) (lf 3424597)) (node (node (lf 14564139161) (lf 918829989012013102) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 720660612841160726) (lf 140200551866543) (lf 140200551866543)) (lf 1941677) (lf 3506559)) (node (node (lf 7046766629) (lf 113255738097718) (lf 7046766629) (lf 7046766629)) (node (lf 927853687049044106) (lf 855787294031331388) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523800679) (lf 138547391594550))) (node (node (node (lf 1351813) (lf 102260621656092) (lf 1351813) (lf 1351813)) (node (lf 12550840499) (lf 1144027563506401358) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 140753059414120) (lf 119311441649815) (lf 119311441649815)) (lf 3178789)) (node (node (lf 11879456909) (lf 1144008871808253996) (lf 11879456909) (lf 11879456909)) (node (lf 9224227823600260169882) (lf 1153022669072302092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108203214782563297027211302) (lf 3539291)) (node (node (lf 33537051025421) (lf 963869282075590708) (lf 33537051025421) (lf 33537051025421)) (node (lf 175925887434800) (lf 1153018271696814102) (lf 175925887434800) (lf 175925887434800)) (lf 16040911023) (lf 7516422149)) (node (node (lf 3959791659) (lf 1135033558256894006) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 1153040262869221412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1040507) (lf 1135020364721520718))) (node (node (node (lf 1646727) (lf 1035941170838618140) (lf 1646727) (lf 1646727)) (node (lf 99517816152213) (lf 1144031961552732246) (lf 99517816152213) (lf 99517816152213)) (lf 14564368537) (lf 3424565)) (node (node (lf 46732801155093) (lf 954857686519414828) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 7674584203072756809742) (lf 8389107741) (lf 8389107741)) (lf 7584161833) (lf 3441009)) (node (node (lf 11208532131) (lf 9371864822732938641460) (lf 11208532131) (lf 11208532131)) (node (lf 47834057990211) (lf 140748227035162) (lf 47834057990211) (lf 47834057990211)) (lf 811091) (lf 810743599364210734)) (node (node (lf 90673421238057828838834188) (lf 7896161328929044070458) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1153022671488221232) (lf 1712209) (lf 1712209)) (lf 139104127525053) (lf 94561624227868))) (node (node (node (lf 10403045515) (lf 7516930076) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730988573316399126) (lf 140754333941786) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 17047404750) (lf 3408193)) (node (node (lf 117657945956486) (lf 963865983540707374) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523341883) (lf 846764700808478740) (lf 8523341883) (lf 8523341883)) (lf 1958125) (lf 3506553)) (node (node (lf 56628003266595) (lf 9372080995515052818484) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047159881) (lf 140748495519780) (lf 7047159881) (lf 7047159881)) (lf 958549) (lf 98964972896308)) (node (node (lf 26941189316623) (lf 7822347340931912024140) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916739) (lf 990896383974686776) (lf 14295916739) (lf 14295916739)) (lf 17249067199) (lf 954858784151683100)))) (node (node (node (node (lf 1335435) (lf 113254932594716) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 1144026463994773580) (lf 7583703057) (lf 7583703057)) (node (lf 9003002017000365523092) (lf 140752253911108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277079)) (node (node (lf 927837190414786694) (lf 810742496966901804) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 94905178124557991190806554) (lf 1153006176397639692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16443580613) (lf 3473751)) (node (node (lf 50031738724379) (lf 954858784554647598) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650796044462) (lf 792721505414152214) (lf 139650796044462) (lf 139650796044462)) (lf 7584211047) (lf 98965106622492)) (node (node (lf 11879653543) (lf 116554273030198) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386380) (lf 120959031050302) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7986798647) (lf 102263507779642))) (node (node (node (lf 319495) (lf 1144016568389681180) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 9298122900026426048596) (lf 12550824083) (lf 12550824083)) (lf 16577650887) (lf 3309863)) (node (node (lf 1543675923) (lf 837764096207568940) (lf 1543675923) (lf 1543675923)) (node (lf 4094124061) (lf 1153002877996924942) (lf 4094124061) (lf 4094124061)) (lf 128108608413863) (lf 3408231)) (node (node (lf 1279055281468375052) (lf 1144013269854765108) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 13624729795) (lf 1153025968278323222) (lf 13624729795) (lf 13624729795)) (lf 1144045712428351662) (lf 138547391594524)) (node (node (lf 11745468587) (lf 7600977394952135344186) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182758551622) (lf 7674674288259443916838) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2089211) (lf 1135023663256404052))) (node (node (node (lf 1646725) (lf 963886874261880860) (lf 1646725) (lf 1646725)) (node (lf 103915996881045) (lf 1144031961552912470) (lf 103915996881045) (lf 103915996881045)) (lf 1558312547386998810) (lf 3408183)) (node (node (lf 117110136283283) (lf 94565516918828) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399665325) (lf 1153025967741452302) (lf 103916399665325) (lf 103916399665325)) (lf 909421) (lf 3539313)) (node (node (lf 1351717) (lf 9371900851529957670964) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1153022670011826202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023669) (lf 927837189676056622)) (node (node (lf 103915460059277) (lf 9371900854828492554298) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716465226540187664) (lf 1153025970023153712) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 9445872513899808129212) (lf 954857684640038940))) (node (node (node (lf 13624369291) (lf 1135033558256893980) (lf 13624369291) (lf 13624369291)) (node (lf 3825655849) (lf 140749300326448) (lf 3825655849) (lf 3825655849)) (lf 1810593) (lf 3547567)) (node (node (lf 5972893719) (lf 1135002771930923054) (lf 5972893719) (lf 5972893719)) (node (lf 516143) (lf 140748226986004) (lf 516143) (lf 516143)) (lf 1958059) (lf 3375485)) (node (node (lf 88859811120685952419553286) (lf 963872580610506806) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012103) (lf 846773497706807344) (lf 15638012103) (lf 15638012103)) (lf 7852433461) (lf 1144013269854748679)) (node (node (lf 105015240155279) (lf 9371873843126332932172) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 1153030368606601272) (lf 48933972369429) (lf 48933972369429)) (lf 17249067261) (lf 95665028186140)))) (node (node (node (node (lf 1597603) (lf 126450682740764) (lf 1597603) (lf 1597603)) (node (lf 97318457409680) (lf 954876378217087054) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106587159) (lf 140752253927494) (lf 48934106587159) (lf 48934106587159)) (lf 3490077)) (node (node (lf 3288473613) (lf 918828887084285996) (lf 3288473613) (lf 3288473613)) (node (lf 103916399648923) (lf 936836692819181580) (lf 103916399648923) (lf 103916399648923)) (lf 134156258181284) (lf 3211609)) (node (node (lf 102264984453258) (lf 95665028546606) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228358193) (lf 936836693490270230) (lf 4228358193) (lf 4228358193)) (lf 8523735143) (lf 102263641554972)) (node (node (lf 12416524453) (lf 117653784674358) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 140750777221190) (lf 121510062301381) (lf 121510062301381)) (lf 16577781975) (lf 954875280114745420))) (node (node (node (lf 1368199) (lf 112156226453532) (lf 1368199) (lf 1368199)) (node (lf 33538930286613) (lf 1135023662652145748) (lf 33538930286613) (lf 33538930286613)) (lf 1777753) (lf 3457325)) (node (node (lf 12013707411) (lf 7896125292435443646508) (lf 12013707411) (lf 12013707411)) (node (lf 33539064438813) (lf 1153006176531857422) (lf 33539064438813) (lf 33539064438813)) (lf 1071984270166769830) (lf 3359083)) (node (node (lf 4228046863) (lf 7896044232040197341236) (lf 4228046863) (lf 4228046863)) (node (lf 117111747289283) (lf 1153049058022850582) (lf 117111747289283) (lf 117111747289283)) (lf 13577312605488510992432) (lf 783720902088310828)) (node (node (lf 12550791339) (lf 918836586081779770) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 1153035864956862502) (lf 114912858267791) (lf 114912858267791)) (lf 14020088513050675347516) (lf 1135024762768031830))) (node (node (node (lf 1384601) (lf 1135023662652096540) (lf 1384601) (lf 1384601)) (node (lf 9002839869819446395028) (lf 139646433362010) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16980353237) (lf 3522871)) (node (node (lf 7822230218758660702340) (lf 1144008871808729132) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916332548268) (lf 1153040261392826382) (lf 103916332548268) (lf 103916332548268)) (lf 909411) (lf 3473779)) (node (node (lf 11611185315) (lf 1035926877187555380) (lf 11611185315) (lf 11611185315)) (node (lf 5436416071) (lf 1153025968546758682) (lf 5436416071) (lf 5436416071)) (lf 2023635) (lf 1035923580733145134)) (node (node (lf 130304812884133) (lf 1035930175722438714) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432081) (lf 1153040263674527792) (lf 14027432081) (lf 14027432081)) (lf 14093884496544902529086) (lf 94565516541980))) (node (node (node (lf 112711552868493) (lf 1144052852273938460) (lf 112711552868493) (lf 112711552868493)) (node (lf 466969) (lf 120958628094008) (lf 466969) (lf 466969)) (lf 2105553) (lf 3457357)) (node (node (lf 10805780631) (lf 7822257252446690033710) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 7231952420594004721684) (lf 4228341815) (lf 4228341815)) (lf 8389533805) (lf 3473789)) (node (node (lf 1035923583082487942) (lf 1144016568389681206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 120958091526192) (lf 5302231115) (lf 5302231115)) (lf 2007253) (lf 117656670355510)) (node (node (lf 7010555477762724118670) (lf 954875278705459276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623764) (lf 1153040264211398712) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3416479) (lf 837768490630152220))))))
set_option maxRecDepth 524288 in
private def p22667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298c49389b114aa039c0b88b269abb24945318927136229540b8827901ce2ca2492c211124a23dc2638c3584f230125efcbe317be168c5e7488f986a0844109888e986b249c10688dc95232a44572812b161d0ce619c838f002a0fca344c51f095917962d785250772179461a8688877b02ac1de8d5b80e6024a6acc5b10b66278a6abc5b10b5e29826aac5230b1e17926a9cb4d164604e45654d518022004c09045c58b5a171268cc4930a46165c0b884ac8cc316b468c46058c0a19822dfc5ad0b7d18fe369863e992b0e0c62146bf992a1afa6a7cc3d065117062d685c0989b06c46264d4d95ee2a8c0958b4e9a970f9c22a4d198b7e325468c46878da61a1a6a4ca9d02562d122e2c5c50cc1351e3818675064d33662d68cd90b7d351611482449a8706bc15a8d149a83089c13982688cfb19f42aa4d3f81a21cda69ecc630cd91a1635c86eb0d0934ee28f84aa9a730f5c699cd33008d185637986148db71bec36d85549a6f1a7c308c6f50c21196637586588dbb1bac36e85548c9b1bec3264cc185de0bd44be43cd8b1e147c1e6834b0bca33042554d3586760ff263bc04702b631dc3044263808e098c3504d338c161b8c3454d3180760822092cc3d064d048e0928015024534be07a80fb0849116e621857309b616f220cc2931a52116a208c4110ab61062696c507059a170a695c237046a0e1a669c5b70a66334a694c66b0cee1aba693c5b70b3614ac2fa4d258b660c046704d0b8b32342a64dc5b5193533e667c85f49a471bac34a4d218d661a2268fc6770cd5347632d8d1b8da61aea64ec5b30602327268cc7050cc2177e2d785df0a9a0a3a68bcc630ded1a9638386610d4a0ae46354d158b660ba464e4c6b8b660bb408e8d13052213ac6354d1385da3102688c5b90ba6157415346818e0e1a02650c4931941343e2c7851f0bb9343605480929a17039c1374d0986a212aa65fccdf197d341e61881a305113416166820d0655340e1c283a69a03098c0234cff8342135267ec3e7084918163028638999f14646674cfb993e177267cc561054d33de28c85dc8d871b0c2764cf581ce33ce04781448df316b42c885e08bff17fc37c4cf187a2150264fc5b10e0a1c2430285ff0dee1a9c64f84db0b8532ce2d883810a0a32ca677c1bf09f533b61a383a6999f16c466f8ccf197d33ae2ae85670825333e35285dd0c0a150c6674ce98e0e1a9265fc5b108ae11542708cbe8bc716bc2f14ce78a4a178a672c32b19c71be437d866e99c3164c2f04cdf8b5a1c1438486050bfe1bdc353845708aa136c2a285bc99bb030c078464387de0fc4010421f992a190a10dc21f00b6086a1c6c5270b5e164c18485de87170e341c5802099b716bc2de8cd98c92335e2d7858f0a3e177a257c493095d33561c28cb499a70c3c2fa4cd18336065424f46ad8d5a13b235fc6a50d7e114c2a784ec8d8b181435f84ec8d8313b40f886c10df61912356c6c508a6180630086ac999f1bdc2de4ccd8a0a316e2d78ccd0b7a1bdc30286a50e0a316a666c3830a4a16bc2a185450bba31842294ccb8df61a9a1c3c389070e0082630cc610d4d332600e8120998f15a4662c0770672032c0104cc3842614fa660cca50e1532fe2a585dc997b16442ee467f8da619fa2ebc4610a22175a1cbc50307a20dfc03d8396997714fc65cc6f90df61b3265bcc3b0d9532d628a8c8899671c242ff86a70e0a181437b85bd0a8a114a658c519195f16bc2ef4cad84261502655c5790a16127a654c1bf0409329e2878c888c93325438246038c061922652c6eb0d71328e0d6820f03e132861a884ae993f16c422985450b813276115828e993313bc64c45dd8b5e177264dc45f0af6174264cc579093d19ee35287070cf5325e3528c958e0e1bda323c6d30c8d18360bd852f02f9098e364860c84b30cc41ab40c184b2157413140818056076c04040bf818202fc2b44c93845e0a9a648c1c109f5323e25b8377086d32360cb819503c5322e1e1833706a932262dc81bb09f5321e1c284fa886f00fc21b4c85817a036a21bc17d003e0d62218c437086215a2641c10b029132065d5853b174531fe2f78b8298fb16dc2cd856898f70a7408f4c798056020263bc6f50c6131ce01f8c7298eb065401f814f02f931ce0be800d00c931c601f819702fd0f761ee806498df16b4636845705221a942a385c58c0a1bdc2e24c6d8b5a198433486050c021bdc356845508ae151426d85c498d7154c22c4c698b6a142c2bc85d298cf16bc2c9830b0bc9319663285c50dee181433086d9051e139c2aa4c6589b213742aa828f0cfb1b7437586648c7b02ec07041cf8c7a19f40e784eb0731318e383866098c317fc3844c37841a30da0e7c509039d317e139832898bb08bc1304c5b8b5e14941c185dd0a96114a62cc711065619d6301867498af047414b4c5581ce0502629c16718a30d1c25242d18aea141c16885be98970a442a38c4a989f1c24331c6fb0cc5073e03d81ce989b08a41474c4b852613742df4c4986f21352141c5af0d4a1a9c30285ff0dee1c242de84d70bb90a06141805f0501311e2b685050b7d31162b8827d0b51310e2d883e508a531062d8811d052530fe106852705f20c9c2ef8c3d8cda30ee3838704987315ec2ec4c3785960caa61ac6010e1d30ce165807b026930c602c805f0445) (q (ReplayFast.packedGroup 6 0x147465144ab8b5e3382149c5b305250cf624984aa82b7009c0ad402980520cf2074c03501d1035601280d482eb00dc0ba4173806e05ca0bbc03702ed034e01280d28bc316bc2f044ad892612b231dc6fb0c751a3637d868c8c0f1c1c30346918e0e1ad233cc7070d21195638386548c471c1c31146778d9219e231ac6c90c69197e33b865e8ca719dc32946418cee1902316c6770c59188633b86208d1f1acc34c462b8d6618aa30fc6b30c3d1a2e36986c28cd71b4c368464f8dd61ba231ec6eb0c9d18de375868e8c671ac431b44cd8de61332318c6f30c65155637085548c1f1b7c2aa46078db21552276c6c709d9011e30780468bfb181c02340078bfa001a306c66b0cee1c4465745f5860a047414885530b5e0a4c275854d09c632bc38486fb0d4e11622f9c5af19cd0a3e2d9828e852f16cc14b42918b660a4214ac5b3052916f62d685bc8b8716b42e145d98b5a311a22bc5b108ad114e2d8845288ab16c422a44598b6211622ebc03b1ab5175601d8d0c8ba700fc3064081815e02022e8c5b51871096602082588a6f00f466e44058b6a175a1ebc52519790f362dc8c92877b0104645435d8336323a1adc02d190905ee01f817a82fb00fc0be435980820d621abc04106b90d560208356869301041aa434380820d6a168c5b70be90abe2dc82ae855b16d42ea408580560212041c02b0105038601680e081bb00b406e40db805a036a04ac03b0129026601d8098855700b431e40ed807a03b2078c03d01e103be01e80ee812f00ec04b409180760242049c03b0125021e015808681d700f407540e3805a038a0b4c02f02d10aa60188348854f16e415341ed8b720aa20d4c5b9055506062dc82ac82ff16d42ec416d8b6a174a0b2c5b50ba1058e01d83bc82b316b46ac40df8b5a355a045c9b111ea022c27e850d0a1e261c45581ad0ada23d44d685230b5a269c1c086bf0b79022e4d880df011503961c189a681bf26b44d0859511ea148c24987890f0a03bc2b6816f136614dc1868cd707661c1438687070da61b9435d80df095616942d3868901f610840b68b3b07ae2cba06fc9ad11ea26cc1868cd70e161bac34a87050e0e1bdc0ac80df02fe182a06fc4c51342039406f8cd10afe11420acc9ad098a26842ca878702d612a40ac81ef01ca019449185a3080903962d681a902ca058c072416f91ea26844d6853106b62644304835100b62f6c0bf85f3177a07b460440e591560b44499409b91ea26844d6835b1322023c1a88adb11de0262045c343135a26842ca88f50a46124c4d885ad0f0e03bc04d856d00b6060c30481810336022c0b784ad14ea2cac35c8b730dd62b44385813f19ae11ac4d9408b8c120ecc4d6849311ea26843c4878501de2f7453c8b2f16e60394569813f011611ac54289b317b6322c1e6416f935a26842ca88f50a46124c07781ed03de05bc31889b31aaa1c1438687070da61b9435d85a5084212aa318c46b0c1106062ca852309262a2c5f18b3f16e62b8c0f78bc5095a060435a801f0e0e0d643728c2108421692305c3191775182647a89a1135a0d6c4c88097011e17ee1a88ada899b17ec00343d781462a121a1c3d7098a26844d687870f121e14077809b099a037c22883430afe182206fc7870c16168c5e08c75030233445d7801b0b0215fc06f893304822c22305cbb917fe334422084cb8afe26621a1c4510afe127466884cb06862efc59580f506b2028c56e8bbc8c1333440ac44cb8afe12746688343176e2ca41ac80a301ca2b745da440588460f9c4d343d791ea05ac2628787013605640d48163041a22aa0b7cabb14da2dca04dc4d5124a1014032809b17c603bc0bf84d5165a05664d68bb317be12a42288b2717b5026e5298193013603bc0bf84d511d21e143c489ad134223d4265815916562efc5dc80e50b46011c5e0860b08a21b8c2bf868b093a0f5c1a1835106b22ef20acc9ad099626840c9809b03de05bc49185a316de05640728b2482b31e243c280470c121bd4318815896df029c23e8ade82b31e14106827d02b222ac499816716dd248e56a80a7171923a652980ef02fe13545c08bab124623cc2548b33167209d41ac88e906622ec62c0849c975705c452880e704f22cca5c0c27917712c9e2bf835906621272529c17f09aa294c47a8bc503de2b8c0538baa95bb0d44542c35f1a71294e26a8c3491e7039c48d48ed99022e0a202c17f080a23b45ef810d170523b602c8b2714a623cc47680ff175523ce263853b11e62a140f78add16e70244477c07100e701cc27d48ed91da04345d548ed84222dca202c17f11da2f7c228857f093a10145f048ed964e23b426388ee91db23b4477c21111e523b61088589185214e40778a890ada23bc5b9843f0b4a1bb437286d30e0e1aec3828d0911da33dc23588f896e723bc59f8d5d185a04fc2108c0f18420d6c2358318964f30d459380ef02062f7c29d8bfb0b463092593cb27165b2ecc5e78267165d2c9e529853b17f6099c59d492582fe1354593892514c6249c4d88d5f02e203fc5b94a53978a14ec5df4925924a2f7c086810314a626bc2638b80964f05fc26a80ef164d294e59684c714a6039c5974b2d97622f341338b2c9abf298c49389b114aa05c40738b2a9abb2cfc6168ae3084230841e4835a964f35745938be3179e131c13c89ae964f) (ReplayFast.packedGroup 6 0x9fc0b2846e867311841a641658a56349c2db89a713420f9c2c7850b18d21aa43578c9b02ca18dc68f899908c21a242b78441104213ec1fe83ff06720cec0688c7d094a092c499427f9322269c23489b30a4a161c13f85dc97030fb42074b7397462e7c1da8acc96df1a742654b61833605ea59cc7010b7929d6665845287b70b4c2df4005935a00144d88a7508d60f6a53aca75134200144d889ad1322269c1a8859507ce163c28586a91936348c4cc84410845116e285857902c90f6e4d98d0f0e12332c2c74005800a26b453a89a11672264423583db1366269c68787070e12261c66585ff070a116c1a2850d133211741d34b39935a269c221c3510a4216542498443165b1af435f4a7594ea26b2595c6bf0b4a1e2634886e48f0b193c26285a48d4701bc048410f8bfe1b9a002c00504e226b42c48a751342043c4d98d0f0e161c243278ccb0bfe163c4d8856d0b4e16a4220899911ea248c4c3410f935a29d44d08b2908d6269c4c8834306a2308422189b1021e142c60e8c9b08822662221c7850f12110c38386a3133129d6233846914ea2642594c1a709a92c9e22986010e02170416788208d7b0e0c1f386b70d7a332c690868f08b20eec09c842688870d44290838307ce16c42ca84930ae6310c35586a90d0e346c69186dd07760edc35f84af0846023c046836d0316053422180470c6605ca56ec45f0825043e08788e908a12b4e1f384411886108c545cd230d512a160df82a694f31b7c22b460d860a18342fa46fb841a0c92305c06f01310c36286830c8a3f02fc06d416f82ce096a086c70919961b62002c00500be26b4086846b1366343c3848ccb09aa182c23589b31a1e1c242ff8ccb0e16193c3868d1b0a3e119c4d089a70ada32cc4c383d908b6266422788f502de03fc37d410d800a017c4d6899109aa29e44d0834306a22fdc61085a3183a04345cf4a79935a11a453ac9b3134e343c13fc709199609fa36fcc970b7d1ac628385be8d4723d44c3469d999617fc22d468985620b9c0d5829b188225ea30ac0e9095318542fe427f84fe0e0c6668c43130e2664045c45d068e0fb4226857f081d001604589ad134e29d44d98d0f0e12332c00289a108de12a4305c9b10b1f15e428586de895326b468787090bfe332c385858f09261c1c2548987133218261ec838508ba15662868cec8137026c353434d8a220592002c9ad14ea26cc68787091996269c04581eb08ce2644002827f8c1626c2002c2fb08ce264420d8d0f0e1e18ac3848ccb0e16193c3868d1b0b1e1e143c4856d199a1564304898711ea1ac434485a70b4a0d340c4827f08961a8c34e86a10c6618546808173011a0014074814494eb269c04589ad092611ac2348991068603bc4d0852106a20e0c2ca83e716722fdc53a8c09061e25ec08e84590d561aa468d8d230d7e168c2114a75827e04ec1908adb16c22f6c536c06f0ba9294e03780928c173254305899889530f9c2d685730dba089462186a709b6044408e85bf12f60ac425481808c1715fc285860b02c912a60db81bf095222aa492c09b08ad248e28285bc91eb1314477c50d0afe0c361a3849c81cb325c2e0408b811623d44d680e507b20c344c348e98a16326a383c56d0e0b14142f286b5992e16f2186c523092611ac4d989a70b5e0c3435a870d0e1232cc66589b107021b644cc8c9b09fa144c34581ad115517ee68b829281cb022c1e788f5135a264404780e513661bd423489a1068617ea37ac0ab012d1bae34386aa8dd3144423181648bcb0f9c0e9c38108a50396186858f011e03942f2408b811611a40e946e38706114a356c0c301d5074e47a89b3061a26b435a870d0b5e074c27e86e3136215b466d41d391ea26cc18689ad0d6a1c2466581d30dd226c2305c4631042269c4c383c7822a0e0422b41d3935a23d44d9830d0d6a1c2404583c71996074c2bf8609933215662338991192a269a0e9c8f513660c344d686b50e12332c0e9849c878f0c344d686b50e12332c26a81a108ce074c4c889a7094a0e0c2bf8c431331074e2338991134e0e0c6668c43130e0d1c4cc408b81160f1c0e986eb1361074e04581a5078e074a254c2c112f50f1e4d688f50f160f1c23583431322182404780a915b50f1e4d0835108d626420e9c56d18e226b44d080ef11ea148c4d9830d0d6a1c34385860b1a36193c37d84a90d5a0d0c1e38359077a1bd400f81d309fa336a0e9c49d094215642c0819d09f6074c0b446fb8b2a0cf42d28421167d06960d284d48de702a404b46ad91ea26cc18683191811182e186860a82df1c242ff8ccb0922269c659845b130e11744cc409b822a2082045c78b011626844d688f50a46124c04d84fd0a22144c4c388ab035a1ab204dc78b01161bcc2da816f08d6026a37ac33106b105be3c5816e8d5b269c2d883e707021ab2379c78b01161bae4d688f5136616bc18686b50e1a1c2466586e30dd315e436f46e3935a148c24984fd0a22144c4c388ab035a1a2c1c089a6899b13342fe46e18882169236fc16508c2326c4c38999134e1b661c08c428da700e454246d185e633d220cc5b308311b262d68c6488b716b422d46c78b5a312a361c5af187d1afe2ca8d088d7716dc67c46b98b66315a344c4930d111ad62d78d548d6716cc62646b1892634ea353c5af1a951a662d68d2c8d2b))) (q (ReplayFast.packedGroup 6 0x27a408e8a6318e22992531c46908d629545168383000a0bb408e80e70999279e08c89e714ca001408c8a6319ba29542338cec94c7164c5d549e7823211d4234846b14aa28b41f3838308a61aa43578d230c5a001417980e70b32109c1a88a630b36334c67989268233046439786af0c02347c38089e71896352c4f54c4b85f635524f3c1190e5e1aa4691865908d211ac00282f31896276c4e583e701ce1664213834b06a2279c2cd852b098605ac13c826c8233046423b84751abe0fd422e8ca3022a21f467c8cbf85f632cc66686f910a2119c4334ca39a5a180465f8ca29a5b1c0469682fb10fa285c16785d89abf11941c88d5f022a21f43c58cf89ac31a746aa87090c02178c2708c429abf357c3008455197e0f945234d5f8e0234b417d887d148e35761678c5e9a5b3554696887c99f333e442e4d5b818603b26acc273044e09aa6abc2f7035a07ca625c2f3023a312a6aac70f0e02178c2f084d70a8616f26a5c11d05da1b1a69dc123169d1b1e15c86c698970ae46254d398b0e345a699c5830ad131c635786011a3e1c3c6384d2f88ae18043878d0d98ce0012684c11b1a12119c6364d0988aa114c08a83811085328e50b83c710f9322e52383e51a19319e18584aa92cf089c36e472f8e5e119c68483e718da276c22e811d19451cbe397845d19b6319a08dc11b12ce04541f2885c98e30c142f185e109c6153414b478b87ca161c3c54c5f8ae61702620c57d02d9287e2c486dc91e713742df4731836e13ea397c11b023a274c64a89ca8c07046c63884548b2f0f9422a44cd8c06115a1edc16704c10d3e651845708da27ca13bc2c918bd09be1c18529077508b613c85a88237115422b83e50706287a08cc475000a11a423582f3000a0f6c22e88f30232046c08a872f0e62210c433885101ce16641f385e50d561aa434386591a46109c67e859706960d841a7859b0a56130c669816b0fee09bc1368c57045a09dc69783d3099923ce0028ca30d5e18043168701119e0c3c35d82b118aa176450443db98da259c35486af1a4618b41ed88cf022a21743fb88510b2e15cc1c1808f0b3614ac64548cf988223ca1edc6010e021aa4691830f0d76349c2c6856d05620f6c2df82d70a0e233c21288d491e723cc0a04c4198aa31045124d1d9a3a2e62696c2cf17322d3c14e8b929a3b0a745a74d198616039c3538603987e0502276c60309d905be2c0816e9a2f16f432485e0989708ac6254bb18a1a2ec2687c4e508a5343622a811510f9342666d845499bb33743534cf988ba210a67ac56d0b7933b65168a5107061c24665845719bb045443d4c6793e6115a528c52518cd109607384410849165e2cb886710a2294443a496788a611541c1811510a10f6e2cb85ad0d521804691870112a6089c2ba86dd19ba13641ed887492a7165c4a9895b12ce29460738351084d165e2cb859914a1339e07e80ea99c3059c24f4cdf8b2e05c468c8d1d04d1337624985970db9336e08e81151065335e08a8cc799be1782653c4c50979328e22b845507020f9c50449f387060e044f94c41860e3102629c57f18a5324e16985750b8132460d782c11a29323e32785a883e7023c29481f2854f329c69582a6991714a435586010c8e1a1c38083bb0b7a0d2c26e84c302d607d2644cd2908ad32162b689229903039c67e4c7188da31b61f383e51469315e1c1808f0a520ee2626c22b0521312e6368290988f040c0774c418706023c22b8143187f18b43574c398ca6155261ac4c5093d1aee29981bf0d7530b62f685e9198e3222612c57f0825307627584588217042c143433f867e103a604c2cf0b852ffe089829097ef08bc12e4bdb853a048a0efc1df09f52dbe07f80ea964f059c28784a4935b0b640bf4999856a24960d78292888714d427d43d5853a0c5204dc22f0ad1001600289a7013611d423d83d5136215f42bd85f712660a044cc89b30b0e0bec13e85e117fa1c242208ccb1342325422143d58ad62dbc38483d513660a0c2c383e70bba2684292844388ce26421eac46908d626844c883e707062c9a186cd3307a9026e00289a7061a26cc2c3844308ce026c4d045eb8c021c3c2f042838b0e0a0a221c005134e0c344d98587132214941c185dd124a1c22186c5b70bee11a423585e70bd626c44d0899108860c344d64bcd8e122f162ff85bc924b332c4924bc180e202625dfc1bb07992ef62c38b9e97770f943c54bb98c3e04d22f9c2fb0be52ede19a82a8976b04441574005800a11ac23389b3134e26842c8809a850715b41414bb38a0e0b342df42838506114c26d84e1175f16f432485dc8137026c5d5c6010e1e2e7a3c5c5730d3a0a0c22987090f152e7e17d85e0930f30ec229878b89c217723c2c4c5069612ea268c0d10265130625d84c109de14bc66884d102f51a2621f85a48b1f19242df44d38a5e12ea0a8c15102d113460a7849e899705ac1a584c284ff0cc41a441658b7e345c1484005932200144d3838304fe2684237859b0a5605942bc89b1069a132a0b2c00504fe11bc295859b0b6e269c0b289b1061b2684383898713220e0c1a6899908ba162c1f3878b0f0e14341868347098a134426984a50b1e103c1f783f10692130c0a78021070e32440bd458f8ada10fc2d28a750dcd0d362b6858b15a61104621834b0d521e1425d4165800a) (q (ReplayFast.packedGroup 6 0x2a2416e8dbc99c319443fb85f70ff6146426d83810a7e1fac10984610f960b740bf46c58ca217dc3fd85870fee14641778caf0e12198c36283810fd611840bf82b10be91b1632885f70ff6161c3fb851905de32bc38486630e1618f46e286c502fe0ac454481af0f960b743f2827d0452091464dc157093d2a2615882ef1b0a0a3c28182290f960b743f246c58ca217dc3fd85870fee14641778caf0e12332c2d78dc508be11843f787eb07ca140422c828d1b0a0acc15a87e519c21f2a146c4e7051a1b6a328c7f718d2194428985cf0f96086c1098be08ca30ac419c87eb19361fbc3f985b107ca0e046e98a89093a127c6ed833b02ae19443e586c51ba21fa2362c7cb1baa1fac1c085b10a0206bc3e5821b0426072c53b86c50c7119460ab82b10a02371416e872f03b21f943f4827d04520914328864b0cfe181c1ca853b14ed2a266e987f319361fbc1f285b11b8a2a246eb87cb05ba1cbc3f287e904fa08a46e58ddb8b16161c3f88dd988d21fea6ebcdd3038a1f2c10d821317c5183e345860e9ba70ce43f587f30702326c3f783e51ba61aac2294dd3898a0ce43f587f30a0237143358dd51ba61f2c16e872f0fca1fa413e853d07a21fb423587fb0b0e0bbc2d38d6b195d374e3358381056214046e98dd70fd1375628c8dd49baf06bc1098d850a7e37563fd851b1b8d374e0e28dd185b21f9410d827d0426373e1408bce9b9b09f41148dcb8db61b9c2d34c399afe089c61c4dc9844e181a6e2c7f70ada1fe42858dc5193615bc3f74dc788d61fb26c2c51905de36126e2c5470a8615ac2fb87fb0a3215c42b787e50fde117c0bf82b105b20b743f487cb05de06bc6c14dc384f20ba46a18dc19a7a0c9a6dfc213064d36f60d787ca9b770bd43f34db98bee326a681c3d91a05314e28a8c529b6f095c2084db585f631646574db389fe30226d8c1670a1e078a377c6ef0e1533d627f8cf49b5f30ec6574dad8cd614fa6d5ccb70bb936a61a384169b4f0ae42e14da58a1e33826c3c5730b79031e06380c50ad1024603380a518f2020c6c3809107630e1429a8d9c81ab02dc06a43a989de13d41d543a5876213c41d4439d874a0e7427d4da3846a070c0c04c878a1e127a317c10103320a12264c2a90a1a321a0bac5810949056e01b814b099205d4318862f02b5328e02f8ca29b43155c2af84129b3f13bc27a83ac9b3b14543984d9b98c631de33683288993009c2648c76997713fc65d427784ee338c6ccc4ff1b2f15d416485be9b2b144c2be817e819303242b44d93832a05ea6c8c42f01d9363e05e80dc9b1b12dc26a4d8b80d2020a6c4c0750241361e03380a50125177e61d8c630bbd36162d985490d16199c38685de8a9315242a88d83995e3606627828e997732ec2de4d7f844e09cc12246ef8c9e169a347c68f0ddd35f61f383e3147d35ee15b88109af3135c6574d7784561b226bac54d051d098608382609ae7018403182869adb016c6b64d7180b601641444d6f8ade15c44ab4d6d80b20a1a6b5c64f0e1535a616383289acf06ec6b1872e9acb04240714d638aba06026afc6490b8535562cc82f301ce05141da84269a5b01ec09b4d0d859e0b244064d098c92170266dc6f718763432563c0ad010d189607f80ee812f029c04b411988ea04621a1c06902410466312811910de0d0c52f8ac71496164417d845f147a00140738c6905620b644b0857704e6089c068824704d6195632a864a958f046443783430c4a119c5634b9580de0482563ca2914be117c51e800514a21c2c31e8c6905620b6467c89608c4b11d408c83430c4a1bdc61d8cda8c4b297443782cf19261a6423b896111ae0b5c5c9442582722b1a1a1c625023211d422f847708d211ac51e8a4b1452001417980e7084a349c58e8a5b01de0d4403083431729109652580050b320f8c187891f0da2189c691842499f315dc139822719e703441234625823221bc08c847508ee11a42358a29149618946938a5b06a2001417980e7172a2c741ab801d01e1189608c846908d628a452e82cf14960c3c002891f0da2189c3128d230bfe33cc51e845d0bb2283a679c00509a316642684a6385e6298a676c867146a03444ad4cdd8a6e2c7266dcd0d14bd322e18781bf19a6158415749f38ada1702268c3e3084913362b986b0823708a415982908233046422f811a869f0bec17689ea8237046c0918cdb02320d3c35786211a3e11dc26684d105f6183618a8b4689a327ac43e82ed13320adc46f8b4505ba1342266c34f19ba11d43578d1f02360464234846b18d213341798004899b0ac44f98cdb099a001462680e713b50d3e08d8cdb02320d3c645845708aa13842a583e513a6217415b860c99bb118408c4ca380b2088208dc11908be118408d8d08989706fc1574bab8e1e2ef208dc6010e1e046408d847508be2ef4357862110fa045463482b105b213424f3cce90c31254e2c385e0919f353c63344d190fa291c268896c8237046423a845f08ee11a4235811a87e7032c1f980190241046e08d86af0c5a1aa4691865918da001417989e705b2254c467811510ce2034531c0e70b3235624a9c00505e60c3c693828112a609cc5c349e782361abc31686a91a4631b430188cf022a217443386bb8b321092301c30f0d750d3e1a784630c051cbe28982db02d9046608c89e70e5e) (ReplayFast.packedGroup 6 0xbcc4da46f985f61be26f5c2f50fcd29d665e83e714ea1c226f4c0690109323e2308c8e9bcf191c32d4de5898a14fa6f1c1bf079901c6305809900e206026f0c5931876318c65784e31a290d5628e83549b1b16346c64ddf805e01540168053050e0302130c26104b513b60ae815487bb0f7c1ee41f3870613b40f94da39b2a368a6eac6ef0089371e28c82c5042610b26e2c2c7058a1f5a6e1c2b90b7e1bdc63182ef0b263454271858e9a7b1bdc2718d3c9b8304742f185e109c613842a584189b4b0ddc1a44d95802e006c0904c598a4e084462c85e294f30e0453c4d459a8a14fa688c51303763442673c309179a35ac02246418c821c0a2c7c58f195d2ffe11482bb17fd2f3613a858d0b4d2b4e27f8bcc84ab041c12a44ab8b0e12aa2efc58b15a513de27f84f686ab13fc1aa44e9856a177a05dc0bb19cd0a36274828c8a93137c2a44d93845636526b3c52b1b251f9e28c87e698a303dc6284b2787821bd233cc5210cf11fa616d8d668d430d343f4406780ce1a82019c1051b1d000e019800288c7160459343718a22118a13fc37104fd09661b882589b2b06bc180828e9b27166c3f7462f856608443174d47859208446a38d98979b2f343f34b3984662ce2153c1bb0a660c3c1534d918c0211626c6c2790b4d1b162b886c48c5f0bac6e0862e9b07347c38185c09a7b318c1474c4185ba3102699c4d709ba360a25fc52f097d34060ce81688bfb0dac05185fc99a315fc2514c8f8a2205fa12ac2550d65314621080b901d12ebe05583c114a52dbe03b838e96c333440be4b3984620082596c14f1b250e5628283810729026e2dc809a96570ad46e1438b846208cc1c54ae386fe0e5227bc21317660dce65c854086ab084429f420786e60d520ffc20709ee07fa56fc46b1325098e285826295b713cc0bf4ad98e12198c62646ad81fe1ab256ac0a714a52b46056806918f12ade2ca84411655032606580c894d3143462847f180be016c0a44715829605ca1dfc373077e0d220f4c3bf012507860f084f303d109762c0825c810702b4041433186620dc415440a580ce029404146b3817e0372035c06b00da13ea0cac1950fe1034e01280d2855b117c2bd82ac8d43029463c4677805602b4032462f85660bac35945df85de06bc2ef442d8b260bd41398125195d103616e8d9483a3017c0308d8c8393072426e81d08207040c21680ec86b3069c0cf849e84ab095420683588c27078c0f380af0105034e680861301a5160e017802b03cd03f607e80bb01b909861408261050d12e60d18286892f04140a4443b820a038a21bc2910266187c3344435817a0382021c0fd008510be00a808286eb307414a435d8e2a1c5c0324359820e038a155c7090cc60a42131c57902fd054e69e832a808b14642f140398b023692001c03500062aea014c2630895000e014803715a218bc56a803915b6011425b8ae30006168c56f4003806e2b44534803915b6011425c8003018e0aaa022c03715a200e456d8a69008a05f400d8153000610d421b80ec800715fc00142ab82063642022c03915b6018c02f804515be10bc1ac801d01d9011601b8ad103322b540cd85a315c5010e05d80da805300e456d8a690006160c5968acc800710ec01c8adb06ba10bc56f800315b2160424b8b3915c5000e0148ab700722b6c1ae842f15be106c1fd8002805310ec2c082aa8007000c0218045089600a433b86a086bb0dd456f803915b600dc568835d15c610ec2c08b39806e2b4431785a315a90dd601c8adb02060dd42284b2d81fe03bc07580c5086910ee56680ff006e2b4401c8adb14d210ec25c80c701d510ee01b8ad100722b6c5348b6f003a006c062817d086a018c1ac4435886a10ec2b4443780c2017c21b47fb833205f23fac0bb01fa03b23f8c14f02d11ba62bd86e88fdf130c5b084ba8fdb12940d0849c8fd714540f346a3814e1a8a255c2f5095609e4647870a8fcf164c657434d869a1fda3e5c59f07da34ca376c6e50b511afe1f386228cf3124c35f46238b7a325c371434d9b8e19443fc8b390fe21fcc5d787fb1b8a2cb43fa859b0a561c141a687eb0fde375447a86510ff22ce43f8858b09fe1fcc1f38dc50e0a1fac3e587ed0fce09e42d386ed0dca19ac31186791aaa14f23e5cbaf0ff62cb43fa852b0ca21fe46e28385196a1f2c6eecbb319722a22596cb390fe2162c3f98baf0ff6145c263849308d61fb41a88b2c9bb316f408785a49b8f2ebc3fd87f30706371a59ccbaf1bb1063e30084ff1671056e0c7815a9657146c24984c716551a4634886f69bb71bfc6ebc66b0a792ebe32887f909fe146432887f91b8a1f9c2c98bae88c7118c2e84dd3823a2c526e8c11d16cd31462bf8c509b971fe4328c5790ca136f665784e3051d36ee31e864f0dba091c1fb85a88ca319443f94d458b4e338632786ce8fcb084c0e546c584fa3512328c6510bee1fec6dd86510fee33843e582130bee1fec36287e90a1614642c38caf0e121c4466586751b7a05fc15882d9064e09f43f24dbd88be11843f786d90fd5338632886c50fd2330e28582db08ea05fa544c50319851b1628586510bee1fec2c387f70a320bbc65787090cc6332c385864f0e1a19ac2d78dc50d8a13142d3827d0fca3384544817f08be11843f787eb07ca140422c853f051a0c8c2a4868a9513)))) (q (q (ReplayFast.packedGroup 6 0x386446d415b991e09e445d89c30426142c41b82cb00f6056c5e38cc51555056e6b68359010e088c55240cf993217e41fa8c3916b20ccc14080cf126e0acc0ad85cb104a03444d5811716aa10d4581415b926e0a041fa882501a22bf421a8b53022e26aa067cb5919320ccc61c85f905d2078c15885cb1c1a15bc199828105d216340e280cf12ca08ac2d983e5022e313453e867c819f20440ad86651a2a033c1f2887283c7163461c82e904562d641408c99066617e428981c50ade019c18981b704c611842448539056e29ec5f481e304160c9c3378dbb1bee25920f1ca7b0b1a08ac2b781e3178e055c29d8d8d0dce19346fb86c512c914e62c682e9045616cc2b7881110e6211c1598dbb07ca0e042808a7b17d20c9c06785390c1d0c4e174828106660c4c5f28d7b856635ea5accc39193217e403382dd0afa323c5ac4e1987ca045c70c4b59862a048c70d882513560adc08e82ed16b1386e2b7822b05d2163470d82b702262d6270dc84710e60f9408e8e199c2a37b2653c4c51b1930e60338c9912fe09e42fc831505e630e42068947044e15dc41b4c39891a20dc09189e5022a2d1a2aac517098e38020f8c6470cd607c429f816b194d0ffe2628038837308c40dc428d8a56166c25e421788820ffa0adc2e9056636ec19382170c5e08a42b7815a819f0ba41598dbb064e085c70c858d0c5e08a42d9856f09ce0a342aa8c390cae1b9c32980ce9c3318bc15982290ade0ba46dd8c4d064e199410b815b8c7a196432786c5019f091c067815a9c2f17dc41a8e19058e0b8470b4e198bee0b844a2880f056e385e2fb8281073a2f5270ac5b30d521abc36e8d1f09ce0a5a709c2b304fa0bb4706c3291b771634159822904fa16cc338866f1a82198c2738d149a8315bc6dd415b8b1a36340ad8d408d7b0d4435e86789933019c2fb812319320bb47058e0c89db0adc43841b9837213b20f3c4f109f2079a64cc1230bee20d44be827913c6045423a8bfd97fa32645aa4e1184262caa0decd9b189905560de817902a9383e017802b03c1383623a85ef16b9382e089811d10e138261f28e05823a0e0420c4dff82d612f26fec2b7056a1f826fac0191be90f661ec8385075937d600e812887b716041ed49678b1a259a6c7cd71190533c603d8509039909560478142834b110452c406780ce09540d24b7d841636c22bbc57701a20b1c5be4c7f82d635025eacb85091a2faa083c1071b1d09562f7825497a306ec11782d70301095612a8bbf0bee0a041ce8bd0977f0b5c5df4bd188ea2fba575c3e50ff30e0c22c45ed8a3633c22f4c1711c0d0e8e263853e873b09e46fa42558bee0954447830f17a9095663f83a30bee2f542f485ed061e0a9412a87e110f61fe44118279073a19cc196439d8a3a191c33586951bfa2a2212ac5b904360fd45e8848d08ca2ddc1ce82cb153222b4098827915d609545ba4bd197a20b2c456827916fe2f2c64ccc8300b6042a5eac47517a931fe1d185f718fe223c18781bf035131fe1d185ef035206fc10d8c98874711d41d1829d17ab120c5cb43a38bee0e8c24682e5045e312c447821b18fe2de21d1c5f705ca08bc625888f04362f521cdc39b074613ea6fec16b02e2131425e887697ab17bc5ea4c4b861e312a0d2c1a51bf7340c2fc4ded87ca34c26cfcca30ba934c61c084589a0711d46644d0185022e12664c2db04c5184e309806903cd3316057808695b7144468142a995b606020d2c1a500ee17e2031cdef00c60aa264dc019199132665bc848d17a92ff608a8b4c834b069416c85f8834b019c0d282e497e701740308148976f162c22085a89713131464d41a58b962e2414e81a496fb091c194864d0cdd06961998281034a21f45db8a5e834b0a041998b7d05020ccc0d287e311b62ede08a8b549713172c140833317dd2df653f8b8a96c311045d24a7f9862175605981488a5f2e241908b7c899329fc53e860686f32ff458183fb17e5019e0338dec866709f413c8936846f0f9422c41a584262f2a033c06700ef11d413140678bee0de40df82db05b2172c285857905ce16e41fa82351bde018c11b8561055e2d8403b85350a5e06940ff806700de294c09080ab003a37f203bc4fb0402082403b8333099217525b0cb61032a12d424f423785b20b6c17385f706f20fd42e58236834b15e42858063034a340464c42378af2142c0df823500c617dc23d847f046d08d611a8d95055d08de0df850b0af216e46f78031046e0abc2b48d51019233145db812109f601a46cf42378a1615e46f78567046e34c429a852f08de096421e80eb00be05a426a8c989a6300c40df85b909f60ccc1548d2b007e34c21bcc2f705e623e2031cdef00c60de46fd4dfd9b3e0aa26fdc169093d37b66ff82e71bda37f45df8dfa9bfb17e4173848308f611a47028de31bf93816447821b1c0937fe2fc8dff05ae37ee140848308f611a46fd4e078b12145c26384ad0f12169a6ffc5f91bfe223c10d848308f611a4702ce0508822df2702c2f71239380e28181cc9c032a246708d8c9bff0b9c2fc81bf07ea120c23d85e708d237e46fec2811bf70bcc49a89a304fa11045c44df98b0208bc04d83f3055d37de2d883e50db537d613e89349be7127c62484a49be30a1c12f40a98152088a55bc56f156d37be25287ed02d112be68d84ae9bdb) (q (ReplayFast.packedGroup 6 0x13226e1cd331b8538361f18e0c82170adc2b783e5021506f615b82e9022606f2270c56f09c1383670685518b66198c2a84e258bd61a9a711c527195d388637b8c3b0089387e28c84ff0b1d35a613e8d689b5f36bc37b4e1d859e1702361c2c50d85350663086e28a930bbc2c385af04fa08a415985491a8219943858dbc8a93139c2a44e1b98c2165a684c52705f20b3c6848cae9c33141c166858e99df16dc2998cee9c1b1b9c25c4e0988822e9a6fcc115169d042e08b810a9b93044c5a74bb5976a0aba6dfc2a109f515462a886da89c30f942704dbb85da0a4a37dc2cd0df5361e1c1811d05da10626bbc11d1bd930e633a8c3897d30b645f4410b8b661634174822b02152a560988a949a6b08b467686e49a1b0c3c5424ced8b1a372225dc52b09751cc62898730997715e428584a4994f06bc15a82ed1c1132661088c988c5f09f43174c998a3a1502632c031005e129261cc2f306592fa61878de28b5715bc31b864f0b5616a4262854b1a6a1272116c58d0459287e17985ef170d085e1f1821687fb124c50f41818882056c0c083fc89c30ae417484e097cb194c38146fb85e21bea5eac2c9059e20425e9c1ad041a33c2042c06b01092f1e15c85ad05d208ac2cc8c648d9308ac2b986c8976b06ec172455189ce154414746c987c61b225aec11d022621ca0d4c2af035208bc172463582562a820c0c4c506761272033c0670b7617e403381810c6a0bb415c85730b82185c002499182261b12364c5990d9118d60c082ed00ce15cc0c082b909fe16fc14585ef08ea048c37b86a50c2e20740898b5c8c2f0ae44c84041807e010426145fd82e610d631a8616829b053421a85fc8747145c1d149918e0619d4307c279065113862c68d7683030604033860f09c124ce23489da89c327844bd857310660b3c2e086f719d21bf4327827909c1244e2d186fd0b81183e0c080670c1e16ec48982e513220a044998bd496c309e425c4913845e2ed437b8ce9122611a4625811108ea120c23d859716c2292a489c913178b09e40024913976a1c0c33a86f719d21bf4327899109720ca448982f7123d24ce13e82791265244e17b891b08da32544894bb59322317a4d0c7030cea0ca24c8c2cd059e1f7a4acc8d7041a247a307c18100ce17bc5df85730c1e2efc2b983f504f234342e086fd0e02193c30f84b91321183e68685c10dfa1bdc31e864f19d2183c5df81bb097225624c8c46919da219c2978a4a92b324cc4d38821134203442368247132208945da8aea8b4716342d1460f84fa24ca2d1c2271a81026e2c0809a8a5f0454099418180ce0604307827912f209e413e827109fe15cc5e2852f0dfe2562297c66b04e209f413c8bc507ea17bc241847b0bce11a429785a2895b145c26385890959168e49888f1037e37e2297c27103d608441aa821b0b4614bc5e94bc5926208bc16b816e8c1f0604033860f12f211a45e389d88c1f15cc307846917ca2f145d988a697cb11a42f78bbf17ca2f1637e864f17892f966cc893092b3170c5d9895897970bcc5524bc789a21a3c25c4aa59766338c5524bc58972267a4acc2cf0f9d234e28784a08dc32f14373460f89fe17bc23a84690c1e2efc6c386fd0e06193c33a84b90dc2234a307c58d0b5a0a045e386fd0c9e12e44ac82c90c1d2f1e27f8d8696b30b3c4b3c2f30651183e113860e89c312e44b341818302019c2b984ff0b7a1bdc67483e516b217bc23a848308f6114c2708bb71976168c5d24bb786422e5a5acc0670ae613fc2de86f719d21bf432784b908d611a464a898c8993131c2c485a68303019c2b984ff0b7a1bf432783e504f212e426481810ae613fc2de87030cea1bdc674846b08d2325437088c894fb143425041818ae613fc2de86fd0c9e09e425c86f719d206044b3c46b08d232544e34181822215cc1f28bd108ea0602264c4ff0b7a1bdc6748454830313fc2de87030cea1bdc37e85ad0b7609e42c6828114fa13244b3822503020b843ff82cf17d5060608881bb055e060417382b106512d561ff8d8c960709f417b8d4695c7131c1aa4aa5859a36fa370c2cd042618c61798326885f0474575437580b210ba1acc0bf01c1001e3198006868304746f68d29023502ce1e88ae280cf326403380b313d621f41ac834112d90d6615b856f04fa08a406882470c9633a46318a5f07ca045c1ba4341816632641a0887d06b2118403389eb081a237c4d982b70c610d660338c99016627ac50b887d14be0adc08b83590d5e347c4d986c585d23132318c27905d2366c6a1460f94fa35021a0cc990bf1007e00f83411bdd056e2b7815a8a7311642758292897315bc5db40cf8a36033a24fc2b30d8910d6318817286b3045c6f64313958e2dfa0adc58b0dc1033e1e8853c8167326403380cf016625fc457882513560bb408b8213056a054c4cc40b3819e019c05982df019e32642fc80670af2056a059c58d019e32642fc856f00ce15f40ad82b101660ba470887e3045616cc46d83e5022e042e6268e150cca116427286dc816732642fc8067019e15f40ad85cb0b9215bc08582f31176084c13c8bcb05620c4c0ce822301662e2a085c0cf1932019c45d82130bf215f40ad85cb0b92078c1ac810b16fd0c4e13c83270ce2127c3278ca683c730c425c415b8b1a15bc647815b04560ba470888c70fc6) (ReplayFast.packedGroup 6 0x20c2370c57f068e0e943f683dc8dbb11dc09189df1bf220c2329c1231c9d192e1c08a748b5709f42b885a68b47084c270444985f23162223c5ff0b850fde2bc83398bee0ce20adc56f09fe1b840ad43a19ad632f21cfc68707750d6e17d8836862707640ca430d8ae218f43278d7f17122f32116c2db0db9073e082835a8327331418940df84f215bc5ea82b101be13147338d8c81bf064c06f8bd50d8a251c1408279039e30142e58c00839f0b6c44d82b104f20c34285857912da131c4b4822d093a0cec40883f5129e0cc40e7895d088216aa0e7c07b0a12073a116c57900ce0ce20c9c0df17aa0ac42b78281032613141168d7f061b055c655422d844e15bc1fa82790b1a192c32986f1045a019c5418a810c0e0fdc582843b1719064e2b78d8d0dce193413c82271bee16340338a811b6d037e5ea8067056215bc1fa828104f2037c4b787730eee204470e8c030dfa1bdc38087030c9e33a430f86751b1a08b4223844912ca1194297839107f62fd41d0839f155e2fec09580a1065e2bac29d81930619037e06f822717aa019c158856f050209e42d883e50b4621fc6fb8e490c95168e2d8856f04f22a0448940df80ce2f5415882810ade09e4530887301be387454085a297ab3784033828104f22fb45ea82c9058e21fa5eacde117aa25ba6fbc2c719e536de6fb8872888706fc22146e387ce1b8a6bdca69068e36da5aac4c5195523865c285cb17151b1613c81bd035623846bd82e916aa21cc08e86c496ab09e46cd48e19c1a384c5aa8e310ada2382718c1ab1c621f8c160887e96ab38347098e31035621fc2b68d250dce2d52709c45f081a38c40d5887d1c221f8a706c10b035638c44304d25857234926feccab032a12f2470c1ab14ca38444704d7d8ada08b43738d258cc617fc4798d14989f0c146274bd385962f4a00fc50d003d08d60e182349a230ae46fe4d0f8ae6248a398c5b50e61310e16d8d10985b16e461646dd8a26174226cc3e51a1e16fc26c84db0dba1aa462144bb8b3612ea273c6a90d5e1b7468f84e705290eb61e783ac8583141c16045ed80c217b233ec11316c915f62be83388c2f142c63246058c0a0a3a2f6c05907c11546331842f83620a3a085c42f0aa209e4174810b0cfa15bc30b85ec8d7700e42628d44885f0ae415b810b0cfa398c13c856f0b1a17b421788528bdb0fd42348a4d1afa12e434786ba89c314042f6410b8cfa0ba42b781ab021639bc530410b8cfa06ac270810b10fd10be1f2842e8cfb08ac2c6827905d219f40d580671c2639cc70684691a4939ce15b82b51b2631043ed4e13835619f40338a5f1c22384c734455187ca0ba413c856f0b1a08ac2a88e718cde0ca2736c2b7057221fa731c67d1cc60ba42b78e6d1cdf0ae430bc6170b8139b60d5846b14c139ae3f18c41102139a646d8c4112c9399e3788e658cea259a731c67d03560ba413c858d0456398c1588e0d1cca06f44394e6588da3492706c56f1c19398e0d58de180ce31a2692c1bd10c519f6174856f0b1a19f20d5cd250356378472fc07718d1395e15b82b31009364e15b82b3101106ae0d58c9d8572395a0d5c7090cc609e46a181ab09db06f43f041ab89da09e472f870b0c9e378401c81ab098a0adc6c6856f10bd13b638486631a8613b46fe8d930fc1313615b8c4c89db13b438582791cbe1c24665864f1bc200e40d584c5056e36342a28c5303a62112276c2791cbe378427681ab8e2219d43848663060232740d583269cc306f443d4e5f9bc2176c14082791cba17e45f64e5d856e0acc40742978cc6332c14b4e5b879e1562344c57f11de0d1c2628689081d38e627a83ae979b15c45e6468b8b6606bc281868a9a83350471c4dc19996115a620c5131881313e2fa8c4f1b81396613c826a9caf16342b68dc29cab131c33c4c4d822e3132729c1171a613786158830104f2378463b4d93860231346c9811711b138e62928cae9b8708ac1808dc2977306dc1014b7d977219a20d5c1ab16f906062b781808bf70b0c71c81130bf52a2e1f2858d08822a2a728cd330b1d137e1f284de9c9f04545b34e4d822605926bcc1150b2d0cc62cf833099230ac46344c818b1a110464040c5818a03c2160c2c10b8a3242217ce15085d137e6bc84d909be36bc2de4dff8a56166c6ff4e1b822a386c2ee42178ade085a260c4ff0b790cc624e83310981392e08b84548f0b0dfc29e8785076d177e1c185de9a1f1bf437b86dd19d2343a676c0c701e112be25786968d930b0c36446ed99da1bb260ec51915a50a5e60e82969c932a046764cfd8c96091a545c0e7022a33f454584549c8f0bfc33ec22b0b660f9408e8e1508b2139627584e50cfa1ae26bcc5ad0db61b7438486fd1af1385617f822b023a3852722c4c70679390e2c38cf69c831a9c6308cbc87c7146465e418187c60602041c069010538fe04482089c7b16fc26d82369af335e42de4dbd9876318c6de4e3b8d6a325271cc2c30b81108e2c5844107c6348c32784230f0a056a2efc3510bbd38de05380929c6b0c545cc4e3389d218e2361c27d0b0e1b0a718c27903791bee67186fa9c5f0be4711410d821a2e7a2d1c5a30df9355e1068d568d83124c29181710d8138b60888dec98e3047463884549c570c54606434185da0d0260bcb0b18560fec60b4e2997e2172c5f74e278c9e))) (q (ReplayFast.packedGroup 6 0xe4c6144243845e37c2093c279064d043e2b682430482043a005c1270016105c3d486e5805e29a220bc617082e049c00587c90ada11b449186fd0c9e1b942c687908dcb1dd42c0802d006216942d3843f04e210542b38e6c882f049c00587c90ada11b449186fd0c9e105a236c02f006210a62628cd0882f049c0058bcd0f210e3e1798c54855b0b8c6ef423989fa3192094c4ff0b85002e02980510292002a076c11d0ada141453c400b80161604076802d006237c42b384710829002e02a805305121b9408182390ef2002c0048129055a1e0211cc6e50206015402982890016002411c876902520ab43b642398dca040c006800b0472014c075805505120e3c170802d005e2bb45b5824317090e3e17985b7005a00ac00580090af604a458c8b4315362bb45c385f101ce15a409583ed0e490ab608e8b42820709e413e876681db00b401884110dca14cc015800b0012003c23e8103082e159c214812908d611ec23c83a501da37c41c78795055a1cc416f4103801600b40188411020611f437280090b0215ec236812901da1e561708b910f270ae472e446d80a2002c004846d0252024c6a946e5805a00c437284110f2611ec6694793805a00c43b5c5570abe105a372c30f005a00c4372855d0ed6159c20a476b8ac2121c66946e5837e002c0048121055d03b6005805301da00b401587950ef21b9438e4425968e109458e46e581ce2a4231acaf50c6a2d32093c6e50f361b943b5800b0012049a3b5c6e50ed62a4c3c9877d00a6002c23480ed0f62039c6e987b29527014c02b846908a22a4c0858ab09527014c00580ed005a00ac3bc87950882039c5738a93162604ac38e4ab1805a00ac3bf844116ca2c24558812b0e311dae37280670ed525763c7810b0f311dae3c9877d0bee1edc391c2b90ada3832372c7b918e6185c187877d0dca06fc157822f0ed61edc13b87b48dcb0c3c0df86e50bee1c8c3be82790f6e15b416787b512ba3942639c7b918e6019c6454c73837e1ee418780670dcb14cc029805100aa015c6938c731cfe0822303c6e507f2181a741c78104ea1db2740c78f04ea1dc273fc00b17291ee63dc87911cfe037a3cdc7910f72042c3cd4e7f8f2237c4362822f0f3539f60168031089a104230bc5790c2d1a9635286f718bd359617d82ed12111ace6b285810d65101e2da85b905c1100620084070ad139e673c8579106939e673c85810b760b843ff82c90bb609f42fc8e7b85022fb273cc5810ffe09f441b88330af215fc41a882b1b321bf432784b908d220b273bc81b035620b273ac71f03561c6a739c0ad190505ce0c4826702e539be29f8cb91ca1065e0cb817c9cdb39243ba4de7814e125a6d6c29d05c1360641286c5106d357e4eb86c51339094e1298280821f043c2d3421980aa014410c4cf380ce292215ec229057a09125dac5171bb92b761f6844d0af62b72322cd810e1118ee31d864483db2ed40f64c1f841a084c3b04c0587ce0a0a5f2c5050ada131c6ed89228d230d4460f431f8ada1a42020c52b0b36010218ec56d09fe14642c38be5180a0c7418f8d44980b2f942b684ff0a32161c0228dd50e1a0c8c6d64be589fe15b460285c296fb0b3428382f91abe388a492c57519e62f9470e417f8a2605fa15fc2bf00f62df449241f59a16379c0fa4925857e24924f3c381022a279a71fc16b1c7d399e0808d5a8a5f0b1c068852e8cc3149c3304e6385b2378a6b1c51305b606ec6b1817e85ab141c16a85be9b03332c1ed47f987ce1fe2650c5951941181628186050fc917162e28294849f093c20b46618cc2398c2a38d809cc732bc2a186608fcf0c043f34bff85da2ffa728c4ff0b7d2e26300870f0d5e347c1778b88866f130c25e83371b49393e2c08b2d02f6066412d4d478702279a360c1ad041a1b024f3c45713ce30ca650c521194130d62e48c350a7d0f6e1c1845684ef0bcc13b416f85e2351a083c2d717a208bc1ed816f18a6041a2f5c5eb08ad34f61828cae9a67154c2a5854505720bbc6998e511a7a16fa726ce6d106e0b3c4f64e498b0200bc016825e9be3160402a802f005a014c6f84e4780721f42709ce13134538c64d8810b13d1384e08589dc9afb0ae46be4e0d9a4a19bc307c2ed0c1d37e61f3811d08b1051e0a384589bef154c22c4a7594ea1c0a682cbb319c634120a3c6af0c5a051a6f0c5ef17513766381867513be00126dbcbbf117913e61618e4c874f13e41d3410f821e170a6bfc10b130535d64ef8982997b0c2c70c4c5985720bbc2c74c058a32161c37f86fd0dee19ac3278c3b0a7e169c1908044930f33a44c34c0198c217725fdc1ab10452f5613c8966838f13ac0e340af815e362a5c4c5e30bc2138c6ba4b598dbe3252575c5991c8d12be257842682cb0b0c089858f0a9a0592557c59117752a0e17a8c1c8997132c21346bd8b2a1af2375c6eb0db11bee37d8bb294eb19d44efc27916b125a670e895d99c62d62348c58909fe131c6ec44ad89fe12b434885bc8dd71bac62b45dd8a4a177212ac2f704a91bbe2c386ef1c85244e37f866b06a920c62ed80668733042c40e41c7838e0e623bbc44116c9138610884e08ee709f43b946b58a0a152c2a186b503a51dce17d8d4f12a51bc628c8213059636d2329c9df0ca611d432988310246045436ec4831699194e4ef86dd0ca6) (q (ReplayFast.packedGroup 6 0xb6005805100aa088430b844d0691003e4898d98801b002c00483730206185c3b187610eae1d542ba851b1bba1cfc22682e103cd00260068373001600243ab87ad0a3a185c3d78505020607c401780311b32084437f866b0a7e13140338cd10f5500360058051005600c402a800d001e088411e400f86e600243d6800d00a2015c1c883e1050a015429d8417001e1352006c37300121eb4005875704220144005805504420dcc028805707220f845ee4009850a00b400580090ec20f4428d86170ec61414081800d00aa025437f866b0a7a131414640958a0a365a016c00b00121d841e8851b0ebe185c0058be50ec5002614281030c2e00243e2857508d21ef438287c08013014402b837307220f84004800b012a00bc1e8802d011e2b3a016c2410016014401680550442084457c42418206002c028805504820eac110821117910eae029805505110dce235828583e21f1c30b87c900161d940818d990dfe19ac1aa84c5005e00c466887b8843b04fc58b41038c2e002c01780310ee21d3c3b784ff0a3a08443b382f10ada040c2c68aa51a8a0a143a0400f80160034007805704390d261708e0e8613002c60f82110e7d0a360bd828c8607002c0d881af0e7d0876295859b08d20d243f741f18c2e07c43e2830904220dcc0f8821d06061d342c381f10f8a0c2429386c31c5e1dc438685810cd60ea2181c1f100a6015470783030f320b5c3b8828904fa2f3a10ec0510016015410e81f10f8a0c2401780310a1e118c25284a10ee215ac2628ce70f1d0ea6017803118ca128c27e8de4871b160462e43738bb617e2181c58705620c240f883030362388c38486630526044c39b4309801607c430b8762840b00bc0188a7c83cf145427f802b005e00c40f081e704160eac1e78373098107c60f884290752081400583090ea61d441808c1c861307c410284ff06121de41fd82c30e310c2621483a9061107c621483a9089a0e340f883090e850ea62b5842c83e308141c6820f035a10a427f8519005600c418482f917660b3427b8e1919b21bfc1e785850f060ea40f84309840a0c2460e438d840a10a4226838d0a32002c3ac87510e7e15cc2c98cbc891f15cc60e444d80160144015802f00aa14540dd822103c910a621482f9040a1134247877b1c42343a247c56d183a0812226c38d0ada081428c8ad30ef910a6102800b0eaa0e343ac8d0f0dee30ec6f58750842f034410b43fb860615221d0c5ff1ca10e36016802b00620fec208838d08f20e921c6c03107f60e341028519005e15b421483a087f715fc226838d040a146422e87210f461e842c882cf19f50e3664286f718761bfc335820509fe1464017803119a215fc63284c5089a143c29f838d041e1d241f18204871b081428c800b0eb6192c3ae4205840a1dbc2ba848f12461bdc61d800b0ec20e343c3420580161d8429383fb0f6a123c2c0844d040a1ef22a4c1b10cc1123e1fd802f0f6a29a43d243fb87f615cc005875105f2161c71187090bfe387438c43fb87f6123c3b682c904e6089c4928728891f0bd42c985730016014c028805500ae137c113874f1a120d721fdc5930ae6002c1fd82430ea6342438e43fb8ae60fea244c649098111b617a8213024a37aa216c02f0062143425243fb8b260ae46e143f9824a178a1bcc0d116090ab628c853e847b2f641c98aa88473146454442058c961f02005c00b047208142b68bb30e0619d4166823d0f0e09e417a8328847b01540298287001608e4102856d17661bdc61d81c50b76176c0288519042637ac2fc822309d22f3c3bc82430205081611c856d0016081411e8a830e8508f63a582058a1e0ab400585db047216ec2fc82050ada161c2d78053005a00bc01880550942118c26282890ede09f458285a715022fd45d6823d0c0d0ab60db800b047215b4015802f0062146427f850f03ca160c10582b11ca21bfc335853f098a1282102c239040a002c01780310e8e1ed418e8285898a234a11cc617050a00c43a6823908c61dc211cc00b050a1d3401581b704721e9c28a802f03ca1f1428c820b0fd60ac4216878e850b002c30b82050f6e071414287990a920ab43b842858c2e0a141218770850b185c10287b7038a014c02a823b058a0a24172827d0ade002c2d7802d006229ec5f38afd0f1e0fec1fc8d348473185c10287b70ade002c2c385af00a600b4015803100aa1e3c4ae82430ee20a147408239155a2a3c53383f907f61bb211cc2050f6e25741218e8100aa014c1428771005a00c42368239005a00c41bc839317f2123c601446d840a1edc4ae82431d02015402982850ee211b41c9802d1a7e2c042448b0488db00b401882399a7e2bfa102c57f047107fe10285d303fd08e60058239089a11b43b4856d0dca248c60286fd0c9e36343bf46e58ed215b4372873117651da622686e50c2e08e400587c30f7e0f9c3b48799056a2e2472987368ed3002c30b846d0b0e1e3c12182f50ee217846b58bcc8e6311b40058587005a00c437e864f0b4a169c21f8271082a159c7248e82889b00b401883ed089a1052372c617001600bc0188cd10afe1294262850f0e960c743a6423980161b9430b857f0f4e08e43d18c0518b61e84233879c8743161c0168031082239f421f87a107421692392c2270489185601a8614882f00ac0188ab51832) (ReplayFast.packedGroup 6 0x5ca1b1c56318520d8c60d456386da0d7c610455b953202845bd41a3969e2b3409c8b24833b06740d180ea8aa313fc2b68e6e8a93084c108888a8a87197c357453184222212269cb9306462e32101c1c100e6080a236c0f901e62c82213c433062509ee2cf843c84d709ec13580f70b510ed6096812f15190e2e6a48aee8663109409e813b1571093e0fc8bc0849706ac43e4237821621220b3c1e70496059c0b6c1ab1041059e0b3824b02ae079c0b685190f9e06bc15a8236849705b4412824b0bee3102125c16d1042055c0f38543044a1f3c0d782b50c0905b6285824b0aba05b40f385f70d8909263628824847b30e436b41e7845e079c41a88130a861574419823d106e0ce42fb8827188211ac3e888290a360f4413c842d04261b5c33a8c91064d08f6117883303ce20d440985430aba0114385864f04f2142c11e882b0ade12e46c684c9105a13143298cab0662092c647423d88be10342e887d1056211b2119c27908d9079e117881303ce20dc2c9854304661bdc61d8cb1106508ce117881303ce20dc2c98543044a08cc415823d105d08ce11985670aba11745348347049d08ce1178c85104d079e11788130e3e150c0f38829071614c4419856d04f22a943e882330d4214742a442338aca14220f3c2490bde092411788130a8608cc2b0822503ce1a84299846901e220b4417859901ce0f9c2a8842706960d44419865309fe146c26184d302d607ec2628d0b1576196c1da8dd68aa3089434d865f0579079e117823103cd07d60b8835103e9079e0f5881308d220bc416808f0b32039c0f3834b06a2359c3294249845e204c12486a108d620a441985290a9313fc13c82110b1a15b46a286fb098a391a124c5610a660b4411785db1026150c11985670aba11a4033847b08ea03c4416882b0826039c13c82491661150e176822f05e6204a29fc11d19d2318c29c45278426221a290c2db080911561f384548a1306dc27ac50f09f50e7e05e834283eb023c2948d0b03ea196c275839e89bf15742b3840e89b316044d64291859e261c37b8290866f0cdc3ec419b807e066c03244b5845606bc35c4301905e0c0440e44ad96a22d8c29d8b688953114c1c08455022a209a0b1c1f902c613ea154c581045e0b6415444a38bfe3572250c0e7057911461e886ea852f0a5c32b444d8ae638f2223c5f70dd1110e56c87e6883b36bc6ae43fd85e6089c2d883e701ce1b6c32b8d58867b162c652864f07fa0cf420e85a4885f1bdc6d341a78342069c075442d8a1232b21b0c03518a20d84254442985ea233a20bcc3b1c850a4e0d7868b0cce0a4a200c213041a243a072c5430a960392148c5c30b82135c2a18cfa830b154c1484037835e14641098e331c05001e01b800703090fee25a8c7487c3036c00d8168846f13a431c823683770a0471441078a1e06ec16b8bd102ce041c309400980121b821eec00907b90e2e004838a87a7002459c42a780120a9a1d5c00918590ea60048d2a870f00241c343738012190a010c009004101960048064869316e409143378faa1f7412f87da81cb039422a43138abe158c2ad8cec861315e40b64303959a04fc59242fd8ae625a2175c5ad09b10b062b985fa838f13740e342bd8b1a396214fc5731c750a3e2b98b58851b16e422142858aea0af213ac4f5066d09be2928d3c84bf148435e425b8ada12b20f4c0ab03d106160c2871484ab118456d42438b022fda120c58104b507ce2d881f2847b15cc26f42378a061f92110c11504a908665db8b7e841f161c6ea40b38a0202ca102c25706250256167809483e300241a383f10c860e1c03e83ae83cf0f9c213826f0d0e1a5a0f0cb3d02722b820d8c2d904c502361bf83d3011a0ee20bac3cb078a13ea080c2e305ca0a7c075c58104bd031e08080eb01de10e406341279a421b52081c10908021aca04ac2c9059a1f3202dc1ad041e1a5431d8cf080af16e411787ca80ab017402d84d480a7162c28d8351098e0cf434283b680a3146c335868707a21e12018c64f0cb2163413a8bcd04d213146ff402f87e20482016cb9906422e32015c6691a3e1804381845909b6170a007cce918c631aa006cc4d1a5234c2005c5730dbe08da004c00d00a600ac005802d0ea60ae4004802f006205d423184fd001e0c0c02840538056002c016875305d21d42016c053005600c4004802d08c61d12029c00d00120ae4175856d1be208946c1842e80a3170c00486f70e06318c33a828f064e08941388e48805b0144175802c80a300242c0820d001a0b34283802b0f2e14741d484470d9900b6006802d00a20b043c340518ada0032016c02f006200242c084a3098a083400682cd0a3a0ea46ee86cd0a8e1542015c2430011003e0058c1f06121d2a006c0090486185c3cc800d005600bc00782b1056a07843a6400f8c2e1e643c7800f00161d8c0d88d1518c619b417e8126801f185c005876304221f12006c009001a00c4231400d80160862004c00d098a002c02880550442002414281f100a600bc0188057001e1d543d2821119a21e7c0338469051211445ef400f801a1314102400d8016014402a82210012040c0f88053005e00343d2802d0e96307c1448a6904fa02543da400d801a002c028805504420024081861703e2014c0178211001e1e9c53482890f6e09f404ac067179d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea62b684c10dee30ec6748e430f4a11ac23487a7822a11541ed8457070227c23d2c11508aa0f6c22b838113ee119c50647a3801e10ba35cc6b91c86282c38483811b8117ae2f583db07a2180450c870f008917ae51889f50b0e17aa0c7c115031e0f6a254ce4b0951124e24980048f4324c40b8895e8f3f21c4422864b10d11e76669834c8a3f147c6a6479b903206ac41547998a2e39123cbc06710bd1e56430879181be20923c7c2ef102515de11382730aed105e20b86f683b71d5c0ed8d4c8f1332e4067478794160f4451341a5834a292235acd4d1732029435a47859a9a02941ba477380ce21821bac1a301de0dd4078476f862a0cc235ac2e70e91192613e87728c0b0acc3b7400988ba00222d7c5f70c9100de15a80368b2b32cc35a8cf6895f18142d7426b8b1a09aa1fec59907f90d8607b8360833b165425740098a1a0022054c19d01511e0e51f8a211486097c51b4433887210cc04d45eb870217aa3c0c17502e5104e1b984128eff10e42b4413996862b0c09c8b1886cb0d8c1b28409086110965c7842516351df607781a28eaf2e4c3ab8af680c301841f04775822a044c4f041f983f205d21ecc4610a220f623abc12d169d10562bf8414896f0ccc2c3836688db16e46df436d84e6265a1b4c27d0ee90d9e3ad83330eae1b920e8c46d03a203dc572436586ca0d9c61183691821066e0cd84b700a90d961b5836506da30521b3c36706de304a3b8c2c70ee11dee7188a448ef30dac014477584f224b23b9c279125d1dc615b82cf12891dbe2c3827d04520bbc6de8c768edb25544a0810b12611da651d810b13491d46295859b0ea11d763ae88da8ecf18f4079898a8e9f005c00a874f01c11d9620088c28ec7083446a476180ce29023afc4c7036709e417881b28ebb01ec509475b84fa09e44984759859e27ca3abcc0107b50eee1a886871a360eec71f8ca08eab267c0858a328ea73254300870f0be51d361c18381136d1a6e47a85aa8c9b0c3438545418216263a155c52505550fa60d5899685770aec1f443ad8f121322155c11707060aaa03ccd850a8201e41be83ac8c93019c52345e992aa310446643e98b160fa2006c117001916ce7098a368abb2bdc34d8b9282632acc603813116150036174800c89cf35fc4fc424585d20912148c59107ce0a42122c56d04890aae15b8b891bee0aaa249c2cf0ab9107e534868902be07c21f5c5f30c9227ca122c22b048a35f21f4c3e7022e139c3a641f18a2a07c2122cbc71a4a107c32b82bc836b15c42aa41b399be151c2f44007898e162424985b30ae209f411485ab0ea6381c37383e907d6198c3268295048a06d40d980068ea715c46e6475180a21aaa018c227006114e608b8185830a14e2132c4c904ca0cf23a7c50d0e9d05be139816e8e4b09e416385710e490fbe30087010bb10cfe1f7833e8e9f0d1c2bf8dee80a3140402844e7845215c42d984e68e9b045c3fc474b898e15423a3c22501d51a6e0988aa28bc70b6c0bf42ab85de0aac2f143778d362f5a0e8c46d15e5066e1bb81d103350efe3a38ac283d307a400c83be8e932d3c566813d17311d1e5a1813d170d129628784a48e8b157c20747438b22164c40d474189fe140c3f0473f898e194a39bc10b135d1bce37988348e6315b469c4729858e1dca390cdc510091c765918b9d08422e9235cc5191c8117462e886b88dd71bac08d471984f210a238ac9eb0d8a26ca125c83304962082379cbfb10fd1bb617c8d4f1c5d086610c8b8a813f2dfc04f8aa08dd7199431e849e8dcb09e413e892a8dc327b436289b48abb327c6334407845608a44984303880e0c0c170434389fe333a09fc343027e04ec09e8aba827f2afc09f8b1486872b5c59b813916bd0c6e14d831a8187030c1a1451f814a068a25acc0d167a04fc57041038206157428f43ab85fe12d2079c2c719f1035607980d485470a8c1d545298af230d20b2c30502c907ce29481f28d830bc436046db8a2e2f9210ecb79043a2b0234dc69b1815075e17b8d6480d701ac0eb435b85da0d6a36bc7d103561f3a016c02d170515961908c0c83af075c63c451f8aca147a36ac57f1b5109766588cb70559059e108821311110306060816704b91b0e6d585408d7f0b8c17081dd01d512960af84a48d7b144c6dc44f389fe1404422412b96ce2c2c0958ab2860f17c427941f5860e07d232fc4710cbd1ae668887d1059a20d20ebc51503ae13ea175c57305d51ace59f8b2f0a762cea34dc53b181d1a562778e388d1721141e8885283c307845b3468583ee1bca269c4d31705199e5a78b2502762e62330cafb161a14ec583465f88fa190e23d8ba88c7727ec4f789f904be27f231ccc2717c214ec61741db83b6331230bcb41158204e458b4613963e2b2409c8b48835306a41714607972e2c8c09f8aca8c0b0e142ac45af94d216bc2ac45fb8a2e146c42745d1856e0b3c16588b88b5f065413a45a989fe160e2b686be8ad70f4c12e43b5857224f21c5c38b076a2a54574451f8206093428f412f97222a840978b4c83bf2c8c5cb813b169900be034802e83ab07540ef451f8212147a2b3c57f190d158e27f8ddb0aea39422adc37b19fd028e2ad80a3013e2a7a279c2a30ad10e9e27983a6884b04ec5a24331884a0cc455e813f161d0c0e14c856882e70c0c5cc414b8296) (q (ReplayFast.packedGroup 6 0x59407680a30052117408a846701ca069e1ed85971441059607681a7014a05920d3c4670145067e2608c9305aa258408388d682cb15b40b2819f034b105c67a419f9452278416183ea82cb02bc08c4143860a0b042b984dd09c60592076c0a3005211740768a61149233cc2338a31022a325435786210c5a14bc4b78d3b0b0229842338a31022a16e41178431136a0bcc0a1808916e503b601480a301da062e2228758829b2d745a740ed88ba119c08a80ed028302dc2cb40ed822a288c059c759192e0f6a051c0290bf2117405180b301da28fc07cce09149903b6059811501da28dc072859681db1154072c601175502ce052856d015e02cc52540d381ca331a051c45d014606945d340a3814629047048a4e8147028c05bc6010e021d62059c119147a048c4f084410cf902be20b84c0814b124c08a8342814704542cb8455147100be17f86c8805300a4234802e80ab0ae43d1402f805e00a402a80af08ea0cec23580a3108a21c443488351c16214c22a86ab0cfe02cc43d40a381460294421833d10dd02be23a802f0052015419d811908d602bc422887110d2214c059867b0dc502be27980a5814a02bc18f8583107d02be431825b10790296235884d04b620e2014c02908c9028e27f8505108500a602a80290146119c052858910e220d4429858704dd0296076887e814700a402a8d81029a21144388869106a0f9c17781d318c2254a046c82f193a2072014c05501460fd4057841b08ce02942c380b7108a1ce439a887110a6208c2928a5106161c343858d410d0e196432785450aa6023413c84ab1b1a09ac134836f005102de052858705f6178439887090a0a13342ff8bd113e60b2440040a590e621fc052887c815f02bc22980af0e86034c05b870919ed034e437887b180a219a014c18b005102de2ff8c8504c9028e05180b70502119c23a8111096e2e3205bc055023202bc28c879f014a0dd2057c86b10fe211c3838872814711d401780550146102c20484750516079c201809b015e046405b82a1177e034c0f188ec81a7100c04d828b03ce11d42dc840b01d6126c0698467087205cc016ca6d0059034e23785370f0102de2dc849901f2125425880eb00ae11b4063846f078a05ca057c119177e0a2c0f38a85071a0d3410d849905ee0dda051c28b03ce16e4204840b17b60e341218499033e031c6b98d6d0632362c083849b03a216e41fa81190446198435980a3006a02dc05780d306ca0d8c23783bd051902be10a84cf17c5015623280af08d200bc02a812308ea102c3c24055805e02bc23584750812100c20581190f0a0a0c29b8d2702e629b4529805511d903e60d38c48815f0c1c057812308ea0c045a740af805e0c1c232811908ea0cec1fa840b08061024057841b08ce16b417d8ba3174e2bdc5de858717320dac07c87090e1e1bc42258ccb0c561a7c265861102822f4428f875708720c0a0a0cb9902222f6c0a08b93058e0352057c40b023211d42f582fb0f0a2e640228bdb054a1c242ae8b93199602bc6f482c7075636c44b145eb94c2296408a87a50d5e18b41c789b48b5b28645328a6114621e9433d80b2860f00bc2d684750bd6048c18345eb88ea0b3c2dc81191726119420184090bd6147c35a878505321dfa2f5c2cf02521bdc6748b930222347417d82f30f4a26aa2d6c02f08161192183c3150d690c0608a8e0b13c506762a9819c850716dc183414d84ca14143988301050634cc0a6426f9c161914137458986b61cc44a985050e1220fc41386630bfe352a076ce4d108e21cc076883688a72114438886907ce0e0422986010e1e319c411426584ca20fa266c5070a0a1f4a265c8d9078e2312222c7030cea1e6220ac3db187e088210fc4cd043e355a1d5c11508ae1a9c1c08a0a857714dc0b94265908e301441e414d905a301441b402f805e053452e887b142a0e041328a650702045423584690232115c5168a5513d21abc15d8d1f12d6118c46e83ab0009099608a8d2e829b00bc0a6886f1086099419ec4690e0e219a132ccbf10f90536017856d1bb23872017c02f029a21c419e82648727162c13c80e7099609b219ec845070211ac23488530d1621a402986e30ea221da132c87f0a321e7c2fc84670d162e8a0a6c265107e0dd4439814d08d2218a0a6c56d09821bfc33587270e560534436852b0b3611ac028884c84cb0cf4052414d95c609940a6433d8ada130437b8ce904b611ac234833c857b0bcc15e425b88ea11ac234825a86eb15b4541881c867b20e4371883c84b71c1c18f884a814b11d42b684c10dee30ec72188470e0e21ac233831f10a900be232825b067a2844017847508d62e8c1e88a2a805f096c19e8a110bf22e6c5d1839307a22a8c51580a5005e119c1ba433d84b6105419e43ad875a162220ac11508ea11ac2348b4f17362e8c3d3802f0f0e1aa43578aa307ce348c316839313ea35544c4433d822a096c2fc8b4f17362e8c0178aa30726286435c82fb08ce17aa017c02f073e105218fc3d11745096e3d487ad0f5505362b684c10dfa193c37f866b09fe16b428b84c7063e096c36d83a309920cf42228189029909962b684c10dfa193c2d68517098e099412d47ad8ada1304381867508ea11ac4ef8ba3131e0f444c247ab8ada130437b8703187619d4721879993be26aa2c4c5890f31) (ReplayFast.packedGroup 6 0x118422f80b300b620ec413810b1029016e059846108be016c03183411aee329c357862d023a17dc23480e118821ff41c7880681c304743e7838f0fb1018e4098469105a1b643548d2309a1016e41582ed023a17dc234805b1882018a059c115024617dc5a7401580520054006408781e61954531405b9076201440c885707ce298c2a181d2802b03442fb821501c6005410d805b10de202440e854901c1016e23085f7002a117c02d821501a2086c32880e3010e02cc1068801102a03861398dce81a317dc23086031916173c64d846b16de33ba059c46108be17dc10a80e3002a016c04380b30ca2086c140827d041a2dd2059c5f7101a1ff4059879d0b36202c2b78554816711ac2288802810f17dc10a87df0fa6021c3ce84690b3611ac3ee84c7066d021e23584510fa9016e2fb821501c6217441d8859100a206428083810b620bcc139805b061e06ec301405b8fae206440286510a3a1b0442d859b0a5637f426285711c01005622f84610bee085407180b3010e03840e3805b002a283c4c2821305e603cc139863d0ce20c9200ac0d1042a038c0e38d2d0c3a186c31f863d17a603cc47880151915016e0e385b512c22534498821300f60bcc0d385cf1a3a0444645821b11ce2a6402d80850a561e82070c897114e0bcc2bb4087947a23344fd8955042601ec0e380e10222322c10d8997153209cc0438d7116e9038603d81350c3a19fc1cb846b143902ce22f8461022a17dc10a80e3169e005628585790029018e41d87d7070232244cc401599363654031400d8052005423a800d05f638d2006c46108be003441b884710e621843b98341194e39aa006c12308c2117c00685cb0ec2019c08a89d7056e2d12006c123001a05344e1400d801a29044f282b716ba0bb415f8e690452034421b400d824604540708c4101660f946f686af0c4214bc4a3800d126d02ce05989d681c303841f28ded0d5e188461988bb001a22ba070c9d711a20bb415f401588ea00540148461042a038c07080fd10861f4c4008dc7102903f622f821501c603f443787db1012371c40e410d824a011207ec2fb01fa21742c3810c81fb1464022870919961b6440287d70e4209f4072c21307f10386014845f01c61e5400ac029002a11d4230845f0b6a08540718c690b9a03840728a0f13f6253446080d10de22bdc2c2835881c3038450940e5833e31a2071c2d918d103865018c6905b2253c29787670c35005623a81370052039422f846118d20b6c16c85cf0b6a046417d8b9917b60a6c0e681db01fa038c07081a300b200540ba809283b72bdc0ed80d11706084c44b41cd919a161c37841c7858e0b2c44b40e581ca04da0cfc11505f63472072c381022a039422b41378052118422f81370b96019c2d7819f020e255c163827d050223820cfc8d1059601ec10981a6826f118422f819f1482297c10a85010eba236c1658213034e0b644b280d1026e187433f863f039a07240ab81c7067632ea0d3ca9d198a2dda0cfc45f033e31a416c82db034d067e0cf82158a260b6c18441a78db21abc310852f022a351c44d419f93ce23420c0c817046e20a20b1c81b10ae042c41640ed8dea02de0fe816281670bb430640a3822a0f6a046c8c31bd6227a014c4730052117405180b310e22164046846910c62074268868f16c1023622e885910e6023405b86f7187617cc37c884d08ce218a05bc69918be1f6c1648107101102ce051802908ba02cc05b885f08d6214c64a86a91a4611a4434885f1902208a05bc02908ba028c05980ed08d611a40cf857307ca02dc34e8623192a1b9c27e86a90d5e180431b8d1f0e02352c73c8181105903b605980a3005211ac22e846901da1a7434981a7053e13fc08c40ed88d2212442b86e30d52180432c87010d3220643eb8a6301d9069e42584d1102d02de2b980b6833f212442b882b05da0e0c1f382b9023a361c26e8c6e816f20a44258aeb102d02ce0518029016e117442f8475016502de01480a3016e1e2c22e819f105634cc638419f88ba301442b846710920fac16682c90fae03b60838804816f00a422e80a30ee6218443e84ff053e21542338e0910d502ce43f887b1c861c246658c9510a6119c7048868814700a422e80a30bb602cc05b80ed059e15b42e087030cea176c03389df132d02de01480a3016602dc091846908ba067c22e8e0901f1067e6e489d081f31d544ec40ed80ce28fa05bc0b30146176c014845d016e28fc0338a3f08d203e205bc0b30146176c014845d016e03b4033899681db15b453a819e816f00a405180b308d211ac22e80b703a238244cf40b7946628744cb80e705e602dc48b830f19ba322a05bc2f30b32039c36886290c4e191c32c8d571ab2233408389548167028c01480b308ba04540768123169611a423585b3034e1abc3168441016d03b623a845d022a11ac23481a701da1aac35783830c5a19d410a8533061e180c69382b1037e046428d822117aa268a110c38f077626ba10ac115042a088448e838f11ed0856513838f15bd02de51b838f133502ce051802908d2045422e80b308d602dc4c68a1b03a309e417e40b7822a02dc22a4165822a1052076ca2714422a2c56f40a3805205940e880ed01460bec22e8a3f0ade119c51585f30bf22e8c52e89a90e2219d4385864f04f2363429d832c83a3))) (q (ReplayFast.packedGroup 6 0x1b3c728832307450cde7088996865b13fc2b685bd0e0619d44cb89df10b10a8e2c082a3188107ce0f9895486130c2418fc46119910c260838a3f132e255413b8a3c855328fc2ec89fa854f3034144c321180506c616c81b0850f01246ce422384220b02008c011083d07c60088412834700442b54185802207c2004c011001104e600883dc823f00441e940fb80220a9a032c0110ced012e00883a8809300441c3404180220dca010c011004100fe0088064807b09e440d403b822e13fc60486f719d2318c0c240139bb6170a008c013002200ec01e804101f6047c0d184750446010401f804b0092004c0088d510271047e08f876e844703ec2fc81a3808200ec01e8d51034504e66b182a918f2036c31a40fb808200440098121007600f409c833081bb146436140c18b223892027c0f501f5013627486cb047100fe0258049029200fc39d804f009a144c184804f007e01dc39d404d8e36088c39e85930e26013c18f82e70096013439982130a06371c12e8717098a0a1c2c0803f0e76012c00980c101ba098c285840b0939088e38d804b009a0a1c13c8a1f009a012c143804f0092088c269404f863e004c0088c7b007a00ec18f804f0e7a04e62f781a2809f00fc39d804f05b239d2027c04b009200ec01e804d009e0d74144827d02710c9617a8bee863f00ec01e80411aa20cc201fc04b0092004c008803b007a013401f873d0e66052417d80450e1217fc6cc8717063e0cc408f8bbf0e26088c109821c863f00fc18a8d510e6600fc39e82fb008a1c242ff8d990e2e01240258149007600f40268bd10e26088c10986168083012c0248148807f1ccc020872d007e09843af871a807f15b4020872d098e2ed43898517007e00ec29981b717720824105830f0e960ae438f4127811e049a183c5f70809083610687de860b1d8c48d43038422098214cc7d91c2220b2149c2b9059e204a12cc38504b109ee1d0866e84b3145427d424b9b3200c437e41d38a0216ac67080ce83371e4c0a8c1510ee220d20a8c77105920ae43ff412789c2049c28d837f07a20ee2042c085152d03961f785e4817f11dc0e94079870602fa01bc5190a06084c0d784e9056a00dc3658078817f0ae408e800f05da1bdc3638e510cd215146c8408988be23a4241857b046e16d456e80bb08d2119c1f680890b3e09ec2b480bf04c6093406d80bb01ca016402f8263049a142c2da80bb1ac60a6461881511956066c25980730661022622f88e909062b7404480bb0af608dc5c0846908ce0fb412c843d0b0a0394154828117161d6c08a836681cb0c540ef40898112117c6b182a908d215ec233808b0a16098c158824b01ca20443e682330ff9039613e8293102e20943e7851b05f60392149c30d0d9e1c2c5de884710aa168c3f1424b800a214443e880d0c9a2942044c45f0af608dc5c0834708d20224125417f8d8a0012044cadd019a11a4233817f011206ac72187090cc6117c13182b10bea2072044c46708d22b74066817f01121d3441740899c861c343438519017620a441383d111d20ee423f84830112184a0bfc83710e62154423845f0a3605fc14987e282ff15ec206817f10220ac4114857104fa003c67e4293835e0e0408e82ed056a38142a7829284070bec4bf407380e6080c04942eb84360b02151c2d91b46144c5df8bd11aa20a8a0c4c5570e8903ee0c482670c29011e1b580fb008d0b4641f811d104d0b065c1847717c1037e49b80df12ad0afe2fb845a829b141c0a6419f8b32067a14dc2cb058a0254407429785f6107212fc653139e274412f89c4850714cc168427396ba2792014c47708e200a2136c5070d6219040e541ad9cca1c420a2c5170e950236109808d118e11a40d6821311820f9c44f80e705e60514458822b0487047414b82bc828b084c04688c7113e09e40d6859901ce0bcc10888850a66082c0df830f19520804044816b04da19743158144811b084c3e98213011a22c417782b7113e110c08b88c0811b084c04687d3118a0b3c44f82f504dd023610987d3113e0234388867504e60b6410987d3113e0234388867504e606c60d88c69091a090a139c89303e70b1c1398966835b20f40d68a0d0506282c2c38a090de20bec45f80450e121c44665867503e635a4206894a83e70a0c505845f140a35e44fc41ad83e606b423589f083e70a0c50585f7053626ec10a88bf13062fa4187894b1a4e281c2b88555141106b61418a0b0bee0a6c4dd821514120a0c505890d0422260c1798a050bee22fc10d81ad0a0629dc0f9429b8506282c2fb88e909cd0a0e1418a08851b0bcc0184283907a15b41678e510e0619d46ba426f8ada161c70f409985ee3412039cbc100e6026202dc47108ee016a135c81f0216216a132c3e70a7d09863f98dcb0d421fdc12dc4ff00a9090e243800c846f11ec474422782ae14a2110c2cd1766084c67241db96ba20dc08a89e483a711c400641cd90fa219c42e8aaf10dd071e16483b4837726a408589e2834f1604130419f844e0b24175414d859a0a3a09bca3d13c2042c4d341358a822722092c10712b503f61f489d081e715244ac40e18d8a1ff2059c4010a621d9200ac2110a4d0036014800d002a016a031c8b5188224fa02dc05b00c620bc22f839910b1018e09185f71b92016c22f89d10bee11a470489d880b7) (q (ReplayFast.packedGroup 6 0x21920b7c8691036041c403816f036a098210bc4ff1b32170c40382b9020e20b20dac21910d2085c3ec85f7061e2fa4693880710ca06d440d4219842e1f642b6881b007a2f2a10bc2f110d208644358217100e0b2413782f5103508662b6830f177e201c6cc827d0dfa193c2648865051a206a10bc1071ced07ce245800c83af075c67641dd84fa1f320ebcc47017636820e3c27904fa1ff2040c4751715016e040805b08d217dc4ee805b0bee02044f4853308d627341bf83d100a6194c2cd80510cb61a5c4be812985e6039c15e8553072502062b6805b0a66179c23584690252276c49189c701021bfa094c46b00b6179c29987071392278441780810dfe1d62042c1c7127a04a4031c24b0dfa389c329405b80c6016c22d4063810a018c1f3839103ae25f441a811509521abc316838e83af1c1c031408593c615b44bc882f14ea248a031c1d708d2277403188e9139d018e23489d90a6616dc1f2882d0246045469886af0c4202140e2852f00c502164168115072222d403d850b0109075e2b6892308d225dc381867513be20b20e9c27f09bd03064be827913ba039c4a282810ae20ff453580bb188e0c4c61240818a0219ac028873f019d00de4818081121200dc480826103ae04540604081810223fc2ed806704c20546091812d822a037e5b38477169d02064828081006e24042c5826101be24245de86f10e12220c2ff82a91b66241a06fc12d120e17dc35e80de825b09842b682cf1ca21c0c33a89df11d5022608a84548103238c04489091206020447f8905025a17dc0a88906825b24140448909010223fc471827d01be1af40964151806e24042c582c91b32039437e88fb0c9e1a6a096c90705920b8473d408191c609f401b890109721b9c34680808113022448140df80fa220a044c0371202238c13e8571120a14641f186ef0e16131432784b911fe23bc32588fa8103085c13040378112054409689050bb6020448380df120a194c263866b0b0e176c11c88830552238c13081d3006e23ea0a8c59f025a24142c38081120e16d40a8870d0e1619ac31e864f12061d4c47f845f07da2b742bd80cd0ad20894045826311f60ac41268501019e238c622827d0b42091a0a8c5f3025b119c47e40df8e1a075c02240818112176c482831d098a02040eb826e811311a448440818b7605441668039110501f610982ea806f0e4401b82a900fa0b6c290837100ce005203ec03705020ccc1c8807d09061ba400a80df08760de203ec1f302462d0a01bc31f01020dc401b812300f9020618f82a90722005418485190b0e386c3b6407d811211ba035cb47025a2bc201bc5b507620b6c1ec8513070a01fc035852d00fa02040ee846104aa116c2e383451be632ac594805f029200da0f9c11504e500de18b8218802b00dc04681f3065a0da400a899d01be0b1c4b386710c7a193c6b787251b1a055c5aa401586d20a042fb83390aae0cdc2908cd3002a0baa19bc0fd024604545ab432d87ee218216ec67112cd07ce01b808d0b0207cc16c8c8e83e715f42fb8d5e82a7044c6dd82ed02a500de04684610b6a0b74196803703e6103449e833711ca0ec44a88805055603f219bc5870a32084472b8db4806f11842888037127a160464782b1046625d20f9c1f311650cb617d80450e2219d46b4879a85bb118428884d919920b7410987d7112a0c2617d8045187a35a216ec46104c6146415885871b6902364ff808d140626042c9830905ba22f4378883a85bb0b7450082f185b6340c63442dd930227fc0468a031bd61c242ff84ff181220ea046c9ff08d227e404685f714020bc44a48981048a0cb44dc830f1216147416e42f1811a17dc1788a00865b02342fb8a010ada11a44fc89ff04f20bcc1228aa51b6e26e2046c337011a27fc196846b13de03f428d89810502310450082dd00f2242c18789b8866f260413c846b08d227e432f898101ce2ccc31280ef001a17b4248432d9a4e27fc4fe84c708d211ac31d408d93fe22f404682c1043626040f18279165626e417bc30f05e62fc2178c9ff08d227e46cc82f70df90b7617889ff042215b427f82790b1a05bc5528d4505ba2522184c9b9130209e40de883a85ef1964531898085bb131401c88bc809b146402642a9881a11d462041f38356228a07ec32d10b203f4154895505ba07cc46642a981fa0ac407189d104fa0bb46cd8bfe83e728f4071833713a103f607e8a41132e07cc466827901c627443918a3f0bee17a4620885902460acc140811316a507ce07189d11c2228f207ec0fd01c721640718a410b0e07cc48b8e2f0e2219d417c82a9186e2332154c1070551038e19682a90bee038a154c34112aa0d3452082a9147e0b1c13e8d01060e17dc10a89fb119a01ec1408ac715550aa60f9891705ee25542ba82d30b7635a404c866f119a17fc18482a8869b161c0f9891712aa0b1c1b686ec868307cc48b82b1068229041a689550b0e09f4376434d868229040f9891705b20b5c51f88cd0b0e2df21a1c0f305d50d060f98917132e16341a18a3f0ada0264466834114790d0e2fb82bf817e116a0f9c1f314820cb406882be865b0cb451f41f3932e216451e85930de237ac46687110cea041c0f9432d865a28f21a0c27909fe15b428e821102de35141ff8954867b13fc2b68e5506a21adc65283ad0bfe) (ReplayFast.packedGroup 6 0x19c2b686fb100a159c3e6409590220254263880b1a4e166c187879d0502071c04f409590221ff404a880b1a4e166c187879d050209e404fc2110582328c125409590221ff4140827903660bdc1304093908a00c443d407d8986369425e407395aa12d2035c21b05820984181820c80770b0c01d405d82ce0c12023c06b171d001e1598006806b37840ef4027961608fc601401988ba0d1c2ac850d0fda04e2000c001012200642418a86803300045398090800301f46f38b4d00fa02540978253012a2e2c539812f019e01f402e80a10d0a2dfc0008ba100e60064081842b08dd0066539807303221a1404f80bb164600d45d284910b9200645b68027008e18cc05b8318803313c4277825703aa0b92000c095019e1a145bf8191013e01f405d8b2301ea02e405586f5012607ac0fd801916e2099c23c8ba500022e740f482070836129c074843502ed00061b08c51000217f2050c467079202545c5807d01762c8c1e08ba108d60ecc5ce80a10842190c5d240a186be025403e80bb164603d405c812f0562033c08a8aa1149e1eec050804f16e207ec06e891908921b4a05bc1eb03f6052c5b8405d81f60254539812f019e01f4076805d00e717bc2f881030921017604a8a73019e017405b8b2680bb02545c580fb019e01f405d8ba1024e2e941b58b2301721a1404f824f14e60c640fd81fd16e201cc27d805d02ea013c094841b077905d60118aa0825302e438e804e824f025432140fb812a29cc09780cf08d607e418d817481bb06340c88b6d040a2dfa067c07d1bce01f405d81de812b379c03ec635090604aa02ccd710291014e5c98477180d014602c80d90e9e31e201ec51b0ada13fc01e805100fa025472886ff0d0e19ac29e84c5098e014c27b87dc80fb146c2b6803109ee1f4c03e84c5098e1f7425d8bb108d209fa03ec56d09ee13fc29e86cf0c9e36343e7405189ee1f8a01ec51b0ada13fc018803d00a20ffc093853c80a30ffc28d856d09fe14f436786cd0d9617fc3408e510562193c2b68d8d0572079c1498d0d18ae098201ec51b0ada13fc028803d0a7a1b3c366864f0bfe36346cc87fc807b131c262851b007a1ff46cc86ff0d0e014c40f403d8ada13fc01e826119321b342ff84c0807b131428d856d007a014c34185ff1a4a39446cc87ff056203ec400403d898e131440588411b3223bc37b826b19d21b8c234803d0ca5014e1c184bb06960eda028c8110592158c0298794806301f4018851b0302014406e8129019e15b427b88610fc606ac26280390f2104a628d8501199a15b42c381b101a231644048107105d037643f85010a36161c06e85dd0e1a19ac385865906fe1a1c1db834b0a7a131c43b853d098a013410887e104c2208c01c84bf05ea31fc40740cf80a215b4018851b00fa140402980cf024f1b3c3278d8d1049014e2b684f70fc613142bf850f007220446cc82c90dfa0c344124051830200c403e812704c207141bf805110ee014c234886880a314cc2cd80510cb61a5c234812910d1071603e803106fe146c2808469190a1bfc37b86870cd633a41db853d0696131426384bb10ca17944364127824e00c20cec1f501ce0d440ce41298252208a0d5c5010f12343a0c0ce5f0af202fc0c0828b038a06ac0e582a90c0a1ff20e5c04d0dad06060c081c5836a116a0c0c2b1009a390c385850b03021f4416c87cd061a1f3a0c0c50b0552178c3ff830d1025043624281f281a31f6c0268872806300c442a810d006207144298855055203444014031838a214c03e85010302205c0e582a31006078c173830f04c232643af86cf0062213a0f1c5db036a310a0e5c81704f2072c03e87d5085a084c11e4181838a214c4148181102d072e0e288530a3221542fd859b0a3a072c0da879c8397205c0e288530a32215441481818302384435e87d4838b01f4426859510aa0714234884a838b179438286ab0c0215d433f870110060e5419d84630d321f5203ec07d07a221341e881c510961bdc67485e4838b0f440e2846910a9071620b807d990a01f20d8c4171b3101f61e888530362200c03e80d18b0e013472187d50e1618f432785ab098a15e46438157093e20a4661872e80fb0f440da885500fa1af410a818080fb1f5403e8c6908b6034416f41b187a2214c0d881b510aa31043ea821300fa2fa402d8b2b102d06c61e88853055204363ea804d8a06084c2c3810d009a097417a82f9042e0982086c1c503c608cc0e284c50b0e140c10985191956055c086878f195e1c3431f81cb035e204a086c1c5042608b40d881c705f60432116c1c503c70ac46348077038b084c0e285db0bf20b046188239045a09e40f1824b8baa2e3211cc1c50ba208cc3c7826f104508b610985db0bf20b040e28239045a0a6c1728d07038e2fb211cc2e710460b34137422d838a176c2fc807d1bc60ac4411821985f609ba10bc31d1046204c28182130b0e09741738e630a06084c2c382ad0d9e193c2d587fc836b17dc23a87731b0206c4408827d0af621f411687e304260b142858825061a19c4318416f90ce058e0b18e77105a21a40da816f1035058e4338e7710d6206c0b186bd053100f62ed803d05b60c1a0dac4ff085d05be6318d430fb200f6434886b0ada085c37e86590c9e05bc416881b007a363411582e90b1a132426282691bfe)))) (q (q (ReplayFast.packedGroup 6 0x862e88064802717042e185450a8e13740158294802305fc003c5f70022001c00282f304f2033c73040078022021401084750bee16dc00382e904f2012c009858108d2075c70581bd00c605ba009c011000e09e42fb847500420a043c982e117d5001e2fb8475010a004401b8013000e016a009c5f70022004c0558822802700dc1ff808500221604234856d057213fc2e186ff0dee346c3358c6306aa01b4009846b05da0ae4020898d04ca263a020c2ed09fe16dc03c83d1103a23c44cf898509f214cc33c8d9d044a26941c4859b04ea31f40bc804080db138c6898dbb0226207202dc09f126a15b427f82ed09f200ec2034007856615c413e8229000e13fc2e186fd0c7a0a1412381570afe321c23484c5021e162c02a899e800f08a413e85710c5e0acc32f85b70f1a23dc17689a90a6606dc08e800702361bac4d7866518c6055c31e866d048e0c9c066820b19d605542bf850f0a1207c403681e4806f00442fb803700b606bc109804b057215b472886f718c6344c0a9881c80b7012c17687cf0076229a025c2b90ada394438186750c1d00de01b88ad04f213b201bce11035e0ad410981531045004604285f708ea0084008803700b625f40468581009502360108e1680b71744171812300b6204c4bc811516b5016e2b682791ca23994381403793d225ec45b82790ada1bec34c80370dfa016c32789bf11ea3632031c0e7018d004601085f7002225f4002856d08d625e44b9818f10250046010801104f211d44f0883302461dd45fe401180221604025856d0042018c41782cf04f6277a031c0110b02012c27f84690042018c0b789df19c63022031c2f3010a00442c0804b0ada11d42db846903ae008407380c70e0a045462982d08097021423a85b708d2075c01085f713ba20d417980e70602031a008c0210bee00442b6857112890046042802108ea17dc00882f308d2018c025894112721c1449f40638182278a025c27900c63662008c085004211d42fb846b0022278c04580c0802300443738ccb0bfe366449d89410146012a008c58d002102162ed8067004217dc2db80db13aa274c2b6897505e609e455288b301fa02e401b853300b606dc0468259138a021406ec2f304f22a9445983ff1b1a1b9c66580a3105502e64ea82f313a615b413c8aa51166163427f851d04221aec05c40db8bb6019c2fb80db000a266c12d80fc81b7176c2fb82790e4606f43cb40cf8ada0ae46928e70819308c40dc815d048206640d340c7824617bc58840c584560bfc1f384e51bf20f9c70a40a1823a0ae413286f70b86137405040b993aa274c581893c81570bb401085f7090617bc0918301168d028626d841881030ae4176826507ce361c37b88f2802713fc009402188ea17bc241808103be120c04085f7004211ac23480a10bce16dc2c080c9172a17bc23a860681432f14372875b0c9216a41ce4081810211a429b40818bde17dc2f38469084e031404d81ec8043120c040802105010176079888f01ca017203ac1970411008605580a10bde2efc2c084750bee16dc2f38469019200841e68b950c0e02ec73381008043179c04d85810b6e0324234846b08fe17bc5df84750bee06fc03a82a103862f0410d8021071a0cd43fa83a7043a223c05980f30e0e0172055c5ef014211d42f380ab0b0216dc0648d8881570f341288b8a814317bc11782af189616042db80a108d62f02050c331018e0efa01ec03d0fad0196171805280b302842418bf30fe2019402c85d5015602de05f8c02815702ac16080bf026236b42b240ab817e04aa050c483039e052405380bf00860782028c323180500f63ef803d0c121f5201ec0510fc6111c3f0808b0fb200f419e87dc807b15fc02887e30cbe11741a3840f07e2062419f8a6907660284295807d029e00f40248e5a80a31f7c22e80ab0fc21d0447784c514d20d1c28c85871c8615b4386870b0cd6193c29e85a50d120f3c21f83f10ab20e94208804900a2058406d40ab86e211740558571013e08dc6bd40ab8fbe390c385864f0b0e23bc262837108ba1bbc2d2843f1af60772050c0a110e602ac2238870815f065403e40ab90de1f6c055856d11ea3772055c86f014221cc28d846b10990286437804d0fb5027e025809f01c21ffa04fc80d01421c242ff809e8143012c7218810813f027c0508cf5101d0286025847510122044230845f10022014721804d0e121f346658e2d0fd1027e0258811101a027c3ff80a1101e013466487cc814315b4406804b015e204204fc0e10097203404a85f7101e02844028469100e012c40487070c122002025c0950bee203c2b684750bb6027c050880508d2201c2db88030062146c19e88011bba202c3e6859b0a5617bc40480790ffe32d411a804b030a15fc2b440a1906202563fe8809012a1ffc17f822b08d2201c07383e70485025640685db0129027e40885b7098a131c405852b0b3612f425d816b013e09843fe80a10b1a09e43ff810b1c2208ac17488050f9a09a447785090cae20041be8ccb00620d4c0b18df91011027e2628811098e202c2cd852b013e12f2050c4c51022131c40584bb0b3614ac18780a11bfa019c172847508d211ac23d880503a62a12050c811098e202c0df84c5097614ac2dc84f5078600c440088ef00ce201204fc1c70ffa07ac5968cab101e) (q (ReplayFast.packedGroup 6 0x2fc029865f006235ec01c407f819e20cc2b68067006e394437b8c3b105217cc234883680cf019c233816e80cf20cc2358837019e15b424483e280b701fc01f403785720a4c01b856d00b6027c414827900ce0d6c07d83ff041d019e02d809f03ce0a4c1588037019215b427f80670b0216dc012846902de0cf4329852b18fa20bc188829f01ba0fc41434067812600c403382b90071024e23580670ada130420b80fa80cf024c235812a80b708ec0a540598afe0d1c2528185081d010604f805f0096052c029402d861e00960038025050600b42ab80bf08d216dc02081d700b200141798b3701ce023439189da80b3001c01282830aae02fc234846b008216dc0eb855f0a66197c2078da100ce008c3338481020a029c71b85d7038213ec24a85d506ee12b409d86b28083001c0128283005a02fc693846908d6019c062865f0046010408680f500b6043c263805880b7016c07c8ab701c903e608e877681eb04a407e4041808203f407c813501ea03f455b876881eb2adc32940419ba2194c27f84c704be056c14f8040818b03d42c28005029e15b409b815d0216031451a415d8ca6272c4ed85df13a504fe428887510ce059c1304025800e11a432f80bf08d6009409f85370969019e003846900ce04fa012c025012e00320aaca4b123e28a40b38a5a80eb17c4016c46b000e15840aa8c4b02ba00b411a8074805b2b540164075837e14cc2cd8075195105760aa8561189606fc299846b0b3635b452982350ff608220aac59d000e1584235815502ba0aec3a4415d9b3e001c0ae82c1017e0a9a0aecd6d017e320c0038ba8827f1d24312813e82ab055430582ae80cf167429b805f08d602fc25a8ad5175100e64b88067007222c40b189c3059a08cc4df403982ba019c0b189c30072131418e89be82bb058c4e180670ada164c49c89bf09fe14640b5815d0b1d05ae0b182f51385059e0b885230339058e03389bf0ada11ac4db89bd031e209a0aec2d3104d0566097804b00a501de439818b00ed05560df8bc08297052c16480ce816701e4115808480230044059405d809a036a008c01100b9054e0088300829f00443bd40938022024a0a5c0110f2504be008819a825700443794129802206ea093c0111981046e00886e0821f00443c1410d802216ca081c0110d7d040600881a881ff004408040fb8022393207bc011111d03d6008815881e700444be40f1802226a2077c011134503b6008892081d3004448e40e580222732070c01110e1036e00887e081ab004441140d3802221a2067c0111069031e00888528187004443d40c18022292205dc01110fd02e600888f6816b00444c940af802226d2055c011122902760088a58811b004452a4085802226c2041c011145901f6008892680f700445324079802227a203bc01114c101ce0088a5c80db00444c440678022270202cc0111485013e008846480970044170403780221742019c01105c900a600880370005009e08a80d2804b1bd404b849080472ebc56a849080070044233802900962ea4240847d00b2000c06180bb0261000e02c805317522b540018d9502460d2420d8b3d185612d45708c2701ee0a9404e836b004601a4568839f010639cc09080271616145460180b5004a013c5e18c8d0066305c2e9839a806703dc2258d3701a9008e20d8131156600cc0e7810500460fd402b85d50ef20b040c1818702fa2f0a02ccba90d5a0162031c011073901665ed8072809700440258029000300040f0404b802200a45d48469002203fc02c8433009638aa00ac011115a005445788ab09fe018c45288a718b6119c45040638022018c00ac067000e0052033c01100ca001c1878c8b08d2349c64d846b0052229445483570d222282032c0070041018e45788ad180a229a02fc011006d005645580151101016e00887370ca5007e2bf801e80430044010403d807a1f4a025c2f305da080a009c6f70025007e534801f015d010650d89c702162632015c10d1751005610d822280230afc0088007002a11d40ed81230db900560088067000e06d403b82b105b60b640158a4712ae0054468827d04260cbc02d8672805700ac0038609011611ba015c01100ee0b6416d85c90b8e0ac4003802b113609f40208671061a22ba015c011036a01dc16c800705b6012c2e485c7056211d410981930056253c13e832f0ce20c344c5405b8cd618fc28182b100f633c40e484e3044d012e00881b500ee0b6416d85c90b8e0ac400388df12da285c52f81151866186c18689b2805701ec0158aa08083259c457402b94fe2a9a008c47504c6012c23a82b10b92004415484d900561c6444e402b8022001c154804b0d8a22ac17780070d8a004423a85c909b20aa4158804b008a1c2466586630dae0bbc29c88a680230ac423a800700b6004414083150056010402f83091025017e13e83248083017c494402b8562012c00386c50c0a2244627802a8023010400887291065016e2e485c70562012c23a85e300b6018c3e78e430c9a1f32031c05f0612224202fc279035a37aa02dc899000a2f1418682dc8097012c03b82b1000a2f14214404b8b0e1bc402640418022250a01bc0070bf1007608a86df08a9006e07780f100be007400d817b00f900ae498809f12c2001c4b28deb0e12198c01589411b262642015c0071bf5) (ReplayFast.packedGroup 6 0x3c008401d800e007405780d5016a03c42c382ab0de203cc00c8014803b001c0208219104a26ac4ca856d031d001e0028031000e007409189790226037a00ec00702a200c200dc01101b5006602f8107001b0a0400680b6802f000c009805f00420ffc08d805f004213fc02786f719d21bf4327856d01f6004c6c6897f0076045c00b85a70a96153422c84eb0b89005e02f8035009e1c0430f86f718c609c419081330aa20b0406684e303b21d1c14a40138246012c0098017025e00c400c842500860e2c0238b4514e204f40488ac4803317bc18a40178096120c009c12f00a5003e1098a7f0581003600680630666071c052875a801b00140038158800b0094235830f0006003400780050c021c0467a4005800a0984051808900522442007c0050006001c01a834311e20b5c13b88e6801b001407680050156098405c80a3022a1abc316838f005203a2004c00301ee084c008400580be000c0f582230cbe367c0068ba88007004c0028037002e04540098019000a000c01f801b001e004c282800902c5006e00b80130032001401f80550b861bdc674808912650066002801f0e29001601f801f002e001400c887d0dee33a404480a314ae119c5174005802e00fc0038053004a2f6c0028469005a11ac00d812d027d006e03a852b0036046400e40038006007c52380170026274c1768469146a31b4050401f804e007c00280170026319c65980091085009e00285930616005c66b8012803f00142c9830b002e000c0098cd710b9006600985d90006291c0048a16802f269c1798013008215b413c89a1000603f400985bf0a0a00245074003802e000c1fa8013039a007c00b801900262abc00f801700320fd400981430072278200fc017004e006466d801e804f001400b834f0062004c00b80190b2615cc68b84d7052d007e0018867002615cc16a88d51926049200bc01f0006292c00b8031003e004c002802f13c1005e00f886f0026007c020800501ce11ac03a802d0006021c48f8a2902aa258400b852b0036004405f82d71669007e0098003003e009c02489db005a11ac48d81651449012608a80890d5e18b41c78004804f009c003800307ea004c018809500ea11ac04d885107e605345e88010804f000c009802710ce067c00240278082045429786190c4233a4381844c803f01043524003800611a400cc3f5000a009c009400380261e2c1fa800310dd005e020821e8013002400b845d14d2057c0c286d4802f002400c808b14d223bc0d0834708ba1dac208844f0ab604e425740098c1223bc00b800906f6117402c400994d2005c0af88ef03420d1c2bf845d030a103c084805b0011005e53488ef03420064045806108ba29a447781a1068e135400b818902120f8200bc45d14d223bc0d08169002e0d1c00f84af0d2a0f7c63c403f8082004a00cc45d14d2058447781a1068e143400c86d508220fc41bd80490ab20ebc058844f007d006653481610afe035c06c80490031004e00980290185019605f8ba880270214032801300f50196039808d0186045468c401388d6020c046800500e6009417380e707ce0e0c009830f00fa030c0478115028d004e1f380e700f202cc121400f801e004a027c04113e500d602080528007000c052803501c500e637c82910e12128c071403585f6357438186750082277c1378004800700c400180351aba1c0c33a80a50286277c4bc400380be048c01885db02a62d9c027812702a6048c0108a6f16be0c5c1d8800308dd00d605280fc80170ac401a80af133a20942b68d5d0dee002c4bf800f00ed002e057899d05ae004400582210009002e05788251aba1c0430f87030cea0b5c008809911f200e413881bf0a0e08bc15882e7064204040888133019a03ac0ab826d09d6002c03b4039815e0044158832f0426001201ac035007202ec179856d04f20b5c0088aa510f900d601a806503a2357a032c03505ae004401a856d05e608840134035856203041798279065219c432784b900060272013ca4704f20bf443e401180e20044013807e80230044013807100821f5c23587d5051e13fc3ef4027804e01c408a8041000e00940298021053a037a013c041006a019417d802701fa005424788d680cb01dc08a80350282234201ac011002a010401a866f0bfe27ca01ac041006a164c0328c9f173d01964ef87da806b277c3f1403380ce026c019401188d201940168010803b078404b803480230074003804104360044160401d88d600740038071119615b423488d5010222dc016888d02ca01aa00ec46909fe0e4403883f5008215b404988c9003a00f2049c39100e20fd40c7803c80e300543ed80410ada277c33785ff1ca2235a020c2cf00e20b24020809f020e0b3c16687db00ff1f8c2c382fb1ac22e7c659803c80e30b2402082cf013e0ae40f382b1005a001c23580711b46393c05f826115c22f0c5d481ef1b3e0b02020c2cf006300e401b80310082031c070807f08d205ba03fc383004a0b9c6fc86a90cb2035411584a080cf017c010404188d600e60958037806200dc0188249007215b4018846902de091440b8081103900e601c846b1b0100e6018803785720bbc137816d006301040338829019e20cc2b680371ca21bdc61d807f02de0f5c41b86ff1a363954329852b000e166c37e84231056))) (q (ReplayFast.packedGroup 4 0x6fc24b8c830262048414e80cb003229fc07f863900660fec1004001817e2ea401486250001003600c8a7e801712040154005800a048a003c003001600c4002800701a602ec02e8e430e1619640068bbf002d00360058031000a001c05d8e430e16196406980170062001418c800b0062001400380bb00be01740698e430e1e18ac5e88111071e0052003c00b0062017c01a8007053a003416b806b0036003c10982c1186207dc3be400d806200140068010800f00c4002800d000e08bc008c09f04ee2092003c00b0022007404f8d990dfa1bdc32c8c3b14c6001a00ec00b0062017c5df806b0036003c0df8213055e0b046188d5b003a05ca008c00b00620014435800d80be0042005c00b004a007c2ca80310032161c02680208017017c0068031003200143f1801f00be010401a8213028a21e402b800a804b00c400c800501a1008601e8bbb0fb5007e01880050176006402e401d972a02f40544011802200d200bc09f14c60352003c007104a1be440d4015803a14d400b8007015e0bec28c80450e121c446658675003e0ac41958213002a119c07880ef189e192c0798cd500d9007e06a8053056e0b2c079801519aa01b41e380f0802f069400b4011806201340d8809f05ae004200bc007104a005c00c800f00c9005e00b8076801f) (q (ReplayFast.packedGroup 2 0x17541608001017e002c1ea80531ada0142005c00b0052000429b80bf096900260008009015a2b44641801900d2004c6fa811f0206068a004c0010246003405f800102620a7460682c105120b0400082a1053a1fc40058d8f05ae36540ff8008801711f40008349017e002c09180230d46029c048806f0796) (ReplayFast.packedGroup 0 0xe000c02f80650002001400481050292))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22667 : (runProg 6 (evenMask 217) (s22667,get4 s22667 0) p22667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h91 h96 h109 h111 h112 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s22667 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4787 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1177,Z5670,Z1177,Z1177⟩,⟨Z2166,(R Z7728 u46 46),Z2166,Z2166⟩,Z3337⟩,⟨⟨(R Z275 u78 78),(R Z5058 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6529 u64 64),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R u112 (R u111 Z2489 111) 112),Z3680⟩,⟨⟨(R u68 Z580 68),Z5226,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,Z7122,Z1566,Z1566⟩,(R u53 Z2756 53),Z3878⟩,⟨⟨(R Z969 u91 91),(R Z5444 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R Z7432 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 (R u114 Z2981 114) 121),(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5715,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2198,(R Z7832 u64 64),Z2198,Z2198⟩,Z3458⟩,⟨⟨(R u4 Z347 4),(R Z5091 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1481,(R (R Z6789 u16 16) u46 46),Z1481,Z1481⟩,(R u114 (R Z2609 u113 113) 114),Z3729⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5290 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1611 32),(R Z7197 u16 16),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2818 53),(R Z4002 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5477 u91 91) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,(R (R Z7475 u16 16) u46 46),Z1968,Z1968⟩,(R u60 Z3066 60),Z4478⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4844 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1302,(R Z5767 u109 109),Z1302,Z1302⟩,(R u60 Z2245 60),Z3534⟩,⟨⟨(R u65 Z422 65),(R Z5130 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1509,(R Z6934 u16 16),Z1509,Z1509⟩,(R Z2663 u113 113),Z3803⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),(R Z5332 u109 109),(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,⟨(R u114 Z1744 114),(R Z7295 u16 16),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2883 u64 64),Z4126⟩,⟨⟨(R u117 Z1065 117),Z5530,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2012 111),(R Z7626 u64 64),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4634 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4867 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1339,(R Z5837 u109 109),Z1339,Z1339⟩,(R u112 Z2388 112),Z3589⟩,⟨⟨(R Z491 u78 78),Z5192,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7033 u46 46) u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2728 53),Z3841⟩,⟨⟨(R u114 Z899 114),(R (R Z5393 u109 109) u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1827 4),(R Z7382 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2938 121),(R Z4238 u120 120)⟩,⟨⟨Z1123,(R (R Z5562 u109 109) u120 120),Z1123,Z1123⟩,⟨(R Z2079 u120 120),(R (R Z7684 u46 46) u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3234 u47 47) u64 64),(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4791 u78 78) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,(R Z5676 u120 120),Z1181,Z1181⟩,⟨Z2179,(R Z7781 u64 64),Z2179,Z2179⟩,Z3352⟩,⟨⟨Z281,Z5064,Z281,Z281⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6709 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u112 Z2494 112),Z3686⟩,⟨⟨(R u68 Z587 68),Z5234,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,(R Z7166 u64 64),Z1571,Z1571⟩,(R u53 Z2763 53),Z3882⟩,⟨⟨(R u4 Z978 4),(R Z5452 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R Z7439 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u60 (R u57 Z3001 57) 60),(R (R Z4355 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4815 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z5728 u109 109) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2216 111),(R Z7842 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3464⟩,⟨⟨(R u68 Z366 68),(R Z5097 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1496,(R Z6828 u64 64),Z1496,Z1496⟩,Z2623,Z3737⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5313 u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z7216,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,(R u53 Z2822 53),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨Z1018,(R (R Z5486 u91 91) u109 109),Z1018,Z1018⟩,⟨Z1972,(R (R (R Z7485 u16 16) u46 46) u64 64),Z1972,Z1972⟩,(R (R u60 Z3075 60) u64 64),Z4510⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4849 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1317,Z5788,Z1317,Z1317⟩,(R u60 Z2258 60),Z3543⟩,⟨⟨(R u65 Z430 65),Z5139,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1513 32),(R Z6940 u16 16),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2672,Z3823⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5353,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1760,(R Z7301 u16 16),Z1760,Z1760⟩,(R u57 Z2920 57),Z4154⟩,⟨⟨Z1097,(R Z5534 u109 109),Z1097,Z1097⟩,⟨(R u111 Z2021 111),Z7637,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3199,Z4730⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4874 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1363,(R Z6100 u64 64),Z1363,Z1363⟩,(R u112 (R u111 Z2433 111) 112),Z3595⟩,⟨⟨Z517,(R Z5204 u120 120),Z517,Z517⟩,⟨(R u32 Z1554 32),(R Z7053 u16 16),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2734 53),Z3860⟩,⟨⟨Z911,Z5411,Z911,Z911⟩,⟨(R u4 Z1834 4),(R Z7397 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 (R Z2945 u113 113) 121),Z4258⟩,⟨⟨Z1128,(R Z5582 u120 120),Z1128,Z1128⟩,⟨(R u57 Z2100 57),Z7691,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3244,(R Z4770 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4798 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1191 32),(R Z5685 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2184,Z7803,Z2184,Z2184⟩,Z3413⟩,⟨⟨(R Z328 u79 79),(R Z5073 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1470,(R Z6749 u16 16),Z1470,Z1470⟩,(R u112 Z2506 112),Z3716⟩,⟨⟨Z599,Z5259,Z599,Z599⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z7179,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,(R u117 Z2787 117),Z3886⟩,⟨⟨(R u4 Z987 4),(R (R Z5460 u91 91) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R (R Z7449 u16 16) u46 46),Z1924,Z1924⟩,(R u57 Z3011 57),(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4821 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),Z5752,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u111 Z2226 111),Z3489⟩,⟨⟨(R u68 Z373 68),Z5103,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1500,(R Z6877 u64 64),Z1500,Z1500⟩,Z2644,Z3756⟩,⟨⟨Z669,(R (R Z5319 u91 91) u109 109),Z669,Z669⟩,⟨(R u65 Z1689 65),Z7239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2846 117),(R (R Z4035 u78 78) u120 120)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5504 u91 91) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,Z7576,Z1976,Z1976⟩,(R u57 (R u53 Z3122 53) 57),Z4554⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4855 u78 78) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1325,(R Z5807 u120 120),Z1325,Z1325⟩,(R Z2292 u124 124),Z3568⟩,⟨⟨Z459,Z5156,Z459,Z459⟩,⟨Z1518,(R Z6970 u64 64),Z1518,Z1518⟩,(R u114 Z2695 114),Z3829⟩,⟨⟨(R u65 Z845 65),Z5363,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z7342 u64 64),Z1782,Z1782⟩,(R u57 Z2927 57),(R Z4194 u91 91)⟩,⟨⟨Z1102,(R Z5543 u109 109),Z1102,Z1102⟩,⟨Z2033,(R Z7648 u46 46),Z2033,Z2033⟩,Z3205,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4881 u78 78) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1394,(R Z6312 u16 16),Z1394,Z1394⟩,(R u112 (R u111 Z2481 111) 112),Z3616⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5214 u91 91) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1558 32),(R Z7073 u16 16),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u117 Z2740 117),Z3864⟩,⟨⟨Z935,(R Z5419 u91 91),Z935,Z935⟩,⟨(R u68 Z1848 68),(R (R Z7419 u16 16) u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u60 (R u57 Z2950 57) 60),Z4306⟩,⟨⟨Z1151,Z5654,Z1151,Z1151⟩,⟨(R u121 Z2119 121),(R Z7704 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u111 Z3256 111),(R Z4775 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4803 u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1229 u96 96),Z5707,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2188,(R Z7817 u64 64),Z2188,Z2188⟩,Z3451⟩,⟨⟨(R Z333 u79 79),(R Z5084 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1474,(R Z6781 u16 16),Z1474,Z1474⟩,(R u114 Z2602 114),Z3722⟩,⟨⟨(R u15 Z612 15),(R Z5277 u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z7191 u16 16),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u53 Z2808 53),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5469 u91 91) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1949 u46 46),(R (R Z7460 u16 16) u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3015 57),Z4414⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4838 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1282 u91 91),Z5760,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u111 Z2234 111),Z3527⟩,⟨⟨(R u1 Z398 1),Z5113,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1504 32),(R Z6902 u16 16),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2659,Z3787⟩,⟨⟨(R u15 Z716 15),Z5328,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1703 65),(R Z7277 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2869,(R Z4043 u78 78)⟩,⟨⟨(R u117 Z1056 117),Z5522,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2001 u47 47),(R Z7587 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 (R u117 Z3149 117) 121),Z4586⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4860 u78 78) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1335,Z5816,Z1335,Z1335⟩,(R Z2320 u46 46),Z3575⟩,⟨⟨Z482,(R Z5170 u109 109),Z482,Z482⟩,⟨Z1533,(R Z7015 u64 64),Z1533,Z1533⟩,(R u53 Z2722 53),Z3833⟩,⟨⟨Z885,(R Z5382 u109 109),Z885,Z885⟩,⟨Z1815,Z7353,Z1815,Z1815⟩,(R u121 Z2931 121),Z4214⟩,⟨⟨Z1113,(R Z5551 u109 109),Z1113,Z1113⟩,⟨(R u112 Z2058 112),(R Z7666 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3209,(R Z4759 u78 78)⟩⟩,⟨⟨⟨Z228,(R Z4897 u78 78),Z228,Z228⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z6492 u64 64),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u112 (R u111 Z2485 111) 112),Z3637⟩,⟨⟨(R u4 Z561 4),(R Z5221 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),Z7112,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u117 Z2751 117),Z3874⟩,⟨⟨Z956,(R (R Z5423 u91 91) u109 109),Z956,Z956⟩,⟨(R u68 Z1860 68),(R Z7425 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 (R u114 Z2977 114) 121),(R Z4314 u91 91)⟩,⟨⟨Z1169,Z5663,Z1169,Z1169⟩,⟨Z2145,(R Z7719 u46 46),Z2145,Z2145⟩,(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z4782 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4788 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1178,Z5671,Z1178,Z1178⟩,⟨Z2167,(R (R Z7729 u46 46) u64 64),Z2167,Z2167⟩,Z3339⟩,⟨⟨(R Z276 u78 78),Z5059,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6531 u64 64),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u112 (R u111 Z2490 111) 112),Z3682⟩,⟨⟨(R u68 Z581 68),(R Z5227 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R Z7124 u46 46),Z1568,Z1568⟩,(R u53 Z2757 53),Z3879⟩,⟨⟨Z970,(R Z5445 u91 91),Z970,Z970⟩,⟨(R u53 Z1885 53),(R (R Z7433 u16 16) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2982 121),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4811 u78 78) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5716,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2210 u47 47),Z7835,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3460⟩,⟨⟨(R u4 Z353 4),(R Z5092 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1485,(R (R Z6792 u16 16) u64 64),Z1485,Z1485⟩,(R u114 (R Z2610 u113 113) 114),Z3730⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z5303 u120 120),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1617 32),(R (R Z7198 u16 16) u46 46),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2819 53),(R Z4010 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z5479 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,(R (R Z7478 u16 16) u64 64),Z1969,Z1969⟩,(R u60 Z3072 60),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4845 u78 78) u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1305,Z5781,Z1305,Z1305⟩,Z2246,Z3536⟩,⟨⟨(R u65 Z424 65),(R Z5134 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1510,(R Z6935 u16 16),Z1510,Z1510⟩,(R Z2665 u113 113),Z3806⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),(R Z5336 u120 120),(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,⟨(R u114 Z1746 114),(R Z7296 u16 16),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u57 Z2914 57),(R Z4130 u91 91)⟩,⟨⟨(R u117 Z1067 117),Z5531,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2014 111),(R (R Z7629 u46 46) u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R (R Z3182 u46 46) u64 64),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4868 u78 78) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1340,(R Z5864 u120 120),Z1340,Z1340⟩,Z2391,Z3591⟩,⟨⟨(R Z492 u78 78),Z5194,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7036 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2729 53),Z3854⟩,⟨⟨(R u114 Z903 114),(R Z5395 u109 109),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1828 4),(R Z7387 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2940 121),Z4246⟩,⟨⟨Z1124,(R Z5564 u109 109),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R Z7687 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3235 u47 47) u64 64),(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4794 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z5678,Z1182,Z1182⟩,⟨Z2180,(R Z7786 u64 64),Z2180,Z2180⟩,Z3353⟩,⟨⟨(R u15 Z289 15),(R Z5065 u109 109),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1447,(R Z6712 u64 64),Z1447,Z1447⟩,(R u112 Z2495 112),Z3691⟩,⟨⟨(R u68 Z589 68),Z5248,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1572 15),(R (R Z7169 u46 46) u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u117 (R u114 Z2784 114) 117),Z3883⟩,⟨⟨(R u4 Z980 4),(R Z5453 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R (R Z7440 u16 16) u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u60 (R u57 Z3002 57) 60),(R (R Z4356 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4816 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5730 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2221 111),(R (R Z7845 u46 46) u64 64),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3465⟩,⟨⟨(R u68 Z367 68),(R (R Z5098 u91 91) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1497,Z6829,Z1497,Z1497⟩,Z2634,Z3738⟩,⟨⟨Z657,(R Z5316 u91 91),Z657,Z657⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z7226 u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,(R u117 Z2843 117),(R (R Z4019 u78 78) u109 109)⟩,⟨⟨Z1023,(R (R Z5487 u91 91) u109 109),Z1023,Z1023⟩,⟨Z1973,(R (R Z7488 u16 16) u64 64),Z1973,Z1973⟩,(R (R u60 Z3078 60) u64 64),Z4514⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4850 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1319,(R (R Z5792 u109 109) u120 120),Z1319,Z1319⟩,(R Z2264 u48 48),Z3563⟩,⟨⟨(R u65 Z431 65),(R Z5144 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1514 32),(R (R Z6942 u16 16) u46 46),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u60 Z2674 60),Z3826⟩,⟨⟨(R u1 Z814 1),Z5354,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z7302 u16 16),Z1765,Z1765⟩,(R u57 Z2921 57),(R Z4174 u120 120)⟩,⟨⟨Z1098,(R Z5538 u120 120),Z1098,Z1098⟩,⟨(R u111 Z2023 111),(R Z7639 u46 46),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3200,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4875 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1364,Z6189,Z1364,Z1364⟩,(R u112 (R u111 Z2435 111) 112),Z3596⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5208 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1555 32),(R Z7070 u16 16),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2735 53),Z3861⟩,⟨⟨Z917,(R Z5413 u120 120),Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z7400 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2946,Z4274⟩,⟨⟨Z1129,(R Z5583 u120 120),Z1129,Z1129⟩,⟨(R u57 Z2102 57),(R Z7693 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u111 Z3245 111),(R Z4772 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4799 u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1197 32),(R Z5686 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2185,Z7806,Z2185,Z2185⟩,Z3417⟩,⟨⟨(R Z329 u79 79),Z5076,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1471,Z6759,Z1471,Z1471⟩,(R u57 (R u53 Z2518 53) 57),Z3718⟩,⟨⟨(R u15 Z602 15),(R Z5264 u120 120),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7183,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u117 Z2788 117),(R Z3980 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5462 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R (R Z7452 u16 16) u64 64),Z1937,Z1937⟩,(R u57 Z3012 57),Z4382⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4822 u78 78) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),(R Z5753 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u111 Z2228 111),Z3498⟩,⟨⟨(R u68 Z377 68),Z5105,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1501 32),(R (R Z6880 u46 46) u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2645,Z3763⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5323 u91 91) u120 120),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u65 Z1692 65),(R Z7247 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2847 117),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5505 u91 91) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1977,(R Z7577 u64 64),Z1977,Z1977⟩,(R u57 (R u53 Z3123 53) 57),(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4857 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1326,Z5809,Z1326,Z1326⟩,(R (R Z2316 u46 46) u47 47),Z3570⟩,⟨⟨Z462,(R Z5157 u109 109),Z462,Z462⟩,⟨Z1519,(R Z6981 u64 64),Z1519,Z1519⟩,(R u114 Z2696 114),Z3830⟩,⟨⟨(R u65 Z851 65),(R Z5369 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z7343,Z1808,Z1808⟩,(R u57 Z2928 57),Z4198⟩,⟨⟨Z1103,(R Z5547 u120 120),Z1103,Z1103⟩,⟨Z2034,Z7655,Z2034,Z2034⟩,Z3206,(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4882 u78 78) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1395 32),(R (R Z6336 u16 16) u46 46),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u112 (R u111 Z2482 111) 112),Z3617⟩,⟨⟨(R u4 Z548 4),(R Z5217 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z7077 u16 16),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u117 Z2741 117),Z3866⟩,⟨⟨Z938,(R Z5420 u91 91),Z938,Z938⟩,⟨(R u68 Z1851 68),(R (R Z7422 u16 16) u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2952 57),Z4309⟩,⟨⟨Z1153,(R Z5659 u120 120),Z1153,Z1153⟩,⟨(R Z2131 u109 109),(R Z7708 u46 46),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u111 Z3257 111),(R (R Z4776 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4804 u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5708,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2189,(R Z7822 u64 64),Z2189,Z2189⟩,Z3454⟩,⟨⟨Z334,Z5087,Z334,Z334⟩,⟨Z1475,(R Z6782 u16 16),Z1475,Z1475⟩,(R u114 Z2605 114),Z3724⟩,⟨⟨(R u15 Z614 15),(R Z5281 u120 120),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z7192 u16 16),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u53 Z2809 53),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u68 Z1006 68),(R Z5471 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,(R (R Z7467 u16 16) u64 64),Z1957,Z1957⟩,(R u121 Z3036 121),Z4418⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4839 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1288,(R Z5763 u109 109),Z1288,Z1288⟩,Z2235,Z3528⟩,⟨⟨(R u65 Z415 65),Z5114,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1506,(R Z6916 u64 64),Z1506,Z1506⟩,(R Z2660 u113 113),Z3789⟩,⟨⟨(R u15 Z717 15),Z5329,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1712,(R Z7282 u64 64),Z1712,Z1712⟩,Z2878,(R Z4044 u78 78)⟩,⟨⟨(R u117 Z1058 117),Z5523,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2003 u47 47),(R Z7604 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3158,(R Z4589 u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4863 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1336,(R (R Z5828 u109 109) u120 120),Z1336,Z1336⟩,(R Z2321 u47 47),Z3577⟩,⟨⟨(R Z487 u78 78),(R Z5171 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1535,(R Z7021 u64 64),Z1535,Z1535⟩,(R u53 Z2724 53),Z3835⟩,⟨⟨(R Z887 u50 50),(R Z5386 u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1816,(R Z7358 u46 46),Z1816,Z1816⟩,(R u121 Z2933 121),Z4218⟩,⟨⟨Z1116,(R Z5555 u120 120),Z1116,Z1116⟩,⟨(R u112 Z2061 112),(R Z7672 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3211,(R (R Z4760 u78 78) u109 109)⟩⟩,⟨⟨⟨Z248,(R (R Z4899 u78 78) u120 120),Z248,Z248⟩,⟨(R u60 Z1404 60),Z6493,(R u60 Z1404 60),(R u60 Z1404 60)⟩,(R u112 (R u111 Z2486 111) 112),Z3671⟩,⟨⟨(R u4 Z566 4),Z5223,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z7117 u64 64),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u117 (R Z2752 u113 113) 117),Z3875⟩,⟨⟨(R Z964 u91 91),(R (R Z5427 u91 91) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),(R Z7428 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2978 121),(R Z4322 u91 91)⟩,⟨⟨Z1172,(R Z5664 u109 109),Z1172,Z1172⟩,⟨Z2151,(R Z7722 u64 64),Z2151,Z2151⟩,Z3317,(R Z4783 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4789 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1179,(R Z5672 u109 109),Z1179,Z1179⟩,⟨Z2173,(R Z7732 u64 64),Z2173,Z2173⟩,Z3341⟩,⟨⟨(R Z279 u78 78),Z5061,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6672 u64 64),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u112 Z2491 112),Z3683⟩,⟨⟨(R u68 Z583 68),(R Z5231 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1569 15),(R Z7127 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2761 53),Z3880⟩,⟨⟨(R u4 Z973 4),(R (R Z5446 u91 91) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R Z7434 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2999,(R (R Z4353 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4812 u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1235,(R Z5721 u120 120),Z1235,Z1235⟩,⟨(R Z2212 u47 47),(R Z7836 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3462⟩,⟨⟨(R u68 Z361 68),(R Z5093 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1487,Z6819,Z1487,Z1487⟩,(R u114 (R Z2611 u113 113) 114),Z3733⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5305,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R (R Z7201 u16 16) u64 64),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,(R u53 Z2820 53),(R Z4014 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5483 u91 91) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R (R Z7479 u16 16) u46 46),Z1970,Z1970⟩,(R (R u60 Z3073 60) u64 64),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4847 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1310,(R Z5784 u120 120),Z1310,Z1310⟩,(R u60 Z2252 60),Z3538⟩,⟨⟨(R u65 Z427 65),Z5136,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1511 32),(R Z6936 u16 16),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2666,Z3808⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),Z5338,(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,⟨(R u114 Z1750 114),(R Z7297 u16 16),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u57 Z2917 57),Z4134⟩,⟨⟨Z1076,Z5532,Z1076,Z1076⟩,⟨(R u111 Z2018 111),(R Z7632 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R Z3183 u46 46),(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4871 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1343,(R Z5871 u120 120),Z1343,Z1343⟩,(R (R Z2399 u78 78) u109 109),Z3593⟩,⟨⟨(R u15 Z500 15),Z5198,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7038 u16 16),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2731 53),Z3858⟩,⟨⟨(R u114 Z905 114),(R Z5396 u109 109),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1831 4),(R Z7391 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2941 121),Z4250⟩,⟨⟨Z1125,(R Z5565 u109 109),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z7688,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3237 u47 47),(R Z4768 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4795 u78 78) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1184 32),Z5679,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2181,(R (R Z7793 u46 46) u64 64),Z2181,Z2181⟩,Z3355⟩,⟨⟨(R u15 Z290 15),(R Z5069 u120 120),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1464,(R Z6733 u16 16),Z1464,Z1464⟩,(R u112 Z2496 112),Z3708⟩,⟨⟨(R u68 Z590 68),Z5249,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1573 15),(R Z7172 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u117 (R u114 Z2785 114) 117),Z3884⟩,⟨⟨(R u4 Z984 4),(R Z5455 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),(R (R Z7443 u16 16) u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u60 (R u57 Z3003 57) 60),(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4817 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1250 57),(R Z5748 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2222 111),(R Z7848 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3467⟩,⟨⟨(R u68 Z371 68),(R Z5100 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1498,Z6831,Z1498,Z1498⟩,Z2635,Z3739⟩,⟨⟨Z658,(R Z5317 u91 91),Z658,Z658⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z7236,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u117 Z2844 117),(R Z4032 u78 78)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5499 u91 91) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R Z7521 u64 64),Z1974,Z1974⟩,(R u57 (R u53 Z3110 53) 57),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4851 u78 78) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1320,(R Z5794 u109 109),Z1320,Z1320⟩,(R u112 Z2269 112),Z3564⟩,⟨⟨Z440,(R Z5149 u109 109),Z440,Z440⟩,⟨(R u32 Z1515 32),(R (R Z6945 u16 16) u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u60 Z2675 60),Z3827⟩,⟨⟨(R u1 Z825 1),(R Z5355 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,(R (R Z7303 u16 16) u46 46),Z1771,Z1771⟩,(R u57 Z2922 57),Z4182⟩,⟨⟨Z1100,Z5540,Z1100,Z1100⟩,⟨Z2026,Z7641,Z2026,Z2026⟩,Z3203,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4878 u78 78) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1366,(R Z6232 u64 64),Z1366,Z1366⟩,(R u111 Z2444 111),Z3614⟩,⟨⟨(R Z543 u91 91),(R Z5211 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z7071 u16 16),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u53 Z2736 53),Z3862⟩,⟨⟨Z924,(R Z5414 u120 120),Z924,Z924⟩,⟨(R u4 Z1837 4),(R (R Z7407 u16 16) u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u60 (R u57 Z2947 57) 60),(R Z4282 u109 109)⟩,⟨⟨Z1134,Z5586,Z1134,Z1134⟩,⟨(R u121 Z2112 121),(R Z7696 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3246,(R Z4773 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4801 u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1200 32),(R Z5703 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2186,Z7810,Z2186,Z2186⟩,Z3422⟩,⟨⟨Z330,Z5078,Z330,Z330⟩,⟨Z1472,(R Z6764 u16 16),Z1472,Z1472⟩,(R u114 Z2598 114),Z3719⟩,⟨⟨(R u15 Z603 15),Z5266,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z7187 u64 64),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u117 Z2789 117),(R Z3986 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5463 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),(R Z7454 u16 16),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3013 57),Z4386⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4824 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),(R Z5757 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2230,Z3503⟩,⟨⟨Z387,Z5106,Z387,Z387⟩,⟨(R u32 Z1502 32),(R Z6883 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2648,Z3784⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z5325 u91 91),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u65 Z1694 65),(R Z7253 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2848 117),(R Z4041 u78 78)⟩,⟨⟨(R u53 Z1043 53),(R Z5508 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1984,Z7581,Z1984,Z1984⟩,(R u121 (R u117 Z3136 117) 121),(R Z4574 u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4858 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1330,(R Z5812 u120 120),Z1330,Z1330⟩,(R (R Z2318 u46 46) u47 47),Z3572⟩,⟨⟨Z464,(R Z5161 u120 120),Z464,Z464⟩,⟨Z1520,(R Z6991 u64 64),Z1520,Z1520⟩,(R (R Z2717 u120 120) u124 124),Z3831⟩,⟨⟨(R Z859 u113 113),(R Z5374 u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1813,(R Z7349 u46 46),Z1813,Z1813⟩,(R u57 Z2929 57),Z4206⟩,⟨⟨Z1107,Z5549,Z1107,Z1107⟩,⟨Z2053,(R Z7656 u46 46),Z2053,Z2053⟩,Z3207,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4894 u78 78) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u60 Z1398 60),(R Z6448 u64 64),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u112 (R u111 Z2483 111) 112),Z3619⟩,⟨⟨(R u4 Z554 4),(R (R Z5218 u91 91) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1560 32),(R (R Z7078 u16 16) u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u117 Z2744 117),Z3868⟩,⟨⟨Z940,(R Z5421 u91 91),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z7423 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2953 57),Z4310⟩,⟨⟨Z1155,Z5661,Z1155,Z1155⟩,⟨Z2136,(R Z7711 u64 64),Z2136,Z2136⟩,Z3259,(R Z4779 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1231 u120 120),(R Z5709 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2191,(R Z7826 u64 64),Z2191,Z2191⟩,Z3455⟩,⟨⟨(R u4 Z341 4),(R Z5088 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1476,(R Z6783 u16 16),Z1476,Z1476⟩,(R u114 (R Z2607 u113 113) 114),Z3725⟩,⟨⟨(R u15 Z615 15),Z5283,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1607 32),(R Z7193 u16 16),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2810 53),(R Z3994 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z5472 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,(R (R Z7470 u16 16) u46 46),Z1959,Z1959⟩,(R u121 Z3037 121),Z4470⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4840 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1296,(R (R Z5764 u109 109) u120 120),Z1296,Z1296⟩,Z2239,Z3530⟩,⟨⟨(R u65 Z418 65),Z5128,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1507,(R Z6917 u16 16),Z1507,Z1507⟩,(R Z2661 u113 113),Z3791⟩,⟨⟨(R u15 Z719 15),Z5330,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1736 u50 50),(R (R Z7289 u46 46) u64 64),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2880 u64 64),(R Z4048 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z5524 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2007,(R Z7617 u64 64),Z2007,Z2007⟩,(R (R Z3179 u46 46) u64 64),(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4864 u78 78) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1337,(R (R Z5833 u109 109) u120 120),Z1337,Z1337⟩,(R u112 Z2385 112),Z3578⟩,⟨⟨(R Z488 u78 78),(R Z5188 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1544,(R Z7026 u64 64),Z1544,Z1544⟩,(R u53 Z2725 53),Z3837⟩,⟨⟨Z895,Z5389,Z895,Z895⟩,⟨Z1817,(R Z7366 u46 46),Z1817,Z1817⟩,(R u121 Z2934 121),(R Z4222 u109 109)⟩,⟨⟨Z1119,Z5557,Z1119,Z1119⟩,⟨(R u112 Z2067 112),(R Z7677 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3232 u47 47) u64 64),(R Z4763 u78 78)⟩⟩,⟨⟨⟨Z264,(R (R Z4900 u78 78) u120 120),Z264,Z264⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z6517 u46 46),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u112 (R u111 Z2487 111) 112),Z3674⟩,⟨⟨(R u68 Z574 68),Z5224,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1564,Z7118,Z1564,Z1564⟩,Z2753,Z3876⟩,⟨⟨(R Z967 u91 91),(R Z5429 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z7429 u16 16),Z1871,Z1871⟩,(R u121 Z2979 121),(R Z4330 u91 91)⟩,⟨⟨Z1175,Z5667,Z1175,Z1175⟩,⟨(R Z2157 u46 46),(R Z7723 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3325,(R (R Z4784 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4790 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,Z5675,Z1180,Z1180⟩,⟨Z2178,(R (R Z7765 u46 46) u64 64),Z2178,Z2178⟩,Z3351⟩,⟨⟨(R Z280 u78 78),Z5063,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z6700 u46 46) u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u112 Z2492 112),Z3684⟩,⟨⟨(R u68 Z586 68),Z5233,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1570 15),(R Z7162 u64 64),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2762 53),Z3881⟩,⟨⟨(R u4 Z976 4),(R (R Z5450 u91 91) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z7435 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u60 (R u57 Z3000 57) 60),(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4814 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1239 57),Z5723,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2215 u47 47),(R (R Z7839 u46 46) u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3463⟩,⟨⟨(R u68 Z365 68),(R (R Z5094 u91 91) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1495,(R Z6825 u46 46),Z1495,Z1495⟩,Z2613,Z3735⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5308 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u32 Z1628 32) u64 64),Z7215,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2821 53),(R (R Z4017 u78 78) u109 109)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R (R Z7482 u16 16) u64 64),Z1971,Z1971⟩,(R (R u60 Z3074 60) u64 64),Z4506⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4848 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1311,(R Z5785 u120 120),Z1311,Z1311⟩,(R u60 Z2256 60),Z3540⟩,⟨⟨(R u65 Z428 65),Z5137,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1512 32),(R Z6937 u16 16),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u60 Z2671 60),Z3809⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5339,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u114 Z1755 114),(R Z7298 u16 16),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u57 Z2918 57),Z4150⟩,⟨⟨Z1082,Z5533,Z1082,Z1082⟩,⟨(R u111 Z2020 111),Z7633,(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3197,(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4872 u78 78) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1349,Z5985,Z1349,Z1349⟩,(R u112 (R u111 Z2432 111) 112),Z3594⟩,⟨⟨(R u15 Z512 15),(R Z5200 u109 109),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1553,Z7048,Z1553,Z1553⟩,(R u53 Z2732 53),Z3859⟩,⟨⟨(R u114 Z908 114),(R Z5408 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1833 4),(R (R Z7394 u46 46) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2944 121),(R Z4254 u91 91)⟩,⟨⟨Z1127,(R Z5577 u120 120),Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z7689,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u111 Z3243 111),(R (R Z4769 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4797 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,(R (R Z5683 u109 109) u120 120),Z1186,Z1186⟩,⟨Z2183,(R Z7796 u64 64),Z2183,Z2183⟩,Z3357⟩,⟨⟨(R u15 Z301 15),Z5071,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1469,Z6737,Z1469,Z1469⟩,(R u112 Z2497 112),Z3710⟩,⟨⟨(R u68 Z592 68),(R Z5254 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,(R Z7173 u16 16),Z1594,Z1594⟩,(R u117 (R u114 Z2786 114) 117),Z3885⟩,⟨⟨(R u4 Z986 4),(R (R Z5456 u91 91) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u109 109),(R Z7444 u16 16),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3010 57),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4818 u78 78) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1268 121),(R Z5749 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R (R Z7851 u46 46) u64 64),Z2224,Z2224⟩,Z3488⟩,⟨⟨(R u68 Z372 68),(R Z5101 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1499,(R Z6838 u64 64),Z1499,Z1499⟩,Z2639,Z3741⟩,⟨⟨Z660,(R Z5318 u91 91),Z660,Z660⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z7237 u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,(R u117 Z2845 117),(R (R Z4033 u78 78) u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z5501 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R Z7560 u64 64),Z1975,Z1975⟩,(R u57 (R u53 Z3116 53) 57),Z4546⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4854 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1322,(R Z5795 u109 109),Z1322,Z1322⟩,(R u112 Z2281 112),Z3566⟩,⟨⟨Z456,(R Z5153 u120 120),Z456,Z456⟩,⟨(R u32 Z1516 32),Z6953,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u60 Z2684 60),Z3828⟩,⟨⟨(R u65 Z840 65),Z5362,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1776,(R (R Z7306 u16 16) u64 64),Z1776,Z1776⟩,(R u57 Z2926 57),Z4190⟩,⟨⟨Z1101,Z5542,Z1101,Z1101⟩,⟨Z2030,(R Z7642 u64 64),Z2030,Z2030⟩,Z3204,(R (R Z4753 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1367,(R Z6292 u64 64),Z1367,Z1367⟩,(R u111 (R (R Z2453 u79 79) u109 109) 111),Z3615⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5213 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1557 32),(R Z7072 u16 16),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2737 117),Z3863⟩,⟨⟨Z930,Z5417,Z930,Z930⟩,⟨(R u4 Z1838 4),(R (R Z7410 u16 16) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u60 (R u57 Z2949 57) 60),(R Z4298 u120 120)⟩,⟨⟨Z1135,Z5653,Z1135,Z1135⟩,⟨(R u121 Z2117 121),(R Z7701 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u111 Z3247 111),(R Z4774 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4802 u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1202 32),(R Z5704 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2187,(R (R Z7814 u46 46) u64 64),Z2187,Z2187⟩,Z3427⟩,⟨⟨(R Z332 u79 79),(R Z5080 u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1473,(R Z6778 u64 64),Z1473,Z1473⟩,(R u114 Z2600 114),Z3721⟩,⟨⟨Z609,(R Z5269 u109 109),Z609,Z609⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7190 u16 16),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2807 53),(R Z3988 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1948 u46 46),(R (R Z7457 u16 16) u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3014 57),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4825 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1280 121),Z5759,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u111 Z2232 111),Z3505⟩,⟨⟨(R u1 Z389 1),(R Z5111 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1503 32),(R Z6900 u64 64),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2649,Z3786⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5326 u91 91),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u65 Z1698 65),(R Z7264 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2857 u120 120),(R Z4042 u78 78)⟩,⟨⟨(R u117 Z1053 117),Z5521,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1998 u47 47),Z7582,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 (R u117 Z3142 117) 121),Z4582⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4859 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1331,(R Z5813 u120 120),Z1331,Z1331⟩,(R (R Z2319 u46 46) u47 47),Z3574⟩,⟨⟨Z476,(R (R Z5168 u109 109) u120 120),Z476,Z476⟩,⟨Z1531,(R Z7008 u64 64),Z1531,Z1531⟩,(R u53 Z2721 53),Z3832⟩,⟨⟨Z864,Z5381,Z864,Z864⟩,⟨Z1814,(R Z7352 u64 64),Z1814,Z1814⟩,(R u121 Z2930 121),Z4210⟩,⟨⟨Z1110,Z5550,Z1110,Z1110⟩,⟨(R Z2055 u48 48),(R Z7659 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3208,(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4896 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1399 32),(R Z6489 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u112 (R u111 Z2484 111) 112),Z3620⟩,⟨⟨(R u4 Z555 4),(R Z5220 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z7081 u16 16) u64 64),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R u117 Z2745 117),Z3873⟩,⟨⟨Z942,(R Z5422 u91 91),Z942,Z942⟩,⟨(R u68 Z1854 68),(R Z7424 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2956 57),Z4311⟩,⟨⟨Z1163,Z5662,Z1163,Z1163⟩,⟨Z2140,(R Z7717 u64 64),Z2140,Z2140⟩,(R u112 Z3293 112),(R (R Z4780 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4808 u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5713 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2193,(R (R Z7829 u46 46) u64 64),Z2193,Z2193⟩,Z3456⟩,⟨⟨(R u4 Z346 4),(R Z5090 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1479,(R Z6787 u16 16),Z1479,Z1479⟩,(R u114 (R Z2608 u113 113) 114),Z3726⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5288 u109 109) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1608 32),(R Z7196 u16 16),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2817 53),(R Z3996 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5473 u91 91) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R (R Z7473 u16 16) u64 64),Z1961,Z1961⟩,(R u121 Z3039 121),Z4474⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4841 u78 78) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1300,(R Z5766 u109 109),Z1300,Z1300⟩,Z2242,Z3531⟩,⟨⟨(R u65 Z421 65),Z5129,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1508,(R Z6931 u64 64),Z1508,Z1508⟩,(R Z2662 u113 113),Z3801⟩,⟨⟨(R u15 Z722 15),Z5331,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1743,(R Z7292 u64 64),Z1743,Z1743⟩,(R Z2881 u64 64),Z4122⟩,⟨⟨(R u117 Z1064 117),(R Z5528 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R Z7622 u64 64),Z2010,Z2010⟩,(R Z3180 u64 64),Z4614⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4866 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1338,(R (R Z5834 u109 109) u120 120),Z1338,Z1338⟩,(R u112 Z2386 112),Z3579⟩,⟨⟨Z490,(R Z5189 u120 120),Z490,Z490⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7030 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2726 53),Z3839⟩,⟨⟨(R u114 Z897 114),(R Z5392 u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1825 4),(R Z7369 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2937 121),Z4234⟩,⟨⟨Z1120,(R Z5561 u109 109),Z1120,Z1120⟩,⟨(R u112 Z2071 112),(R Z7681 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3233 u64 64),(R (R Z4764 u78 78) u120 120)⟩⟩,⟨⟨⟨Z270,(R Z4903 u78 78),Z270,Z270⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z6519 u46 46),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R u112 (R u111 Z2488 111) 112),Z3675⟩,⟨⟨(R u68 Z577 68),Z5225,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1565 15),Z7120,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u53 Z2755 53),Z3877⟩,⟨⟨(R Z968 u91 91),(R Z5430 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z7430 u16 16) u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 (R u114 Z2980 114) 121),(R Z4334 u91 91)⟩,⟨⟨Z1176,(R Z5668 u120 120),Z1176,Z1176⟩,⟨(R Z2159 u46 46),(R Z7726 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3331,(R Z4785 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22667 ok22667)
