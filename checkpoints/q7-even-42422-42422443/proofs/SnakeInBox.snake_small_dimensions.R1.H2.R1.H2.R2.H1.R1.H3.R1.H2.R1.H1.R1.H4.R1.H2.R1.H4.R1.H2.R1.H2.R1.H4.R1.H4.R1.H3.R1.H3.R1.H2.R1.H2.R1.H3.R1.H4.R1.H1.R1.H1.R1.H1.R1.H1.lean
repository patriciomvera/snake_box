import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s35105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 1044931877553274928) (lf 90117)) (node (lf 11745468587) (lf 837764095402262572) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027697860) (lf 1022395190134030348) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 792718200033984532) (lf 974947) (lf 974947))) (node (node (lf 1006739467) (lf 102266662068282) (lf 8560262136579375169606) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 1135002771931185198) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 1022431475360464928) (lf 52232775721031) (lf 52232775721031)) (node (lf 136904835801273) (lf 999890386808455206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 1035930175722176519) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 138550545711204) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248690337) (lf 936825693675880460) (lf 17248690337) (lf 17248690337)) (node (lf 3178761) (lf 1153009475872096282) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 1135026961791287386) (lf 12013838499) (lf 12013838499)) (node (lf 47834057990211) (lf 981896875664425036) (lf 47834057990211) (lf 47834057990211)) (node (lf 811051) (lf 936831195395260430) (lf 811051) (lf 811051)) (node (lf 3408207) (lf 999887084515459104) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335431) (lf 783720902088310828) (lf 8560172056890246201400) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 927836088755142700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929432590) (lf 792711606386950158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056371) (lf 1044936275599491092) (lf 2056371) (lf 2056371))) (node (node (lf 9887797105876965343236) (lf 119858848129114) (lf 140753058463836) (lf 9887797105876965343236)) (node (lf 97318457409704) (lf 113261777895478) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711885001) (lf 1022420481317765168) (lf 16711885001) (lf 16711885001)) (node (lf 68727329235005) (lf 891813891356016696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5972959257) (lf 112159112216652) (lf 5972959257) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 981896874993221686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 7674566187574735667212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 1153024869035114522) (lf 3195157) (lf 3195157))) (node (node (lf 810742502000967812) (lf 1135033558861054054) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973286981) (lf 113257214672974) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1153009475066789902) (lf 1663147) (lf 1663147)) (node (lf 3342681) (lf 1153049058962374692) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1613957) (lf 94565516541959) (lf 936853188714823740) (lf 1613957)) (node (lf 130304812884109) (lf 1144008871808630828) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 124807857881108) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523817079) (lf 828747003898298394) (lf 8523817079) (lf 8523817079))) (node (node (lf 783705509597364358) (lf 138550545801340) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447603) (lf 1116994974249844794) (lf 103916265447603) (lf 103916265447603)) (node (lf 1126021967331803290) (lf 140754334187576) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1720444884832141406) (lf 108864403062854) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 12550627467) (lf 113258623959118) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 1135043453861691446) (lf 16980091053) (lf 16980091053)) (node (lf 9076870067985174806694) (lf 7674674273965792755724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195179) (lf 6936768493214165762080) (lf 3195179) (lf 3195179))) (node (node (lf 1035923583015338118) (lf 1144052852877934716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 7517012054) (lf 5302231115) (lf 5302231115)) (node (lf 138554371571884) (lf 828740402936217614) (lf 138554371571884) (lf 138554371571884)) (node (lf 3359079) (lf 8191291208715307974694) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1187975) (lf 95666437914670) (lf 140750777466950) (lf 1187975)) (node (lf 11142328842320922066958) (lf 1116991675312308270) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107619411) (lf 17181728918) (lf 6107619411) (lf 6107619411)) (node (lf 66527500640313) (lf 891800697216483360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 9060614198) (lf 9731956877) (lf 9731956877)) (node (lf 3825655833) (lf 1135020367875637326) (lf 3825655833) (lf 3825655833)) (node (lf 8523604055) (lf 1044959922079203408) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002361) (lf 114359276372048) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6375612431) (lf 8926396502) (lf 6375612431) (lf 6375612431)) (node (lf 1597507) (lf 981886980865081402) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 1153049057351761932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440955) (lf 891817190561988640) (lf 3440955) (lf 3440955))) (node (node (lf 11879653541) (lf 98967589929004) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140427) (lf 9372081016405773746266) (lf 51132727140427) (lf 51132727140427)) (node (lf 17114718383) (lf 1153035863346249742) (lf 17114718383) (lf 17114718383)) (node (lf 3482023) (lf 999903582692818992) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3473789) (lf 1153049059767681072) (lf 548871)) (node (lf 11745452195) (lf 9297996777246626889772) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027648652) (lf 1022408384273760268) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811059) (lf 140748226035732) (lf 811059) (lf 811059))) (node (node (lf 9597722763) (lf 112162266718284) (lf 1153049061244076102) (lf 9597722763)) (node (lf 3288719405) (lf 1035923578652753966) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856315822150) (lf 140752723378208) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9187586568371679461560) (lf 104465417027632) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1243006692703223812) (lf 102262098051079) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104749883086422042) (lf 1135033562015170662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752388227232) (lf 792716007184924684) (lf 140752388227232) (lf 140752388227232)) (node (lf 3293449) (lf 6789194537325686030362) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1144034161180262490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 1035940071998275660) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941731) (lf 1044917586452348942) (lf 1941731) (lf 1941731)) (node (lf 3211601) (lf 6936768495413189017636) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 98967590330412) (lf 1153030368606601272) (lf 1597579)) (node (lf 103915460059301) (lf 1116987273641639980) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 1044959917650018318) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 140750105313300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758472331) (lf 12080701540) (lf 13758472331) (lf 13758472331)) (node (lf 97318323159184) (lf 126455917625398) (lf 97318323159184) (lf 97318323159184)) (node (lf 51133398278171) (lf 1044959919931719728) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050675216444) (lf 999900282413105208) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14563877015) (lf 112157702848517) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 113257214492726) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798886) (lf 8560027917512914272268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 1153030366593335322) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 136348368306288) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 9371981930616901648462) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 855775198195269646) (lf 8389533805) (lf 8389533805)) (node (lf 3473755) (lf 7674638259462424887334) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 1116987273641295879) (lf 1153029269363392572) (lf 581639)) (node (lf 8707709976289488486540) (lf 1135001672419770412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 127558583386132) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800679) (lf 936833394955386906) (lf 8523800679) (lf 8523800679))) (node (node (lf 927837190347636870) (lf 139650057429118) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 846777897163571364) (lf 112162266333260) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 191321265094732) (lf 124807186972732) (lf 191321265094732) (lf 191321265094732)) (node (lf 141304358953183) (lf 122058542596190) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805797005) (lf 113258758275150) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044462) (lf 918836586081779770) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273498665) (lf 855787292689137676) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408175) (lf 1153018272367902752) (lf 3408175) (lf 3408175))) (node (node (lf 3825541159) (lf 7527055302971760164908) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 138546787516502) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 8560136005003482988558) (lf 7584211023) (lf 7584211023)) (node (lf 3506535) (lf 1153043561538371622) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1187973) (lf 95666572230702) (lf 140753059168360) (lf 1187973)) (node (lf 97318524477583) (lf 95665028251694) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 1022413882771505178) (lf 1728659) (lf 1728659)) (node (lf 13872496543862660726840) (lf 999887088273571872) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805715085) (lf 138547525812278) (lf 10805715085) (lf 10805715085)) (node (lf 8120639529) (lf 12080513110) (lf 8120639529) (lf 8120639529)) (node (lf 17114587343) (lf 140752387334238) (lf 17114587343) (lf 17114587343)) (node (lf 141304291885304) (lf 999917874599149656) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 157236471267342) (lf 138547391594582) (lf 157236471267342) (lf 157236471267342)) (node (lf 13624729795) (lf 1116994970223149114) (lf 13624729795) (lf 13624729795)) (node (lf 128108541313192) (lf 1044913185855012878) (lf 128108541313192) (lf 128108541313192)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935))) (node (node (lf 15637815465) (lf 98967590141996) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140421) (lf 136347495825508) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454063665) (lf 1044913185855602702) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424627) (lf 8560172052492199690288) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 8560136028093227171896) (lf 286739)) (node (lf 12550758539) (lf 918828888695078956) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 1022431474018287628) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056437) (lf 882802288551657492) (lf 2056437) (lf 2056437))) (node (node (lf 10403045515) (lf 113261778362446) (lf 999913472794525776) (lf 10403045515)) (node (lf 3288702993) (lf 9150620984139798331438) (lf 3288702993) (lf 3288702993)) (node (lf 66526426882073) (lf 1022418281623388198) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040507) (lf 972874286602321968) (lf 1040507) (lf 1040507))) (node (node (lf 83573018345606) (lf 1135009369000722437) (lf 83573018345606) (lf 83573018345606)) (node (lf 103916399648923) (lf 139650057355376) (lf 103916399648923) (lf 103916399648923)) (node (lf 843875) (lf 936831195261042700) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1153018271965249562) (lf 3244301) (lf 3244301))) (node (node (lf 10773348921001831055364) (lf 136348368306276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035941177416278150) (lf 1035941170838683726) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958115) (lf 855768601125404686) (lf 1958115) (lf 1958115)) (node (lf 3359063) (lf 8191183121224739258404) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 927836090298646572) (lf 8560226100085774745656) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 8486484153190006341676) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 124804904730644) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 140751447654420) (lf 8389566565) (lf 8389566565))) (node (node (lf 13758734477) (lf 12080701552) (lf 13758734477) (lf 13758734477)) (node (lf 3691405331) (lf 139650057355318) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357961242) (lf 124807321944120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 891816090379272252) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 972878685320454294) (lf 1117004866700378188) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107381) (lf 119854284357686) (lf 12685107381) (lf 12685107381)) (node (lf 131407277777063) (lf 7231916387398939181068) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522847) (lf 999883785980575770) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 138547525812336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 9298276019115222040654) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 7674638246268285353998) (lf 7315693645) (lf 7315693645)) (node (lf 3277149) (lf 7674674288259443916838) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1630343) (lf 98967724548142) (lf 8560226102284798001212) (lf 1630343)) (node (lf 26941189349391) (lf 98967723884590) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396716465226405969936) (lf 96767090384944) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986798647) (lf 140747824349210) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473615) (lf 113258757996598) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675319574692) (lf 1117004869854494796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232909938767) (lf 17181925566) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358756543) (lf 140750642921540) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103364831690892) (lf 1135020364855738446) (lf 103364831690892) (lf 103364831690892)) (node (lf 4094107697) (lf 927843785336537146) (lf 4094107697) (lf 4094107697)) (node (lf 66527500754985) (lf 7674737324360576057356) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359031) (lf 7969822190140798730272) (lf 3359031) (lf 3359031))) (node (node (lf 7046766629) (lf 783720899873718316) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1144052852273938518) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 140750240202766) (lf 7449927727) (lf 7449927727)) (node (lf 3391851) (lf 8560118009296671146032) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1253521) (lf 1135002772669693998) (lf 1153043563551637572) (lf 1253521)) (node (lf 131403519221903) (lf 837765195719196718) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 1022431474957811738) (lf 16443449541) (lf 16443449541)) (node (lf 136905775456441) (lf 90170020560932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027071633) (lf 927843786880041018) (lf 14027071633) (lf 14027071633)) (node (lf 136901614280857) (lf 119858847842394) (lf 136901614280857) (lf 136901614280857)) (node (lf 17248805081) (lf 5903597691702104670220) (lf 17248805081) (lf 17248805081)) (node (lf 3293443) (lf 127553416003676) (lf 3293443) (lf 3293443))) (node (node (lf 270353) (lf 139647037456470) (lf 270353) (lf 270353)) (node (lf 11953832472922519257092) (lf 9371981919621785370682) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909421) (lf 738672811790598158) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 1153030366995988512) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 918828887084285996) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1144052852273938532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510795824) (lf 87970996813844) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375481) (lf 1153030368069730352) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 999903583229689912) (lf 1335429)) (node (lf 33538393350157) (lf 9371864818334892130348) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 1022401787338113038) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 104465953128468) (lf 2023651) (lf 2023651))) (node (node (lf 13624369291) (lf 12080701526) (lf 1153049061915164752) (lf 13624369291)) (node (lf 7583703057) (lf 1144009971320356910) (lf 7583703057) (lf 7583703057)) (node (lf 2040025) (lf 1022439172344627238) (lf 2040025) (lf 2040025)) (node (lf 2089211) (lf 140749300744240) (lf 2089211) (lf 2089211))) (node (node (lf 2214797333) (lf 1144016568860000314) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 102260353220662) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 140747555831820) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 8191183115727181119514) (lf 3211535) (lf 3211535))) (node (node (lf 99517413531813) (lf 139647037456484) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 1144027563506188366) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 855771899660337166) (lf 1859787) (lf 1859787)) (node (lf 3490135) (lf 882795693092667428) (lf 3490135) (lf 3490135)))) (node (node (node (lf 303109) (lf 94564711235591) (lf 140749837140024) (lf 303109)) (node (lf 130304007577741) (lf 1035922479141126188) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 124806381305876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072821) (lf 140752387293204) (lf 2072821) (lf 2072821))) (node (node (lf 5301723147) (lf 136351522545784) (lf 5301723147) (lf 5301723147)) (node (lf 12148170899) (lf 981886985428484154) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 1044959920468590648) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703804) (lf 999902481436360764) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6107127819) (lf 113258623844430) (lf 6107127819) (lf 6107127819)) (node (lf 16980091067) (lf 1117019159478976566) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266394310) (lf 8560081960708442816524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 6789149504627947126816) (lf 3309861) (lf 3309861))) (node (node (lf 783718705347707014) (lf 1135043454599921784) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 1117012562409111638) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 1153018271159943182) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 891817190964641830) (lf 3375461) (lf 3375461)))) (node (node (node (lf 204817) (lf 927837189810274350) (lf 140750105575484) (lf 204817)) (node (lf 11142328842871013457958) (lf 98967724146734) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14027432137) (lf 124808529625168) (lf 14027432137) (lf 14027432137)) (node (lf 17114783975) (lf 828750302433181728) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 119855827861558) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759429439526) (lf 113261778075726) (lf 1396180759429439526) (lf 1396180759429439526)) (node (lf 6376087631) (lf 1044959921408114758) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106302) (lf 999907978994499654) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12617728140) (lf 119852807929863) (lf 12617728140) (lf 12617728140)) (node (lf 175925887434800) (lf 102262098280506) (lf 175925887434800) (lf 175925887434800)) (node (lf 66527500738601) (lf 1153040261258608652) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522871) (lf 7674692299359418548256) (lf 3522871) (lf 3522871))) (node (node (lf 11342766245) (lf 98967589666860) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1135026961187209306) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 8191246159524894654478) (lf 17114718439) (lf 17114718439)) (node (lf 3375473) (lf 8191201142220318539824) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1646745) (lf 12080685110) (lf 8191291226307494019142) (lf 1646745)) (node (lf 131403384938639) (lf 927837188266770478) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154915823812) (lf 1022413883174158368) (lf 134154915823812) (lf 134154915823812)) (node (lf 136905641107641) (lf 828753600968065062) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1812111379) (lf 102263507681338) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424494424216) (lf 1144034164200161370) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17248805025) (lf 738667307118788620) (lf 17248805025) (lf 17248805025)) (node (lf 3482023) (lf 140753058840680) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 119855693824090) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 9298276008120105762874) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 846759202847686670) (lf 909411) (lf 909411)) (node (lf 3342661) (lf 8560226086891635212320) (lf 3342661) (lf 3342661))) (node (node (lf 3154468899) (lf 1135001672419295276) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323589) (lf 9298276032309361573990) (lf 130306155323589) (lf 130306155323589)) (node (lf 958563) (lf 114359276273684) (lf 958563) (lf 958563)) (node (lf 3473785) (lf 8560226095687728234544) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 140749300269104) (lf 90119)) (node (lf 11611234467) (lf 8486340038001930223660) (lf 11611234467) (lf 11611234467)) (node (lf 936861435992506508) (lf 124803965157388) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 792721498568917012) (lf 974931) (lf 974931))) (node (node (lf 1812045835) (lf 102266661453831) (lf 1153040265150922822) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 8486484154289517969454) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254343) (lf 1022435873407041568) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812360920) (lf 1044926383082242086) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013756563) (lf 1035930177937129530) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281258) (lf 139650057355364) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140752388292816) (lf 999876089398591500) (lf 140752388292816) (lf 140752388292816)) (node (lf 3211529) (lf 1153011674895384602) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 1135026961187028999) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 981896876469731404) (lf 56630151012419) (lf 56630151012419)) (node (lf 614443) (lf 972859992414289934) (lf 614443) (lf 614443)) (node (lf 3440975) (lf 140748226527264) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597575) (lf 783720902222528556) (lf 1153029269094957112) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 9150512896649229615148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 1022418280012775438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859795) (lf 140749836845076) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 12080414725) (lf 1153049062854688862) (lf 81000834017446539126980612)) (node (lf 797232803100295312) (lf 12080300086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711884953) (lf 1022425978875985968) (lf 16711884953) (lf 16711884953)) (node (lf 68726792364093) (lf 936849887629803576) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5973155865) (lf 981896877879017548) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 112157702848566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 104463940157466) (lf 3227925) (lf 3227925))) (node (node (lf 810742502202318980) (lf 1135033558995271782) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028805) (lf 1135020364117344334) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 8560027918612425900046) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359067) (lf 6789194543922755797030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 94567060602924) (lf 999903583498125372) (lf 1105927)) (node (lf 6936768500368374268044) (lf 1035922479812231212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 124808529051668) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 104463940632602) (lf 8121147495) (lf 8121147495))) (node (node (lf 927820697673220230) (lf 139650057355269) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 1135009372759359546) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020317460381850) (lf 124807321976892) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1720444884832075870) (lf 114361961201744) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 14698111115) (lf 113258758176846) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429913260) (lf 1144050653250650166) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1908841) (lf 8191183108030599725068) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 855780696961450016) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 810743601981407276) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 136347495727190) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 8191183109130111352846) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 1153035864956862502) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1253511) (lf 1035923580733145134) (lf 140751448555600) (lf 1253511)) (node (lf 105015240155307) (lf 1135006073821823022) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586627) (lf 17181925526) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 936836693490270240) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805715087) (lf 136348502523958) (lf 10805715087) (lf 10805715087)) (node (lf 8120639543) (lf 1144027567130394702) (lf 8120639543) (lf 8120639543)) (node (lf 8523604047) (lf 140752723771472) (lf 8523604047) (lf 8523604047)) (node (lf 17249067261) (lf 999913476552638544) (lf 17249067261) (lf 17249067261))) (node (node (lf 6375563279) (lf 9060614230) (lf 6375563279) (lf 6375563279)) (node (lf 4765294659) (lf 9298140900131284402234) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915945) (lf 82472901705742) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 936853186835775520) (lf 3473723) (lf 3473723))) (node (node (lf 12416524453) (lf 981883686356729900) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 126451354222692) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 8191327224318187470862) (lf 16040714415) (lf 16040714415)) (node (lf 3506545) (lf 140750240481328) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 855787295641927736) (lf 155659)) (node (lf 12550791339) (lf 9371783753541599313964) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1022413881831981068) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 828752495148040212) (lf 679987) (lf 679987))) (node (node (lf 10403029131) (lf 112162266251271) (lf 8191327260602071187536) (lf 10403029131)) (node (lf 62125695688749) (lf 95665028628526) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248672326) (lf 1022408385884373028) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854497302006923448) (lf 882802294054748208) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 151734014066692) (lf 102263641997370) (lf 151734014066692) (lf 151734014066692)) (node (lf 105016045559987) (lf 1144040761269928038) (lf 105016045559987) (lf 105016045559987)) (node (lf 140751985574048) (lf 828744804203954188) (lf 140751985574048) (lf 140751985574048)) (node (lf 3326217) (lf 6936768489915630878746) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 8926396516) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 1117004865827897420) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056429) (lf 140747555848206) (lf 2056429) (lf 2056429)) (node (lf 3244369) (lf 855780697229885476) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 94566925910060) (lf 7969930289725995352120) (lf 1335443)) (node (lf 95119232770189) (lf 1135001672419557420) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945487) (lf 140752723230734) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007157) (lf 118760007204884) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 126455917879398) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 12080513078) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1044931878828441648) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020088513050138345532) (lf 1044936278686892088) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12416458905) (lf 112159112429644) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 7516897334) (lf 68723570860077) (lf 68723570860077)) (node (lf 108202919607636519910162470) (lf 1153011673955860492) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3359007) (lf 7969930273233320935450) (lf 3359007) (lf 3359007))) (node (node (lf 56628540203047) (lf 136347495825415) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1117005965339525198) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 1153012773601722382) (lf 7584194637) (lf 7584194637)) (node (lf 3490139) (lf 8560081975002093977638) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171591) (lf 1116987274648551468) (lf 8560181066288524214332) (lf 1171591)) (node (lf 8707709974640019669132) (lf 1144008871808729132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226540220488) (lf 17181728788) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523800663) (lf 84672462422042) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 102263507337270) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 981896881033134156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1567320846287716428) (lf 1022439173821022268) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 141304358953151) (lf 127556100735080) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684894363) (lf 1117005966212005966) (lf 12684894363) (lf 12684894363)) (node (lf 17047216314) (lf 927843783591706682) (lf 17047216314) (lf 17047216314)) (node (lf 66528037642343) (lf 1153024868095590412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 855785095008026656) (lf 3440943) (lf 3440943))) (node (node (lf 7046766631) (lf 7600842279266732589100) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 139646433362006) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 1153024868229808142) (lf 7584210991) (lf 7584210991)) (node (lf 3539303) (lf 1153049059096592422) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1253509) (lf 1116988374025961518) (lf 8560181070686570725444) (lf 1253509)) (node (lf 131403519221927) (lf 1116988373153005614) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569923) (lf 1022418280818081818) (lf 14698569923) (lf 14698569923)) (node (lf 13872496542763149099064) (lf 1044923084547358752) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11879456909) (lf 139646903238710) (lf 11879456909) (lf 11879456909)) (node (lf 8120639513) (lf 136351522422870) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612367) (lf 140753059471464) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162371) (lf 1044953870872936536) (lf 3162371) (lf 3162371))) (node (node (lf 157236471218190) (lf 138546787303431) (lf 157236471218190) (lf 157236471218190)) (node (lf 14161600707) (lf 1035930176393625658) (lf 14161600707) (lf 14161600707)) (node (lf 1117020816129196200) (lf 140747017977870) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375425) (lf 882793494069411872) (lf 3375425) (lf 3375425))) (node (node (lf 15637881001) (lf 1116991675178090540) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 138546787516516) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 1153043559927758862) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3506547) (lf 1153029268558086192) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 1153024871048380472) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8486421102795223040044) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 1044959917515800588) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007267) (lf 936845484885409812) (lf 2007267) (lf 2007267))) (node (node (lf 11476787339) (lf 12080300037) (lf 140751447752784) (lf 11476787339)) (node (lf 7583703085) (lf 9298194936729743179822) (lf 7583703085) (lf 7583703085)) (node (lf 1549287205854838808) (lf 1022425978204897318) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007707) (lf 96767090327600) (lf 1007707) (lf 1007707))) (node (node (lf 10201784454) (lf 1135009369605242938) (lf 10201784454) (lf 10201784454)) (node (lf 103916399583387) (lf 1135043457619820664) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 972859992280072204) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 855785094605373466) (lf 3260685) (lf 3260685))) (node (node (lf 95119098552483) (lf 136348502524004) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035941177349128326) (lf 113257214558286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056431) (lf 7674539167076483022862) (lf 2056431) (lf 2056431)) (node (lf 3408215) (lf 1153024869706203172) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 981879285692973100) (lf 1153035866164822072) (lf 1089541)) (node (lf 130304007577765) (lf 981879284283686956) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 124805307432980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 999917870841004052) (lf 16980582645) (lf 16980582645))) (node (node (lf 7527046280383705464964) (lf 136351522422789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 918836590645182522) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357895706) (lf 1022431476971077688) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975724) (lf 936852086653059132) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 1135019265344110668) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 7517012022) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 7674638245168773726220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178789) (lf 1153043560733065242) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553286) (lf 139646903238768) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 9372062995410194464846) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 792711605917188110) (lf 7315693613) (lf 7315693613)) (node (lf 3342685) (lf 8560118003799113007142) (lf 3342685) (lf 3342685)))) (node (node (node (lf 204807) (lf 95666437537838) (lf 1153035866433257532) (lf 204807)) (node (lf 26941189316623) (lf 837768498414829614) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 124806382141488) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 738678309885607968) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957263) (lf 8926183478) (lf 5435957263) (lf 5435957263)) (node (lf 1098981675520925860) (lf 1135019268364009548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 69825364451415) (lf 1022431477910601798) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310257855) (lf 936857584211198022) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10738679948) (lf 1144027563976278094) (lf 10738679948) (lf 10738679948)) (node (lf 4094107681) (lf 9298086856935755857978) (lf 4094107681) (lf 4094107681)) (node (lf 66528037642341) (lf 7969885229540465754124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408183) (lf 8191183119025716002848) (lf 3408183) (lf 3408183))) (node (node (lf 3825606697) (lf 9150368781461153497132) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 119854284439642) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 8560172033800502018062) (lf 8523735119) (lf 8523735119)) (node (lf 3457387) (lf 1153022671488221232) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1384593) (lf 1144009971790233646) (lf 1153049061109858372) (lf 1384593)) (node (lf 96218744414351) (lf 918829989012013102) (lf 96218744414351) (lf 96218744414351)) (node (lf 134154915823812) (lf 1044959918455324698) (lf 134154915823812) (lf 134154915823812)) (node (lf 136905775325369) (lf 999889287296827428) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14027202705) (lf 102263507566650) (lf 14027202705) (lf 14027202705)) (node (lf 101716906541208) (lf 119858847940698) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967054497) (lf 7674485122781442850828) (lf 14967054497) (lf 14967054497)) (node (lf 3326211) (lf 17181098076) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 119855693725786) (lf 1319065) (lf 1319065)) (node (lf 11953940561512800755716) (lf 1116994970223247418) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 893027) (lf 747680011045355534) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 7969930276531855818784) (lf 3227973) (lf 3227973))) (node (node (lf 3020251171) (lf 981879282806997036) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082885) (lf 1117019159479058534) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488242360368) (lf 96767089967124) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3408249) (lf 7969930285327948841008) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1044939579503476792) (lf 1597573)) (node (lf 33538124849165) (lf 927836087010312236) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197523471) (lf 1022405085873045518) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023635) (lf 882806686598234132) (lf 2023635) (lf 2023635))) (node (node (lf 7453250302387237781643) (lf 119858847760389) (lf 999917870841036888) (lf 7453250302387237781643)) (node (lf 97318524526761) (lf 9298276001523035996206) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777817) (lf 1044959919260631078) (lf 1777817) (lf 1777817)) (node (lf 2056411) (lf 846777895082229816) (lf 2056411) (lf 2056411))) (node (node (lf 3825410069) (lf 1144016568994218042) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 102261292744758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 6493974566855176880140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 8560117997202043240474) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 126451354222599) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 981897975981359182) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 7674566188674247294990) (lf 1859755) (lf 1859755)) (node (lf 3539287) (lf 1153035864822644772) (lf 3539287) (lf 3539287)))) (node (node (node (lf 565253) (lf 94567060504620) (lf 8560289150480558047288) (lf 565253)) (node (lf 103915460010125) (lf 94565517000748) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 124806918242324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549813) (lf 140753058463764) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301985295) (lf 138550545711109) (lf 5301985295) (lf 5301985295)) (node (lf 12550824099) (lf 102266661797946) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1130531062167699512) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 1044938477710147644) (lf 2089087) (lf 2089087))) (node (node (lf 6107389979) (lf 113258758062158) (lf 6107389979) (lf 6107389979)) (node (lf 12685058221) (lf 136347495825462) (lf 12685058221) (lf 12685058221)) (node (lf 9076870068535266394278) (lf 1153018271025725452) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 855775199403229216) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 1144050653720461432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1135026961187029078) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 855785093800067086) (lf 16980484301) (lf 16980484301)) (node (lf 3391845) (lf 936853187238428710) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598033) (lf 95666572017710) (lf 8560289152679581302844) (lf 598033)) (node (lf 91277957880799342247591950) (lf 981883686490947630) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027432081) (lf 124809469149278) (lf 14027432081) (lf 14027432081)) (node (lf 139654621749478) (lf 846764700942696480) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 3288604689) (lf 8926298166) (lf 3288604689) (lf 3288604689)) (node (lf 1396180759362289702) (lf 1035941176073306190) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 8523604059) (lf 140752723689542) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 1044943975268286534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12617777292) (lf 119855827861590) (lf 12617777292) (lf 12617777292)) (node (lf 175925887434784) (lf 1116994970223034426) (lf 175925887434784) (lf 175925887434784)) (node (lf 66528037642313) (lf 140746884349964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 8191201133424225517600) (lf 3277113) (lf 3277113))) (node (node (lf 11879653543) (lf 837768498280611884) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 1144034160576168026) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 1153030365788028942) (lf 16040911055) (lf 16040911055)) (node (lf 3408241) (lf 1153024870511509552) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646761) (lf 12080037895) (lf 8560226107782356140102) (lf 1646761)) (node (lf 7010555477762724118670) (lf 9298086850338686091310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16376283332) (lf 1022418281220735008) (lf 16376283332) (lf 16376283332)) (node (lf 141303956185305) (lf 104464745938982) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10109185075051814354963) (lf 102263641899066) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 136351858360472) (lf 126455917625444) (lf 136351858360472) (lf 136351858360472)) (node (lf 17248755921) (lf 792710503452540940) (lf 17248755921) (lf 17248755921)) (node (lf 3514795) (lf 6789122479731647971354) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 119855828041818) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 8043708269816829296716) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 104463672131598) (lf 909387) (lf 909387)) (node (lf 3342663) (lf 1153035864554209312) (lf 3342663) (lf 3342663))) (node (node (lf 3959808043) (lf 1144008871808253996) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1135043453861691504) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 122055857782804) (lf 958547) (lf 958547)) (node (lf 3539321) (lf 1153035865627951152) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 8560289146082511536176) (lf 155655)) (node (lf 12550774955) (lf 837764096207568940) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697804) (lf 124804637229068) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974899) (lf 936836688792256532) (lf 974899) (lf 974899))) (node (node (lf 2885787659) (lf 102266662084666) (lf 999907975236386886) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 981880383795314734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 124805307924512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 140748629655590) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 102262098051077) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281242) (lf 126455917707366) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 122060287901856) (lf 720658413146865676) (lf 122060287901856) (lf 122060287901856)) (node (lf 3227913) (lf 855775199000576026) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 1135026961925505114) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 9298140910026889052236) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 82472902295566) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457359) (lf 1153043561135718432) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204363) (lf 98967589584901) (lf 7674737348549831868472) (lf 1204363)) (node (lf 103915728511147) (lf 94564711579692) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 1022425976594284558) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 882808885621522452) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121270329483268) (lf 12080685156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318457409680) (lf 119858847760438) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 1022431476434206768) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347548) (lf 972878684648833080) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780631) (lf 981896878013235276) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 113255469662262) (lf 1548349) (lf 1548349)) (node (lf 57731273252903) (lf 720652912367501324) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 999903581216423962) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 1144040758250029158) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1035941171509903438) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 1153011674090078222) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 6936768496512700645414) (lf 3391835) (lf 3391835)))) (node (node (node (lf 122887) (lf 1116987273641295877) (lf 140750240579644) (lf 122887)) (node (lf 8707709976289488486564) (lf 9150620983040286703660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 15234465812) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 882790199426842650) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 139650057412734) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 1144016572014116922) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956382669815962) (lf 1022425979681292348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529118) (lf 118760007712856) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698373275) (lf 1035941173053407310) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866543) (lf 7600977394952135344186) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 8560117989505461846028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 7674638256163890004000) (lf 3457325) (lf 3457325))) (node (node (lf 2751782949) (lf 783720896786710572) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 126451354222678) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 8560117990604973473806) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 999890383050342438) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384583) (lf 1035923580867362862) (lf 122058542137436) (lf 1384583)) (node (lf 97318524510351) (lf 95663283421230) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794259) (lf 1022405086678351898) (lf 1794259) (lf 1794259)) (node (lf 13872496543863466164280) (lf 972865490509299744) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879456911) (lf 138547391594550) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136297) (lf 119858847760470) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967070927) (lf 140754334384208) (lf 14967070927) (lf 14967070927)) (node (lf 17249067257) (lf 1044949472826425424) (lf 17249067257) (lf 17249067257))) (node (node (lf 157236471267354) (lf 136348368306262) (lf 157236471267354) (lf 157236471267354)) (node (lf 13356277955) (lf 1035930175722520634) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093896) (lf 792711602964168718) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506491) (lf 999903581619077152) (lf 3506491) (lf 3506491))) (node (node (lf 15637749925) (lf 98967590043692) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 1117019159478976612) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722695729) (lf 1153040261392826382) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359091) (lf 7674728336952530599984) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3539325) (lf 7674692312553558081592) (lf 286731)) (node (lf 11745452171) (lf 7600977387255553949740) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139655) (lf 1022418279878557708) (lf 44535523139655) (lf 44535523139655)) (node (lf 111830139851395718072385586) (lf 882795691481792532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476770955) (lf 112162266734668) (lf 8560262142076933308496) (lf 11476770955)) (node (lf 7583703087) (lf 1116988373153382446) (lf 7583703087) (lf 7583703087)) (node (lf 1777753) (lf 1044959919126413348) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 891809493309505584) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 151734215417860) (lf 1116994971095728186) (lf 151734215417860) (lf 151734215417860)) (node (lf 105016045559979) (lf 136351522422896) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 104463672115212) (lf 1859683) (lf 1859683)) (node (lf 3178765) (lf 855780696558796826) (lf 3178765) (lf 3178765))) (node (node (lf 10773096719422698307588) (lf 7517011975) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486430125394151096454) (lf 9298276018015710412876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 6493947546356924235790) (lf 1941707) (lf 1941707)) (node (lf 3260753) (lf 1153018272636338212) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597587) (lf 837764097616855084) (lf 936849883737489464) (lf 1597587)) (node (lf 103915460059277) (lf 1144008871808516140) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 140754333843470) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 972891874627551252) (lf 8389599349) (lf 8389599349))) (node (node (lf 11611021453) (lf 126455917895782) (lf 11611021453) (lf 11611021453)) (node (lf 3959873587) (lf 136351522422838) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 140752723509296) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852565098911132447113276) (lf 140749837615160) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563942553) (lf 112157702848519) (lf 14563942553) (lf 14563942553)) (node (lf 8389107757) (lf 136347495612470) (lf 8389107757) (lf 8389107757)) (node (lf 108203214782563297027211302) (lf 8560036924712169029644) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408159) (lf 1153035864151556122) (lf 3408159) (lf 3408159))) (node (node (lf 88858040197222780681601030) (lf 136348502524016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 1135020364117442638) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 6789194530728616263694) (lf 7584194605) (lf 7584194605)) (node (lf 3539291) (lf 1153018272770555942) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 1135001673158066220) (lf 1153030368875036732) (lf 1237127)) (node (lf 8707709976289488437388) (lf 9298276000423524368428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396576851988690042896) (lf 124804905746458) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 999883789738688538) (lf 8523800631) (lf 8523800631))) (node (node (lf 1140973581) (lf 102263641554998) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675520925874) (lf 112162266447948) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 191323345494092) (lf 1044959920737026108) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304358887647) (lf 17181425814) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12684845197) (lf 1117005966346223694) (lf 12684845197) (lf 12684845197)) (node (lf 139650796044462) (lf 927843784531230778) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243913) (lf 882809989965053964) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 7305739403486046912544) (lf 3457327) (lf 3457327))) (node (node (lf 3288670245) (lf 783720898934194220) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1135043453861691478) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 891817189354029070) (lf 8523735143) (lf 8523735143)) (node (lf 3309929) (lf 855785096081768496) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1384581) (lf 1116988374160179246) (lf 1153035866970128452) (lf 1384581)) (node (lf 105015240155279) (lf 1135002771930923054) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 1022420479841370138) (lf 14698569875) (lf 14698569875)) (node (lf 141303956300009) (lf 140748227002400) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 918836587625283642) (lf 14026940557) (lf 14026940557)) (node (lf 11511308765289750265880) (lf 138550545711190) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139652943790286) (lf 639588114242846732) (lf 139652943790286) (lf 139652943790286)) (node (lf 3219847) (lf 140751985098840) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 138547525812310) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9150620990736868098106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117020816129196200) (lf 693636815516811278) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408193) (lf 8560172043696106668064) (lf 3408193) (lf 3408193))) (node (node (lf 8560118009301034123428) (lf 1135006073687605292) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140365) (lf 139646433362020) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992432) (lf 1153049057485979662) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539315) (lf 7674737344151785357360) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 936853188446388280) (lf 1138821)) (node (lf 33538393350181) (lf 918828889500385324) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 124804099375118) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 999895880608120852) (lf 2007251) (lf 2007251))) (node (node (lf 13624270987) (lf 12080685142) (lf 8560289163674697580624) (lf 13624270987)) (node (lf 62125695672337) (lf 1116988373153480750) (lf 62125695672337) (lf 62125695672337)) (node (lf 1549304248486395928) (lf 1022431475763118118) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1007675) (lf 999895884366594096) (lf 1007675) (lf 1007675))) (node (node (lf 10134634630) (lf 1135009369000722439) (lf 10134634630) (lf 10134634630)) (node (lf 105015911276715) (lf 1144050656874578040) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859779) (lf 999881590044344332) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 7674674281662374150170) (lf 3326221) (lf 3326221))) (node (node (lf 99517145063587) (lf 138547391594596) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 1117005965339312206) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 6493974567954688507918) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 1044939578161299492) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106501) (lf 981879285827190828) (lf 8191327247407931654200) (lf 106501)) (node (lf 103915728511117) (lf 9150566939844758159404) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 124805575901204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2040053) (lf 140751984590868) (lf 2040053) (lf 2040053))) (node (node (lf 1171471) (lf 136351522529400) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 927843789899939898) (lf 12550840499) (lf 12550840499)) (node (lf 104576584816600607743361050) (lf 1130517868027969592) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606975676) (lf 972880883672088636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644179) (lf 1144026464464650316) (lf 3959644179) (lf 3959644179)) (node (lf 12685107373) (lf 139646433263670) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 792710506405560332) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 1153049058291286042) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 139647037456496) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 9372081009808703979598) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 8191147080333092323342) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 1153022670817132582) (lf 3318163) (lf 3318163)))) (node (node (node (lf 335879) (lf 95666571755566) (lf 1153040264479834172) (lf 335879)) (node (lf 25841409253391) (lf 918833291707645998) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 12751913059) (lf 14027448521) (lf 14027448521)) (node (lf 17114800375) (lf 747685509140365344) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 9060401206) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695334) (lf 1144026467618766924) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6376087639) (lf 1022435875957178438) (lf 6376087639) (lf 6376087639)) (node (lf 140203773386943) (lf 972886381230227526) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12617777306) (lf 1144027564110495822) (lf 12617777306) (lf 12617777306)) (node (lf 4094042145) (lf 981886979388653626) (lf 4094042145) (lf 4094042145)) (node (lf 62129454227529) (lf 7969930265536739541004) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 8560118000500578123808) (lf 3424567) (lf 3424567))) (node (node (lf 7046832169) (lf 9297942734051098345516) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 1035947768579670106) (lf 14698537163) (lf 14698537163)) (node (lf 8523735087) (lf 1153029266276384782) (lf 8523735087) (lf 8523735087)) (node (lf 3539307) (lf 7231970450385677025328) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1646737) (lf 1144009971924451374) (lf 7969930297422576746566) (lf 1646737)) (node (lf 105015105904783) (lf 9298077843139431333934) (lf 105015105904783) (lf 105015105904783)) (node (lf 14497235140) (lf 1022407286104293408) (lf 14497235140) (lf 14497235140)) (node (lf 141303956283625) (lf 1044925283570614308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7674638256168252850316) (lf 102263641784378) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 136351858458792) (lf 1117012566435889242) (lf 136351858458792) (lf 136351858458792)) (node (lf 17248805073) (lf 7969633027961332547596) (lf 17248805073) (lf 17248805073)) (node (lf 3416479) (lf 1044957169407819870) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 1035947770123173978) (lf 1319057) (lf 1319057)) (node (lf 13758931139) (lf 1135009369001164858) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 792716007319142414) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 936836689597956128) (lf 3260741) (lf 3260741))) (node (node (lf 3959791659) (lf 94564711317548) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1135033558256975974) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 101165136543764) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3424633) (lf 936845485690978352) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 9060614149) (lf 140750240546872) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 927836087949836332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465414) (lf 1022407284896333838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023603) (lf 936849882931986452) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 119858848112730) (lf 1153043564893814872) (lf 1155085)) (node (lf 97318524526737) (lf 102266661453878) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711885001) (lf 1022418282294476848) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 104465953898552) (lf 2056379) (lf 2056379))) (node (node (lf 5972893717) (lf 927853682350473292) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 1035930175722176566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 6789122472035066576908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490067) (lf 1153022670011826202) (lf 3490067) (lf 3490067))) (node (node (lf 774711505958748292) (lf 126452897808486) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047028807) (lf 9150566958536455831630) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 7969714093854136991758) (lf 2056395) (lf 2056395)) (node (lf 3211609) (lf 140748494962724) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155205) (lf 94565516541957) (lf 1153043562746331192) (lf 1155205)) (node (lf 130304812884133) (lf 1116987273641754668) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 124807186710548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007221) (lf 720660612841209882) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723237347941498886) (lf 138550545784956) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 1035930180957028410) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868874) (lf 140749837197368) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902529118) (lf 140750106050620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 981897977390645326) (lf 12550627475) (lf 12550627475)) (node (lf 139100905971885) (lf 138546787516470) (lf 139100905971885) (lf 139100905971885)) (node (lf 8781695141208057757862) (lf 855785093665849356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 8560036935707285307424) (lf 3227943) (lf 3227943))) (node (node (lf 1035920284480454790) (lf 1144050653854679160) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 1144034160575987798) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 7305739393590442262542) (lf 16980484269) (lf 16980484269)) (node (lf 3424613) (lf 1044939578295517222) (lf 3424613) (lf 3424613)))) (node (node (node (lf 598057) (lf 981880385204600878) (lf 1153043563014766652) (lf 598057)) (node (lf 11142328842871013457934) (lf 1035926882019491886) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 941365585509941392) (lf 138003608682590) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 104464343285792) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 126452897726518) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 113261778174030) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 1022435876628267088) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099197104318) (lf 140750777139270) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2214813711) (lf 8926298198) (lf 2214813711) (lf 2214813711)) (node (lf 175925887369248) (lf 1135009369000951866) (lf 175925887369248) (lf 175925887369248)) (node (lf 66528037642281) (lf 8560289126291302236172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 8560136014899087638560) (lf 3359035) (lf 3359035))) (node (node (lf 12416524455) (lf 918833291573428268) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 9298276025712291807322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 7969930266636251168782) (lf 16040911023) (lf 16040911023)) (node (lf 3441009) (lf 882809992380973104) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7379454317793767374980) (lf 12080701494) (lf 1153035867104346182) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 9371873826633658515502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16376332484) (lf 1022420480244023328) (lf 16376332484) (lf 16376332484)) (node (lf 141303956185273) (lf 891803995751366694) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403111059) (lf 1035930175722176517) (lf 10403111059) (lf 10403111059)) (node (lf 1116994424494424216) (lf 12080513124) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564335777) (lf 828739301008375820) (lf 14564335777) (lf 14564335777)) (node (lf 3547567) (lf 855771900465643546) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1117012563281772634) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 927853680941187148) (lf 47834058006599) (lf 47834058006599)) (node (lf 909355) (lf 882787999866716174) (lf 909355) (lf 909355)) (node (lf 3375437) (lf 8560262115688654241824) (lf 3375437) (lf 3375437))) (node (node (lf 3959775267) (lf 7600896322462261133356) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 1144050653250650224) (lf 130306155323533) (lf 130306155323533)) (node (lf 958515) (lf 127553416003604) (lf 958515) (lf 958515)) (node (lf 3187075) (lf 1153040263674527792) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286727) (lf 3441021) (lf 1153043562209460272) (lf 286727)) (node (lf 11611234443) (lf 9150422824656682041388) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 1022405085738827788) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 972865486348091412) (lf 811091) (lf 811091))) (node (node (lf 5033271307) (lf 112162266251269) (lf 1153043563685855302) (lf 5033271307)) (node (lf 1450033) (lf 9298140893534214635566) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315822162) (lf 1044959918857977888) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854497302812229816) (lf 828759098526203952) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 945853788618670227) (lf 102263507779642) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11585104750433446215706) (lf 1117019163505655910) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752388292768) (lf 738672811656380428) (lf 140752388292768) (lf 140752388292768)) (node (lf 3260681) (lf 1153012774407028762) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 1144034161046044762) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 112157703045196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 999881590178562062) (lf 1958125) (lf 1958125)) (node (lf 3490127) (lf 1153049058693939232) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335435) (lf 98967590314028) (lf 8191246182614638837816) (lf 1335435)) (node (lf 97318390292621) (lf 94565516886060) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 1022431474152505358) (lf 122609573945543) (lf 122609573945543)) (node (lf 1728691) (lf 1044938474622779412) (lf 1728691) (lf 1728691))) (node (node (lf 11610988683) (lf 12080414727) (lf 11610988683) (lf 11610988683)) (node (lf 97318457376912) (lf 12080414774) (lf 97318457376912) (lf 97318457376912)) (node (lf 52233044189211) (lf 999895880944042032) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050675347516) (lf 101165136838712) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393367) (lf 112159112331340) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 981897974504865846) (lf 4094124077) (lf 4094124077)) (node (lf 108203214782563847118798918) (lf 1153009474932572172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 140750240301082) (lf 3293461) (lf 3293461))) (node (node (lf 56627600613411) (lf 136347495825413) (lf 56627600613411) (lf 56627600613411)) (node (lf 7047094345) (lf 9298194954321929224270) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 6494001589552452780046) (lf 7584194661) (lf 7584194661)) (node (lf 3440987) (lf 7305703377987562766374) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 1116987274514333740) (lf 882808887232200764) (lf 319495)) (node (lf 8707655931444491223180) (lf 1116987273641852972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 124809468690452) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 891797398681600026) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837190414786694) (lf 139650057355271) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447589) (lf 927853685504589900) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605901) (lf 1022431477239513148) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953199) (lf 12751913052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 981886983751221386) (lf 113258624057422) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819316910) (lf 8486421110491804434490) (lf 12819316910) (lf 12819316910)) (node (lf 66527500755045) (lf 1153022669072302092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 8191147090228696973344) (lf 3359023) (lf 3359023))) (node (node (lf 3288670247) (lf 6862972516317008347180) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 136347495825494) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 1153022669206519822) (lf 8523751535) (lf 8523751535)) (node (lf 3457383) (lf 140748629180454) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646727) (lf 95666438012974) (lf 140752388079710) (lf 1646727)) (node (lf 105015240155303) (lf 1035923578652377134) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728707) (lf 1022408385213284378) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466033208) (lf 87970997305376) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940559) (lf 138546787041287) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136281) (lf 12080414806) (lf 66524279136281) (lf 66524279136281)) (node (lf 17114587355) (lf 124809468690524) (lf 17114587355) (lf 17114587355)) (node (lf 17249050873) (lf 140751448227920) (lf 17249050873) (lf 17249050873))) (node (node (lf 1288081172622163982) (lf 136348502523990) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 13624713411) (lf 102262098395194) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093864) (lf 882783596853755918) (lf 136355080093864) (lf 136355080093864)) (node (lf 3522875) (lf 140750240350240) (lf 3522875) (lf 3522875))) (node (node (lf 12416589993) (lf 1035926881885274156) (lf 12416589993) (lf 12416589993)) (node (lf 51132458688525) (lf 1135033558256894052) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722499121) (lf 999877188910809102) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391859) (lf 882802290162434096) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 8191201146618365050936) (lf 548875)) (node (lf 12550758563) (lf 918828887755554860) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784587) (lf 1022425976460066828) (lf 52232238784587) (lf 52232238784587)) (node (lf 2023669) (lf 1044925280483049492) (lf 2023669) (lf 2023669))) (node (node (lf 13624254603) (lf 113261778346062) (lf 1153040265822011472) (lf 13624254603)) (node (lf 3288703017) (lf 1035923579323858990) (lf 3288703017) (lf 3288703017)) (node (lf 66526426882121) (lf 1022413883576811558) (lf 66526426882121) (lf 66526426882121)) (node (lf 1024123) (lf 936845489583292464) (lf 1024123) (lf 1024123))) (node (node (lf 83573018345606) (lf 1116994971229945914) (lf 83573018345606) (lf 83573018345606)) (node (lf 105016045559963) (lf 138550545711216) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 891795198987255820) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 8191147086930162090010) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 9060614244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 981897974504931406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 6789095451536813932558) (lf 1941675) (lf 1941675)) (node (lf 3342673) (lf 7674674287159932289060) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 837764097751072812) (lf 8191291218610912624696) (lf 1597603)) (node (lf 103915728511141) (lf 981879283478380588) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439662223) (lf 15234940948) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121131109) (lf 999913472794427412) (lf 8121131109) (lf 8121131109))) (node (node (lf 13758505101) (lf 12080685168) (lf 13758505101) (lf 13758505101)) (node (lf 3691405347) (lf 138550545711158) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961290) (lf 1022420481854636088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719085) (lf 104466222334012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14564139161) (lf 112159246647372) (lf 14564139161) (lf 14564139161)) (node (lf 103916399665325) (lf 138546787303478) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777095) (lf 6936768482219049484300) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490079) (lf 1153040262198132762) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 138547391594608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 1144027563506401358) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 855780695753490446) (lf 8389501029) (lf 8389501029)) (node (lf 3195229) (lf 855785095410679846) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1368199) (lf 98967724531758) (lf 8191291220809935880252) (lf 1368199)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 124805308399648) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 1044919786012475418) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731791) (lf 113258623778870) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319140) (lf 112162266546252) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 124808529952848) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 999906879482871876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684894349) (lf 1135020364721520718) (lf 12684894349) (lf 12684894349)) (node (lf 17047216302) (lf 8486430117691059191866) (lf 17047216302) (lf 17047216302)) (node (lf 62129454243881) (lf 1153029266142167052) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522863) (lf 7674674284960909033504) (lf 3522863) (lf 3522863))) (node (node (lf 3825541157) (lf 8043564137036567134252) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 1144050653250650198) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 999903580411117582) (lf 7449927759) (lf 7449927759)) (node (lf 3359083) (lf 8191183127821809025072) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646725) (lf 1135002772535476270) (lf 140750642446404) (lf 1646725)) (node (lf 131404458762415) (lf 8486340039101441851438) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564352197) (lf 1022425977399590938) (lf 14564352197) (lf 14564352197)) (node (lf 136905775456473) (lf 936838892513525796) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879587985) (lf 927843786745823290) (lf 11879587985) (lf 11879587985)) (node (lf 136901614280873) (lf 139650057355350) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967054545) (lf 675618018826502156) (lf 14967054545) (lf 14967054545)) (node (lf 3227907) (lf 122055857782876) (lf 3227907) (lf 3227907))) (node (node (lf 270361) (lf 139646903238742) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 9298194943326812946490) (lf 1613893) (lf 1613893)) (node (lf 136355079848104) (lf 720658413281083406) (lf 136355079848104) (lf 136355079848104)) (node (lf 3522881) (lf 1153029267484344352) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 1144013272942362668) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1135043453861691492) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225344864161882050265136) (lf 84672461881364) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3252619) (lf 8560181059691454447664) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 104465953423416) (lf 1204357)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 124804637245454) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007219) (lf 140749299908628) (lf 2007219) (lf 2007219))) (node (node (lf 11476885643) (lf 12080300039) (lf 1153043564356943952) (lf 11476885643)) (node (lf 7583703081) (lf 1135002771931398190) (lf 7583703081) (lf 7583703081)) (node (lf 1777865) (lf 1022435873809694758) (lf 1777865) (lf 1777865)) (node (lf 2072827) (lf 1044931880640380976) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1135009369739460666) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1144052855897833596) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 1044917586318131212) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 828747000005984282) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499043) (lf 139646903238756) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 1135020364117229646) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 6789122473134578204686) (lf 1958059) (lf 1958059)) (node (lf 3473751) (lf 140750240383012) (lf 3473751) (lf 3473751)))) (node (node (node (lf 172037) (lf 94566926286892) (lf 999900278654992440) (lf 172037)) (node (lf 130304812916909) (lf 9371927868729675431980) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781587041621250719886) (lf 124805710135316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16712114357) (lf 17180622868) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301739535) (lf 136351522422791) (lf 5301739535) (lf 5301739535)) (node (lf 12148170915) (lf 102266661683258) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825607806998102042) (lf 101161714286648) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606910140) (lf 103364160094268) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6107127827) (lf 1144026464598868044) (lf 6107127827) (lf 6107127827)) (node (lf 139100906021037) (lf 126451354222646) (lf 139100906021037) (lf 139100906021037)) (node (lf 135805189808295) (lf 8191147079233580695564) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260709) (lf 8560027928508030550048) (lf 3260709) (lf 3260709))) (node (node (lf 127005338427555) (lf 1135043454465704056) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 119854284357718) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 8560081961807954444302) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 1153024869840420902) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598023) (lf 837765197128482862) (lf 999902477678247996) (lf 598023)) (node (lf 11142049619144025096206) (lf 927840490962403374) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14027448465) (lf 124807858536518) (lf 14027448465) (lf 14027448465)) (node (lf 16712130791) (lf 792721505414152224) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 119855693643830) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759429439538) (lf 981897980544761934) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 69825364451407) (lf 1022439174492110918) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099734106334) (lf 108861718233158) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103364831690892) (lf 119855693643862) (lf 103364831690892) (lf 103364831690892)) (node (lf 3825606689) (lf 1035930175722405946) (lf 3825606689) (lf 3825606689)) (node (lf 62129454227497) (lf 1153035863212032012) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473719) (lf 1153022670414479392) (lf 3473719) (lf 3473719))) (node (node (lf 7046897705) (lf 9371729710346070769708) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1117012562409291866) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 891790797719519246) (lf 7449731119) (lf 7449731119)) (node (lf 3285391) (lf 846773493143404592) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1384601) (lf 12080037893) (lf 936857580318883910) (lf 1384601)) (node (lf 105015105872015) (lf 927837186521940014) (lf 105015105872015) (lf 105015105872015)) (node (lf 16376332498) (lf 1022408385615937568) (lf 16376332498) (lf 16376332498)) (node (lf 141303956283577) (lf 140748495437860) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 981886982408585274) (lf 1204243) (lf 1204243)) (node (lf 136351858458776) (lf 1135026964945403994) (lf 136351858458776) (lf 136351858458776)) (node (lf 14966988961) (lf 8559928838321111941132) (lf 14966988961) (lf 14966988961)) (node (lf 3449251) (lf 140752387752030) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 119854284357637) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 1144016568390123578) (lf 13758963909) (lf 13758963909)) (node (lf 892971) (lf 828744804338171918) (lf 892971) (lf 892971)) (node (lf 3293509) (lf 8191291205416773091360) (lf 3293509) (lf 3293509))) (node (node (lf 3020251147) (lf 94565516623916) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 1144040757645934694) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 12751912980) (lf 974965) (lf 974965)) (node (lf 3449251) (lf 8191291214212866113584) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 136348502523909) (lf 7674728341350577111096) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 8486430109994477797420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 1022408384407977998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056403) (lf 999900278654697492) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 119858847760391) (lf 140752387293276) (lf 9887652990688889487364)) (node (lf 797232803100295312) (lf 112162266251318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711884953) (lf 846773493613166640) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 882806692101259320) (lf 2072701) (lf 2072701))) (node (node (lf 3825475609) (lf 927853682484691020) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 102262098051126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598382910851810972958756) (lf 7231844329804901122060) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178773) (lf 8560136011600552755226) (lf 3178773) (lf 3178773))) (node (node (lf 810740302977712260) (lf 1117019160351539302) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 9371927887421373104206) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 8191075022739054264334) (lf 2056363) (lf 2056363)) (node (lf 3277145) (lf 1153043561404153892) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1351813) (lf 94566926385196) (lf 1153049060304551992) (lf 1351813)) (node (lf 130303739076749) (lf 1135001672419672108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 15235268628) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 792718206879268890) (lf 2023543) (lf 2023543))) (node (node (lf 113811198697611) (lf 138550545711111) (lf 113811198697611) (lf 113811198697611)) (node (lf 837768498751226002) (lf 102266661896250) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1126021967331868826) (lf 140752723574840) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1720444884832141422) (lf 107764891435076) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14698111123) (lf 981897977524863054) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 139646433361974) (lf 16980091061) (lf 16980091061)) (node (lf 9076843046387410583718) (lf 7231952416195958210572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309863) (lf 6789194540624220913696) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583082487942) (lf 1144052852743716988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 126450683117654) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7674674275065304383502) (lf 15906480301) (lf 15906480301)) (node (lf 3457381) (lf 1153030367398641702) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605869320014184452) (lf 981880385338818606) (lf 1153049060572987452) (lf 79791760605869320014184452)) (node (lf 11142328842871013425166) (lf 98967724359726) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 127558583763048) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 882793497961725984) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5436219409) (lf 8926396470) (lf 5436219409) (lf 5436219409)) (node (lf 3825655849) (lf 1117005969366122574) (lf 3825655849) (lf 3825655849)) (node (lf 6376054863) (lf 1022439175163199568) (lf 6376054863) (lf 6376054863)) (node (lf 9408965512754617893054) (lf 972891878788366416) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375612443) (lf 126452897726550) (lf 6375612443) (lf 6375612443)) (node (lf 175925618933792) (lf 8486484160886587736122) (lf 175925618933792) (lf 175925618933792)) (node (lf 108807751488355205487591464) (lf 1153043559793541132) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391803) (lf 1153024869437767712) (lf 3391803) (lf 3391803))) (node (node (lf 15637749927) (lf 927840490828185644) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 9372063002007264231514) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 936826793993306126) (lf 17114718415) (lf 17114718415)) (node (lf 3457393) (lf 891817191635730480) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138699) (lf 102266661453829) (lf 8191327255104513048646) (lf 1138699)) (node (lf 8781442908838841073806) (lf 95665028513838) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587207) (lf 1022425977802244128) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956054201) (lf 972868789044183078) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 136351522422884) (lf 1531963) (lf 1531963)) (node (lf 17248755873) (lf 104463000043532) (lf 17248755873) (lf 17248755873)) (node (lf 3383707) (lf 7674566195271317061658) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 1117012563415990362) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 112157702930508) (lf 56630151028807) (lf 56630151028807)) (node (lf 811083) (lf 891795199121473550) (lf 811083) (lf 811083)) (node (lf 3391821) (lf 1153040262600785952) (lf 3391821) (lf 3391821))) (node (node (lf 90067113590792198824411146) (lf 8043618180232095678508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1144052852273938544) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007735) (lf 17181098004) (lf 1007735) (lf 1007735)) (node (lf 3219847) (lf 999895880608481328) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p35105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c2cb852b0b6e16d44f58ad10162091a2ffd14f101d14ae2c3825103b2096c58985ef0a562c548b3868f03b6170c2cb86bf101e1bfc40086a7064a091419689ea8bdf18c457f452b84a2076c03d80731172177c2f085d915be2c3453081c1004e00bc062838d0a561b3c14680bb1b7114ae58685e114c2177c56f828d1b5e3f7c20c8fe30d9a3f82208c6fd0e9d096e2c3859704a2096c4f58341225910362f18ade84b7104412d91671629096e20885ff15fe16cc28785c3034a177c2f085d915be2c345308b0703e20a2c8b5825b0e8e1d243a586ff0dea1bdc3ec87d10f8a17bc2c2840d0a55096e2f08a610bbe2b7c2e181a50176096a208c25103be2bfc2d9850f03b6170c0d29159162a177c2f085d915be2c345308b0703e20a2c8b58cab0a521f043e187c50dfe1bd437b87d90fa21d2c2f785850822096a8accb0d0d22094457f85b30b860a4c35f880f102e1bfc37c87d90e9a17b48ac854514c206d458351798a521d2c8b0c7f70f89456612885c30b2e161c0d2915513d644b419b9158a2ab07c4145825884a306948b0825115ea455453081b70bc6178456f8b1509ae45e28add15b0a5145e65868b070c9214442e186bd22ef205437b87c50a5245ae2a28afe85ef0bdc2c25155849e455458a88b90bb206fa8b2c7c70fc21e5a8aac25115ea1a4c0d2916722aa133c26b8adf0bb62c1c586828d0a22170c2ca86bf101e205440b86ff0dee1be43ec87c50e9a14b412c825f06f615dc05a8435087e17c28aad16122ce094457a869302fa170c0d28b0d22d645942c19154a2d72c3412785c30b2e161c8b586bd102e1be43a6825903e227ac122824b22eb03ac153516b8b2e161c143828b22d5459e3268aaca2cb0c941288af50d2645840be85c30b2e161c0d29165158207ec3628813102e1bd437c875f0fa21d3418182590c120a1c2c2916713d60d041238b13016216d4568516584a22bd419a89eb034a1a4c2e181f122c945ce362914904b1459e0f8869322cb1b1440b86f90e9a0a2412c514d8162092a128d1610056009c2e181a51172459458385310bba176c2ec8a61161a2b7c58a8aad0d2219348b384cf0d8a203c40b86ff0df21f643a687850192045405d8d89229a09842f48250a2e30ab418142518aee160c2f88251083d459e8b38aad0c9a1a442e186c510321bec39784650b2a164c262813322df02ec0b5516d8252043a8b2d1650ca22ab28b2caff22ca2c4c58685a90a2245840be85c3034a151431885290f821bfc3dc87d9100214742d4868f0b86165c2c386a70bda0c9410a828722d709144f551658a2245840c285c3034a45942948aff22d3151458651658f8a1bdc40a9164a2cf137457551658b8616542c985910b0e119431c8629097a1acc36484cf22c72c5435ec6910d79458645c9144a2b71a448ad515f8c721aca8aec12f05f9456e3e286f7102a1af28aac6c5102e1be43a69154a2b32b048abc1fb22ab0a3412c515389621aac8a8c7a3229f2044400514d8d221b148a4825ea2971f843a651498e9a1f8440b41118192031c01280710221451e37c88170d8545160dc85dd0379450e3eb8706a2830d941c642d3807e07640be819e85930b2430b82d2a27f013c0ed8267037144f615a831a9efb44f47be83a71ee544f61d483a51ef144ee29983b1223d14d628985350b4544e60be819ca26f18f4166513580a20da41e5838aa2670cac8655131a252168c34d8146a25b076c0ec82449edb44b47b6839f1ef144be63f8399190144b61d383a31ed144ae1d583ad080144a634e82050b454476100911c8003003c0008370a23f013c88f5127809e077403e5125868e17841a551238976168a890c2010b7e0f3c2d1511f837a00bc1c7511d8bba09fa88dc051076201f288ccf87222f17a47bd5115846a0aa2889c5130d321964314511182960b42887c5bf048944360a782d0a2171ffc39a510983b2013c0be81bca20f013c0ed81bea20b141c281817302ea440e22c807ca2031a3c88084b3060a1e8c2fe86ff10021ab2880c68f0eba1d9437f86fb10021eac25884b30bf615d435650ff8c1612d287ec6910c9a1b1287dc3bb00f915ce2b986ad10021bfc3ae87e50606160430645738ae615dc306830321f31fa43fb8760a1ef1194869c69b09ca434a87ac5e3087943ce408875ca1e31a44156864d0612433c35f50ef8dea204a853d0a7098943b615a82d0a1d70ca482e50e98b7a439e34b86b8a1cb1a5c1a086b8a1c7119425f50e18d360f3c26150df8d22174c1e286bd0c0612ba86ec1f5060d436e40d835d0edf1bf43b750d982760c2286bc5bd0d71435635585770605434e1ea84bca1a31a4486850cb8d22432c37f880121921d7c37a881321a31b0436185f70ae21a9a864c3050bfa4322867c813219b20143af50cb8d221d7440783050c0a1b02864c3070aee1a9a863c3b70ad9431634887a30f4a1bfc37a880110261a942b886bca187081418f50c18d2217540f886bf217f161485ec81305ef20143e842f585ee01dc17a50bb8c5a16d43534d9f9b0e044c0388077024a049c1538d9f1b860d5c6da50b98d2604ec18350b78ed642d6408880ea16716dc19686aaa16318e435c50af828a42b62618627064142ae23284c2a153130c853c46b08da00c2852c3690725159e0388077055115962b2807b0acd) (ReplayFast.packedGroup 6 0x171c56891db078647ce40986f50f4a47aa8e2c33723ca367e0b691b90dc647b45898d9f2366131c56891c38162056a8d9d05706a60bd481b4d9f961a298414691b2866f46e48e283370dc62c3458984c715a247747f091ed1b3e16fc8d94fe1a3721a7445c833523e63f841a285e10dbe18748e183229fc346e41508fe1061e3c3a8f9c20b06260a847874d9f961a47743718b13237247b46cf8205236727ac150832d1fb1367e8dc91ed14c21a7445c91f30d9e46cc2d183cb07a22b7c06480bb1b3d47ce34e8f65063647c627f91ef8c2e189c23b51ed8d3a082c1a285e10636187436f51dd850e0a341498a6113d6082c19a83e18b7e477219bd1c50d3a2c548f28b13161a0f8414989eb066e16f485843e18d26171c8ed88130dea1e9440786ff0fb246e419c91e70b4a16ec2f88ad107c247ae25b91e988c22baa8f3c69d2161479634f86e8a3c7081419a91dd816209228e2d1b923ba2c4c8e286f50e5a05928a9c69323721a7410583450bc21b7c30e831b15d60c942309152a3c320443d151df8d3a170c2e285cb160e298432c83450dbd463634984b3096215ec8c651c58d261e9440191c4a3bb1a4c8dc869d0dc62c5458685c723b6204c37a87a509660f0c56885bb2259476e8dc86c2a2530efc1e291290bbe2b7a8ecc6910d85475e19c91d58d3a474e31c86b4a3a3174c36151cf86ba473640188050ed9472e0878eeea393193436051c78d1e203c40986ff0dea20043d291c5896612c42ba85fb0d49470e76491c181fa04528dec63908ed0a96233846900610a861528073054146e657591bd237e2bd41ea91b8a37f135457551bd95d646f426a8af4a37b133c8ddc1450d3a13028dcc4df15bd46de40088030dfe1bd43a387db04be17b40d281ab0a8646d629d8b06a3672c345568a611172144c28b8aff160e07042b281ab0a8a326a8d8c5ef0d4946be0a28af4a35b0a1c2f851ab8baa46a6348864d0d7d469e3fb8814a34b0f5c1e98030a3471a4435285ff23431a4432485cd0d7d14b6288852ca33f17fc355519d868a1b628cdc5130a2e06ea85fd0bf0d7946663d187cf095e181c2c251978dfe1f3c2c2518f8b0a09643e888050e91461e2c2880110221f3a3d5c6fb0f55461619c8b12a3071a741908133096e17ec8a689eb065a16dc353512d8c7244b28adc5b5098e437e26b869122aa1a9440086ff0f46203c86f515589ae0f142e986910bee17ec35e8251095d43be40287a48def0f6c295c3d9006107e616981f8879b0f441e6803084a343bc3d241f9834a07e41288205041627ac53085c70d22138c361914922a909460fc85c70d2214ac4f586f715a211042d583c104a22bd426b850d0dfe1f6440085f1050e456c5898fdf098e1af42fb86a4a2b70cdc2de82448a1b203c8bb425183f2138c37b8ad10b5614ac4f585c70d3a09440d2850d22b644a457f85bd162618c48578691064a1a9c40190ef22ed456e37b8ad10b5607e4220852b13d6171c348858d22ee203c37f87d9100217c41438245064a0cdc8c146f78a5627ac2df8335229914ae0fc85c709c645dc37b91670a551bde2878afe8a5707e48c28ad1230e2bd48c7869d04a20694271850d0b460f341e883c515fe171c40986f50fa216b4348858503e2298440a86f70f8a203c37f88010d3a069445c88b522b62c1c0db8031057a04f41908325067214ac58951958b5a203c37f87d923270a4c2f6515b8a8a14a2286c5c70a1a144c57f8b070c9215148ad5191a2c220528c7cad109c616b42e3869122ee16ec589880f0dfe20041969188a31b180c35e5187828a461a8c5c5150a2e00c28c4c5bb2305461e8c28ad1079e1a7485551858b5a171c22082930be21f6437f880f09c645de8b386bc8e6b192c26e86bc8a5718c435341f984a21a7429581f914c2082c34885c7155a193435f88150dee1d5440786ff100245dc0d2873506360aac16d473594c2082c34e8adf160e144c39a8691064a0ce48c1cb131f2f17bc35347358b4a16ac2d183cb15a107e68b381f88ddb200c40287da83f30a3412791770b8e1aec34881a5116e22cc35f880f102a205c37f86f70df21f643aa874d22aa096412f89eb03de15dc0fc85ed0be20e9c0698f9703a2063439a86ed0e06017c8c18aac9f2f3e2c7cb81db054e1ba407585bd066e092a8bbd17715bd460e17082d8a2ef459c8bb5181a16a1f628bdc8110fb145de2958b070a26171c348869d04a20694655880f102e1bfc37c88010e9a2bfc2d3917722f62b448be89eb22aa298410585a30b762c4c318917f865a1a9a8bec5bf225145ee2d3850f1956205c37c874d101e1bfc40087d90a2609448bd8af522fa27ac10285a70d221a742d185bd162618c43538325215d45f62e38251034a45545308277052617c421f84e5087145ee34e8cab102e1be43a688150dee1e5440986f50fa2203c37f87d90a26171c3488251034a136c1e1858503de168c8bd8b130b7a27ac8aa8a6104ee0a4c2f8843f086e0dec5758461091545ee1e186911fbd45de57f85a719561a441df858d07960f545688af509b645ac7ef8b12a2d718e48acc69d225b0ce435c4fdf90261bd43d2880f0dfe200426386a50bf612ba655c5c70e9f1a4435f46fd852617c2295c6490a22171c34881a522ee1afa12dc14515a2131c57a42518b0e09440ec825b1626)) (q (ReplayFast.packedGroup 6 0x451e35c8af503f22c4c3618a6104161a748a986fb101e1bfc8a385a91619454e2e185d30b460f5456f51478d722bd434e87d908ca130c1ea83cf15be2b442e9833513d62c341498ca6a2530e1429346b9864a07e45898691098e2b4419a89eb0b6e1ae489491db22a6203a896d1af238e46323e8c7d1215f04cc3618a6104161a448dc869d117222d409e814502822bd48c5840d23d53e5e30b82bb08e6200e1ba80308fa307e458986c314c2082c35d8691095646e434e88b9116a0c8431282bb057a2ab48e486f715ea3f7c56883cd0b46178c27641f98d3a07e4896440d877e0f1420685a283f30ce43618a610416161c2c4858d0b4a16ec2de8ad1161a27ac57f874d15ea0f0c0fc81330b8e1a448dc8aad23e643f20fcc1f90b8e1b0c530820b23721a74190861d155a0a4c8d990fc8e9b0ce434e90ae8df3079c17e46c38d2246e42ea91470d860c94348880306720cd47cb8b128d8746d48d785d50d221a743618b130df21bd43e891fa8df3175434891b90e991b0e37c91b5026617548dc8691238e1b0a37cc5d50d2246e437c85a523062c4c2638ad10b7e27ac57f86310d86203c37f880122fd460e37c85d50d2246e48fc87d1228f1bd43a6c8130d851be634e86f921622c4a37cd1b9236a131c5689147116a22e409e81412316479c09985d50d221b0c4078813102e1bfc37a86f90f721f6440087a50e9a2c342638ad1237222e445a85a923fa101420483bf079a0dbc25b82bb15fe17ec3039183031614828fec5a90d3a02c44f581f1051617b412e80bb15be0f2c57f85a30a8a176c58351478baa1a4490091470f09479e8da84ab117222d42c785a1041e08448f38b13098e2b44152813d00620dd420084ef08e9479e2c791e6a36b47f48da8b12a3fb175412786bb0d2246e434e86c3101e1bfc3b5815502da47f4196828906b9480e34f86bb0dd1480621f845315be0f1405d841ea3ff0edc03e51fd93d608141a7831ea36b46e42ea86910d86204c37a87d1236a2bd434e91fba16247e62d285bb0b7a2b444f58aff078607c42878584a3eb1aac2da8ad123bf0f3c85551b5917222d437bc69d19d20c8485682bb057a1bda854c3390d3a16ec8584f33a286017a674c69d0b42083c10890a88df71a448ed44aba3be16542c391b5162612ac57a8337237222e484f84c715a21bec58a85e10bbe298456f91f5017602a46f5840508b6031a37dd1b923be170c8bb84ab15ea46e419b909f0df63ccc2548ce923be165c8da8b130d261a7440986f50fce47e482e83210d420aac8b3860ca3f3203c37f880109562bd48da8b130d2647e28fbc1e50ad91bee8dc833723be05048fa86fb162947d645c85e10bbe298456f80c9017637aa37dd1b9066e04f409991df0b8645dc40c86fb0e5e22e477b8165021e05b424d8506a3bf12ac57a8693066e46e48ef8b1523ee2ab417a91c9207a206437d872f23ea04cc187905d06a605928fad1b909562bd434991df162a47d455691c910261bd43f3864d066e427c674820b236a2c4c34e8f33095247ec82e83210d420aac30651fba37212ac57a869323be2c5455691c9101e1bfc40091b5162647e619283351f2f27ac2db8f96a3eb47d48fb47818fa220143c051f7866e46e483351f5a3be0d3a8f4c461090d477e19b91b90d3a1b5c8ee8a61117219645838aad03563bdc7e48115005607028eec69d068a1b728eac61d0635472e2e386bca36b0ce48da51c58fa616128dac33723a912ae0a284aaa34f0e1484351858d1e192c360452b8d3a189c15d82bd0a561312871c69d21c612fa8b5c69d028a130425f85a121c7189c1914337866e2bd40a2833709562bd286bc6f51005329e22085f089571a748714337994e0cdc099869d0956081419a83210c2e435c3744fdf8d260f0c2da8fde89571a4c8dc89eb09562b441e185b9234e45ac8c251a793d612ac56885b90d260cdc0998ca7162a1ae434e85870b1e469c19c8b0d06422bfc2e381f9052618748ed91b3901e1bfc3ec85ed0a8615148da51a793d612ac56885b907861a4c8dc91859626131c8c283250d56200437f87a3233f47a42575185a3720cb482b44ab8d260cdc0998ca7162a27ac35c84ab0b761ba235cd1b90d3a144c2cd862515fe2c1c19085b30c92173419283390d7a2c4c40786310dfe200435344ab93d6329c58a833702661a4c89484ab0d722c4c2db832d233e476a35cd1b90d3a0ce458686b923ba185c7ff832104160a82255cca7162a44a419b81330d261a74255918506722c3435c91db0b5a185c409832115fe1bd40f7850f0fa216128c2cca70dd144a634e85c30ba6175456f8a6107963e0610585a2994f0cdc0998693237222e445a86e3161a2c4c8ef85a91fc229841468f81098e12ac568912913d60a8419681f1194e16143e791538dfe20047cb51298d3a081419a85bf063e0c84367862505760af41e685a29f030cdc09991b90d3a22e48948205066a0c8415e91b31f0205cc8e55129961a04cc7f08a61051a46e41508ffe9fc31a7410583450bc21b7c30e8322866f1a4c8dc8337064a461458a86e3161a2c4c2d48fe122a61aac40086ff0f4612cc5868a61051a46e46738fff054208dc8944fe1961a131c56891dd1fc1461635d833723ca46126cfd1a70f290cde19b869323721a746cf8b15238a2c4c8588b0d0b76) (ReplayFast.packedGroup 6 0x11f618386bf096d07360e6818c88eb11d430a847ca17b1a6c2ef83d50dbe186c25e47d386d60d9423947cf866a430a3d1c2bd05760f323b3c6990bc2467235fc7670ee21eb2286c6990cb2176436c44ab8d2a4722180c65305b5096e34d915e84ab1a5c8af41f98602143456081f923ae2c4a0fcc2550d7e27ac192825b15ea1a4c2868ac103f22c5425583010b4a162c2c38b0d0f46131c568918909d22bfc4048adf0a1e1f8414983c50b921f4c3ef85ed0b0a15140f88b0714c219648ce47a384aa0c9412d8af50d26143456081f9162a12ac2d286ab100220443d187cf078a203a3e7c25b15ea1a4c2868ac12372467a35fc50d066a2b0212ac25b15ea1a4c2868ac103f22c5425591b9060216942c7858b0b12161c3ca83450da62ab45308b0d051a172c3e7832d13d616fc57f8ad10c621afc1e186a5100e20048db87f710221d543d19199095e0954301860b05b51f3e2868ac103f22c542c3858b0b1e0c043ca834514c22c34146825b15ea41647ed84c7054216fc5684795a3aa1b623c0c48b0d5f1fdc3ca425b8a1a096c560450d8a1a2c4c2dd8ad10d5e2bd43c083c115be139485f47818d5e2bd42c6858b0f02133c85747818a1a2c4c5868aff0b762b4485e8adf088217242d2850f0b7a27ac0fa86950b0a1f3c40887d90bd6151458385430fa61f8440b85890b0e1e041bd85390c7e19648b150bd8d5e2bd42868b130b7a27ac0fa8aff0a1e2c3434a85a5217e133c2758b150b8e161485e9176a17f1abc87f50af88ca12f2357caeb0a1a2c4c2dd8ad1078616f44f581f515fe143c58686950b4a1bd458a90af0d5e2b7c2e484410b0a17ac8bd87ce8d5f169434a850d16262c3457f850f0b7a27ac0fa85bb15a20f0c37a8b1509d21aba857c6af099e143458985bb15a20f0c2de89eb03ea2bfc2878b0d0d2a16942c485870a86151458386590a720dec3c0880f89d22b7a3c0c5c9088216143c0841c8f0f1edc3c347c7a0e214647cf46af95d6143458985bb15a20f0c2de89eb03ea2bfc2878b0d0d2a0c042d2858b0b0e1bd458a86d70d5e19643b18b070fc217148e246f58b8e134c32590be8d5f143458985bd13d607d434a8aad055a0c9c18145738ee21d9a286c573099e14344f585bf15a21a543578b150d7e1bd440088110f46139c57a83c3027612ca35fc4c709ce2bd2357c573099e2bfc3188b0d0d2a16942e391670d7a203c408880106521a9a2b9c50d13d616fc56886950ae62c5435f86f5100220444078b0d0b8e1aba35fc4c70d7e119457a4573865215ca3bec7570ebb1f843e345738a1a27ac2df8ad10602162c2c386d70c361afc55682ad15d618fc57f86310d2a16942c686ad0ae62004230881115ea1d7485784c48d7f16342c584c7097a2bd2286c6950b4a16342c5832b0a1a204440086bf162a1bd48c48ad1098e2bd423284e709791afe2868811100207d419586950b4a1a9c2fb85fd06061d9c3b88b0d1036171c35f450d86561d740fa87d115590cde1568aac86032c3419b8b1503f22b0434885a50efa203c40888010a1a1df4407881110022bfc28788170fc21f4c19b8b150b8e0c0457a81f915821a442d283c30b0a07d44f585bd1626131c37a477d866e2c542e386910d5f459c35f450d95a216fc2dd918913d60cac5894301866e2c542d2858d0b160c0486e85bb0d5e2c342e38465097a133c28688110efa43dc5688b0d15be0f0422083f106de13c423950dd96260cdc58a81f915820c0437a880110224372899c80f0eba44b634886bf0c0a0c0a86ec465101e0cdc58a858d0b1612f48b38691099e1b023afc43f23590c062328337162a07e456086910b1a162c25e84c3099e04cc2728aeb15be192c2e986bd102620143af8301162616f44f5832721b90c062c6858b097a133c2618133066e2c540fc8ac1161a139456f85d315d6192c35e88150fee1fa440b87e10fa61e1427a84f10d22169445c9133219627ac35085bf15fe2b4409f850f0782110420e85850602183423f81151dbd0cde19b8af509ce0cdc87fcaf52157119485550af82660c12855c58d0b1612f2361d0f310010cde19b8ac10d861b8c58986f5100220443ae87a306521bfa3e8c69522e11bfe34a813b21720c142c190fe8deb1a542d291b08d870cdc56086950b4a1b8c5898329098e2b442df918913d620040fa88110eba42e219bc5a50b1e162c19b91b9081a096c3688b1315ea1a3c36184c715a216fc27489eb15fe2bac56f832d0a1e18c423083c52312201c40087f710221fa43d184b702660c8c1558aad0ca61832361c40d16261a3c12d8af5237216943618adf078a2bac23091b122a212ba361c4e9066d10360fc8b150dc6475a12dc1f9162a139c25541f984b61e9437a881303f1096e12d81f983f22c4c8dc918515d5096e3618ad104b610342c681f9162646e434e8fdf21562bd212dc1f9162646e4099825b22591bee32485cd0d79096e0fc8b1304b61b0e20685a503f22c4c34885bf13d62c3419685c7231217fc8ed46b981ca030a206c1f916261f4485786b9081a144c57f8b070c6216bc8d1440d8d221f4419290af0d721bec57a91b90d3a1b0c530820b081a12bc30185fb03f22c4c35488010dfe203c36046fb83f22c4c3618a6104161a4434e91530df6203c37f880123e91ae634e86b915ea451c2cc86230985))) (q (q (ReplayFast.packedGroup 6 0x1f542c241ff8e8207fa07dc71d01f5017e385805e8e071c2402f47018e06017a379c70100bd004e37980128de31bc400946ef8dde004a91fc18b0a4148ce26d813b060a182c34883070b0618142be86bd23c7204c3d2c8050f4a12da8e8c69123a10c0e34a830286131a5418443058d2a0c12352c68f0d491ab634786ac8d571a3c35550bb8d1e42ea259c693096512de34984b6895f1a4c25744b18d2612c225ac69309691476287851c8a3f143c28f45218a1e14828efc04b246545b6026916c8d73012c35c51dd8b7e478a3e7c69d0f9d42f627590bca3a717848ee5145809e45128e0c69723a545060289140a33701348e047358ba61cd289ec69d227944e60ec9138a277077c89d41b9809e06e20ddc04f037506f602781bc8383013c0e0438f80a20e3a1c9c05107250e36028838c871701441c5439180a20e42852c05121491b6e34c86da8db31a6436c46dd8d321b7236bc6990dad1b7e34c86de837f013c0df419d807e0672260c69b098112fe34d84be86471a7419144c58d36131225ec69b0979130e34d84c2a15f1a6c85746b58d2e1ad20c4c51703110db628a836c818b012c06240c9809603222a0c5130a81045602681148227013408940c78096031a060c04b0181030e02580c2816700f4059410f809a043a29fc5130a7d14f6289853c8a77144c29d45398a2614e20cdc03f0335068e01f81a2833f00fc0cf41a1807e06821bcc04106f10c6e34e831a863b1a7418e431f8d3a0c7a190c69d06411ade34b86b68d671a5c3594425809610925b1c68f16c53a0e34d91de99cb013c8cd4c6398c6493c6728543241e48fa672d24f2486339492c858d0b0e3a0a672c07319ca15b480452438b16161c32a920f0dae13a492c923d80e615a2741c4e9247a49242194ce580e63a0a10ac219042a34aa631c11318c633949215253a1ee2cc2672cb2b166e177c1c88b2909be0e1484386d520c1318e6318ce5249f044c921c34f1d99339634c86550dae13a45348b2b166e0e4459480bb070a376c66d92530191318e92788df022633940398ef903be490c7428a690226094c631525994d22cac59b83911652031c05d9257870a376a375c6eb0025493e91f8543249b1264345520f8caa483a91fd23f1675318e6c58c6118c64952924c0c100520e3a7e5c0db01be3d3a672c56d19ca01f47e5924382263a627e5c113037e3f2c5f98b3b24862a527e5ce831f9648fe59b91198a8e2cca7e5c11305c63ab2741c113037e15b47e58bf316763a0c54a4fcb837e15b488c8a69207e3f2c1298ded01c60d5c7c351198ada48fa672c1bf19ca4924038908f2382049408a802d004a0e3c060911924973d24788815d1b7144669259119248e17a483e8de10a4a094c54852498226423e9268ef899cb06fc927924900e2423c9258ce51df2470409281151f0e0094060924699cb152c2f48a6719ca338c1298de124ab0304929c09324a302542d1524f82263a64847924f0a960a34533524f82263be2847d23f249a044c0948a490bd240cc330908ea49b3a642f48ee6a4973f2c2f48fc2a49329240948e98a48f37b40ae8f34a48b06ac2a58fcaa48706ac7424e8383563a0a920c54b247f0b8c81f4a49a0123ff43308fd293ab2924146829313a9292654b8289149148f621d843906d20e3a91dc38f0a2a0dac31452399ebe404c1ab8fdaa46f056c0aa808b016548d62e68528884b039c2129233812a030a918c04b009e09fa5b1c6930d2a2d8a917c4e309c22e5a362c5d10c921b128ccc02907ae46628eac205066a0524124468d8c6a4752345c68b0c1e1a32916c50b233f12848cf522b8252049c34352298c6a11943144f619ec2366420a8f62893b18d424e8682a44b14442e886512449489e0fd9222a44b06ac29452238baa44ce3479132a44318c42d786a78d1e1a9a90fc6550ecd1d163f08744a43b010490dc49908e9486616e82c8a42f0cc431bc03f0c6e43b27d7c1ab1f5d485601e8152a42707ec3e846a98d1e1aa2908c2250b45483e31a8684a29f118426984b0a2671a9c8a791328f0b1f843c2520d89a61af2905c03d02b54826406876f06b1481e15f8628a40b189c23d5201807e0ad419882d0a3fb010423a51fb83ea0c9c3e851e78512479a87cd0f90c1945e62e88651035645e412f474790221d1a8fcc1c5193547d6132826d0645467602f919d014947ce034806d053d47ae879876aa3cf07c412c51db88ca11ea8ebc4990d051f163e287f70f051efe3f087bea3ab126423c51c78d321a74136834ca373173429347058fde1c1402f50dda1ba017a8dbc37b086d454e02f9153031946d631885af0a1e0b3c166818b064a147435391b38f7a1fdc40351b1824e01f28d7c267037546b68bd91770d0d467e251807ca2ef04ac8bb47e7900a1f9c30647078e0e017a390c7ff0e4146763878702a3330e3c21e518d855a2aba8c4c2d7102a1d563fb87548fd31fdc3f4860c8e2f1ff438b5183869609f28b2c64f090a4594293517f8f121c3e3ff870ea2f704b48bbc0ef00f945c61958826a2cf03c403e516386522aea8afc05f031e454e88587028c23187c30884768e0f1c1c08487d70e49451e1cd9143892a43fe02f91430f3d437638287ef0f1526664cb899900f942de85b8358a18704bc03e50bf83ea0cac18350b18246121a35fc6972161) (ReplayFast.packedGroup 6 0x1e40898b2909da0e14232863508e60eac76e529b8ffe198c3c8c7910fe14a663f38812a4a70b7416551c981220302210c42122ef45dc59551a7a1ae1fca6ecc1e305f510866ec842124bd37662108b3723922cac8d38dd9167e1bec40990ef25322cf4319927d24a54a6659b86fb234e494c94bc4991fbe2c8c94ac4530a05472621091c916554a4e07e9285824e043a6eccb2b08422cdc8e2926f16520e445348385017637640888ed8a4cb18cc92c442188420b7459b84cf24ca2cec3219285167e1bec40a87b3251a2cca942cb3716762cac94284e916520e441c29119211149962678421166e2cac8148b3f0df64a1c59884e516520e441c29293167a18cc92c86b31646161c2c785a50b7a4992949d28b20c241341a5929186622aaa943c81321de2cac26784a509da49fc40d876f099e0b7447088df1fbe126459184530a1605b43f0835b065a0ca49435029899e139c2748b3120522ca2947c1eb0ad14a3631785470cc94a2e192832d06522aac4fb8b1f028a0ad4944c20506414a1e4fb91dd163d4a160f5856ca5070cc4190527b8d4a49e62d78b32a4cb27dc59f84cf1656193c2e686bd102e1d743c286910a222ca41c283c10a5a108c3de86b5034a02d405d81f514d22c7c13f83330ace42760f382f2a05319542e785110c9e0e143e487ff0a86126431a86828f9311843e487990915318e0e587048cb7082c18d44a381220322210d02918c6196c210807709462cec2b690a3213a04a477b44a38842196c2518ef7024a141a841d09d21451a5e2ca84bc8cb7108403b8b37205213a49328b3b0ada196c8418b3d0d2e2ccc9408547022a33ac07f81010c7218a2841c4cf09d22cfc37d84e516623f7c59184530936446428581251df140a62108077166e2ca49328b3b0ada2cac1c8838520524224330908302523b72356d1510d59499621084a300ee15a4345525786720d1a210c42124ca495c59f81131656138477b52578bc249bc36b8b2b0c36497c26a84df1662495c5945265966e49942729278a4cb2cdc598927b167e044c595926525032cec59b91190aca3be2932c4cf0df6204c877926524ff2cf4319927da4fa04ec58f83390d6949f623084b7078649645915265902e1efc24c868b0a8618d4343861b08e60dbc599863124c949ee59b84e924f32ca41c88113165649de1c28edca4eb024435c52738122030a938c453079610ca937c5e124db195436b526b879e12f2934c3d5215d469e5948b3716560e448d352678bc21b72932c5af0a35498e2da86a4a4c316ec12a442188421b145948c6398c644a68b98b3e98c7133c8dc861b1656135492b8b308d8b137c595442198c629a459b84212252114c59186c524bf2cec59b8b330aca151c851525d8c5a496e2da84c724aa454435246c58ba2144427484e5167e2cc434886c5102e3f7c59e83c304aa16942de87bd03e227da92bc3d5097944a66318a69166e2ca405d90c116560e4492b50c181ce031a3c1c7850f511086631843f14d22cdc2888783167e19243628421165244a42298b2309ca2cc47ef83c316662cf42d88255218216f44fb52598b761aca92ac461098e493e1e184ae88431b1440b87850ba202ec210838516551e0e6318a69166e19543c18b29236b177c27486d68f072cac327843f0ba202ec1c284210f0645848da8526a49307840d1524383d215a291ac3c5095d45ce26d84e322e5483e07e810ea333150c28d4c6398c646648fa920f167548a60fd8308a41f2cdc08991191df147d60f4856ca393138426f8b3f1652471632a91b98bbe1b5a8dac543241d46be3578484a33b0394063519998c6238446f919900fa07a4926519981de1264285517983e21ef221ac595086945de26f84d522e7494c594509da07a198484e516586ca0e3a8a7c339163d453637586f298c723846315129869e419a7cbc2bd1f2d445601a919ca1b31a3c8da447d8d2a11f237ac6910de943563489172a1931a3c86a50bf80964952859c01d233142b62889164a14f1a6c85348118d1e4322402c51122f11ffe32791288f2b1a643ca47fd8d3a42b23fbc69521b11fd628892348d8b1a4436247ef8d3648a23f6c69d23e91fae28891b88fcb013c8d747e183ce45da3efc691229d1f5e34a90be839b00e40e647d58d1e42ca088c04d02211f362df914c8f831a448e447bb81d64452183c695060d146e287851a8a4f1444293418f8072063a0c8c0390321063601c818c86e300ec1b840a3806a028a04fc035013d028601a80a0814b00d405240bd808a02f20d7c047035d06c602381b0835b011c0d6410d806e04321b9c03b06e506ce02381b2821700dc0854109806e04221c3c049070d1b0634886c08a531444294477f900a1dfa3dbc8050f751c2640887088f2320443e0478d90221e423a8c8110ea11cae408872a8eeb1f5c3ba47378fae1cda389c7d70e251dce3eb878c8ddf1fbc37747718fde1dca39ec7ef0e791c8e3f787228eb31dc43ac47318ee21cc207dc7b701f51e663db87988e5f1edc39747bd8fc247123dac7e10fbd1ece3fb87f48f5f1fdc3de47698ed21eca3bcc7690ef11e863b487a08f1f1da43c7477b8ed21dea3a0c7b50f991cfe3da873e8e731ed439c41ff8ffe07fa39dc7ff0f5d1bae3fe86ea8e3b1ff439d460d8fda1832385c7eb0c191c263f2860c8b0b)) (q (ReplayFast.packedGroup 6 0x18b485d87d310020aac8798aab259618f44fb862906761b2c82141b3967a12142108b310366131c591844b167e4b0440990cd14d22c7c194923294d34a442108485167a2cc40d984c71646112c59f86e909324b0440990d70c6a4b4c47088df065a2aac4fb82b5059a02c48ee847502b60ddc3f0444b8dca2cec316844b163e04ec1948a690aee15d423e8461165529a6194813b0d4e1f4c400860b0e9b43cc8f090b90b0612da225d291089512ce1448358889747b4534844b13ee0a8419682891fb1112e05891dd040a1f340f082a702ea056a0d9cb3108422cf40d98b231fbe112c37292c1167d112e59d925d16550a3e8a884b2836710842428b3d19ce2cc41ef905709321b9484d8b3f20ca44641a7834b1652093c1e585e308a610e493c874d22fa42441368277234627dc1d2844b1ffe3f143c5828f0e7a06ca82bcb3b0c5a49ec40090f323c22aac96f905706520cb458f89f7056a02c48ee82050f9a056c0f0913725c304ac17d52df864a0cc437f8b1ea5bb0dd423952db856a0b3296cc4e323a14a2619a9288847b08f42d152d7824a043a3c0c33321cd1216210848509e21e0496ac46508ed1bde0a286f6a5a7488459952d1879e4aea967c14521c14b362de90e4a5970c9c0fa8306a593178c2d152c78f661d82962c30f06954b0e102831aa2b30ad431444858f0212128aac321229f082c1a750dd86f6122a227d0dd089d121659884cf084213c427c8485167e45548ac8b230786131c59e86e716761904360881321de11dc22f84b7026604ec8a78154a2b310845988485167e13d426792c307962cac325915923ca2cf42dd90e7064a1b0440990cd256f48cc8a751598dce2cf48c292bb102627dc86b874d257145562108b31090a2cfc2679155167619048ac8b2307862cac23092b7095d45662108b31090a2cfc8aa8b3b0c82133c5958461218a2cf48ac87dfa56e1f7a862c6410c5a4312961c42116621214276515589ea133c3738b3d22aa2c8c7ef92c1a30a2caa8aac4cf22322ca41e58b2b230a204c86b87d5257627da88cd15523a217fc93d448589e21a4c26786e50dc613a459d8b3d16562ca431684610c8a497488c8b23166e2ccc287929f09094a5e2d786310d4945662dd813b22b22c7a8b9c0930191456e102913ca157083c3ccc21105491d363188b3288431e04210874d24fa2cfc8b9874d22b62cc43cc90ab16791e668ad8b3108421d3493e8b3f252e2cec32090f708ca2ca493585d316461af440990d70f31456e3a6842124fa456c59e86b506724af61a59066a2b710843a6927d167e4a5c59d86410c5a456c59492bd1655456e210874d24fa2cfc47088df0ba6456c35e8b23102a204c35790d7258205d40b992b920ce27dc1a5834f23ba0a6c03e849722094b06283848d23d22caa94bc4210e9a195c94b88e111be126434186870a0e140c2b180f1257f04ac03e50aba1561aca943c3cf215d096e857858d04b549f632c85d90dad1d363c0874d099e13a42728b3f16622cac325928724fa4af659d864b24ba2c8c22983cb257627dc360862d1026435c95c52bb8b7e02c420252b98b6e0cb435350c5a18a12bc2ba857b0d4a17fc35e5287899e1d342748b3f09ca2cc4595864b0842195c94b84990d0e4a1c360527d967a49f495bc7ab10321b0295acd9f090d4ace3df851aa54b150c1bd8538a3334664341474d8f021d323ccd28b21751d3659492a5167e174c348879916561cd440b92b3167a496459186b316660f042d8858d0b1e16f428787bd13ee07d43a68b1ea5672ca49528b3f0f322cac39a881321ae2ccc2d7863125161a9a958c46508e54abe2ff86a6a55b177429c52ab8302066a954c1a506f61502952c4e70f31487e1b2838a90070adc401847a8fa71a9c36183048f33487c3c0c63d15551c2e3c08806890b49fc1bd838b06d61f4c889848d055612143cc870aa43f487c21084ed0bb2196459892a525524aac29c83ab08e94aae1db8474a553176432c83af077a14e2952cb2b08c21a4c952927f254f1f4c1c552a596562cec32284cf091a2ccc287862f24fe0dec1c5848506d61e4c88982ab0fcd49fe2ec86590a8214e492fc1df0add487e21084ed0cb22cc4595846116520f142678b3309321a0c2a1921f167a09542d2927f0d69487e210865909321a0c2b18543252e2ccc2ec8b2b08c22ca41e2925f096e04ec58f921f08ee29a4233846901760e2c08a85410372009c0648d8aa4bf18c42d787a90f7e497a94ec1750a154a5e25085610d0549fe93f84b70276453a93fc3250f521eb43df857324be17f45558333163e04ec182525f8a360dbc23a502983be06e2362c37908e5108692f90f716521b14594902908422cdc5958385210e0ebc952525f96624a749538b29166240a459b8b2b24be471459f86fb10264a5c877927ea54f2cc459b84d9254e2cec88c8b2aa54f2cc426c902908422cdc2508b2b070a421c952c3ad0a054a8e87784aea53b1354595528186e21de402f5029884201e459b84cf20522cf45958113253a13a42728b3f16621bec40990ef24fa18cc940529d884201e4089929d25014a86317851aa053108403c811320524a0288cc3850b9e193c28891190f921ffa814cb2b099e108459b84a120522cfc37d929d09ca2cc47ef8b23253f0ddc23a529d966e2cac81484210942) (q (ReplayFast.packedGroup 6 0x379429986611bd9015e002805308f2015c6b594070f3911e623c863d008e36ac0248ddb185a30aca04405780a6015c09484951bc911e60248ddb075e0eac03c863d08f2502e234810e914f14644535409821e00b49cf8537071d501e3908108a23f01e403b911ea80b07740de540382fa066aa00c19f05a6079429d53ff8576083c18d50298a8240a429c53fd8b7e092a9dcc62f27714fee07191c8a7f30f3c260452b8c4e14aa853c5a1041e084485353f788c212da85cc7c105c642e440a46ada4aa131c3565151a55e1af2821d04305b11ffe28887fe896b454425a52358d4a454491a53f58f6a464a9f9d2b90dda464a9f8c6a5234e198a0c7c1d1031d4a6e2e485110a964a6a9f7c12702254fb68d38666a7d720243da85eaa7d301c4087452b898a0f6c29551b7a36e122a906c64b24194f9e2a98662a7cb04ec72853e38ae6206c3a753b7a76e198a9f0c74f0afa0c0a9efc66527bb1ecc3ee53db8526087a8c9c5ad23254f66274927ca7af139c36b41a383ca068a9eac61b08ce1a0c9e9c3b706f14f462e39354a79f0e1439a84dd102e4f363c2841ca79717f42fb85fb0c561d5435782d7090e0b742468686a7930b8c8fd91eba3d60d629e3c29306b14f163718254a78705f40dc53c183d60bea98dc5c70c82154c98d874e8f33189c3bc879906414efe1e783d906f1494e40b88150f7e1ecc28e86650316494a9d5d3ab102d4ef63db87daa67f4cfc40a53bba76e19929dcc5530a354ede3db87f2a5674acc3fc53b585720b329d9c24d0492065c1038030a763119453453af816205629d6c5450a354eae3da85eca753186c34453a7a3021af291fc36f247d4e960a28e82a63746042f547cba44a06ac3e5875905b544d61c7838b226a4c6a9d1c1270cf219cc9d0c10f273f040407f8628881315a493d856e880710242c68402a73b0adc17947798576083c1904777872e0d8c084877906e11ce639c8776a73714940d75399805e0de29cbc0dd0f1611342059358a72b035401a8119021a1c943898f332727000c05042f9824e077417c539187f20de29c7c58f0b42101221dc12b01c647fa21ac4350875457e0248ed88e67176436f418f808e00e40bc915f035e1c7439986f30aaa063a987c077261d4e3615381e703d21a2a9c5d05306a240ca9c4c71101414e1e1d88390a70b183c30d8476a707161c2ca8404a5d716fc97547798ef21ca29c0c11d26b9457e01c854d0a8a457a9bfc6810ad94df60f0824aa6f703f48b65379873a1c129bbc07b054d4dd62c685a104894dce2de93718c76439a9b7c3f507fa168a9b6c1eb077a1a042b7536b88de11c4314534381c24d0a9b4c1030c514d9e03f809ea6cb06040cf53638212002c04f53618d020be29afc711013d4d7607c8108884f109c1c541b183621c7439947278e721c9a9adc08101794d6604480e1018544b685a90f322594d5e3b6876b219a42d489653558d2a4d4c3de8763102e44b29a9c6010c124d463a7934fa19e0c0a9a6c1e1033d4d2e31e9349859a0b449a3c1e3033947fe02091fea68b2b0c19389eca6870224059534187964aea99fc7b30cc94cf626990c4a67715c43a753398c8e191459751b3a366146a99bc60506054cd606880cf1e89365606e80d31b29383601b803b007238328e3c0e504da471c85f5333a66629341948a06a6670cb41938b78a663041c018532f83f609728b2c3ab22c94cb632491a1251a4cae3d98814a65305e40c65327846206728a7c32d0652276a18ec321229e0c72992c5b70d554c8e329816926431054245531f824a044a98ec0e3018d4c6e2ed85a2a633163c190531783a23cca98ac34504161d9c30e8322a62718b435453118e261c92987c071054d4c361058322a61719043604421868a1082984c5b50d554c1e0f8909aa60b081419a831aa607206440591d90d8215c42fb86a4a60304ec408c32910214bfe1a386d8a1ab175486a52fd85ba0b3297dc3bd0add4be62c18308a5ef181435e52f58baa4762979c6330d0d4bc632187e8a5df07ec3fb52ed84020922975c2010b454ba606a80a4a5cf16bc2db8a3aa3af19548eb52e58bc20d1436f515586620ad48aa9176a5c70cc489e5177866245da96fc1e1054d4b4e1e285d708454b0616e85fd05ad4ade17186668b0b06ac180441188221612948c1131ded4a2e328864717e5201605d8804a4f7195c2a052798ba643f28d1c2ad157d45e63298647178d1ab62da86ac84b306ac12c477d8ca206ac912877d05a945de15a831ca253175c8bc51198a8614ea5bec3c507862df285cc7b30ccd426e05d85d704b9419608a919b01fe0c7282bc2ad0601410e0d285409fff16841244ce78ca647a2598c3c50176175c20f4b2b855a0c12594c12902251e560ee81be890b165c18d44218bc2082c3ca41b3884206cc24286e3225112160d9848508422cac23290af097e16341ea81330d7e2ca40a28341163e27dc9658573103647443718b3e965706cc31c842111be2cc46738b3f0dce2cec32086c11026433459586bf0b7616f44fb8aab1ffe2c7c19392329fff0ad416882cd03c60bec9708071246d3f1603a837899cf06cc371842096570c9495b41b3a2ee06ca534c63d08ed112e1bc8474836710842428b3d03661a6c23284bd097e49ac945859902662c8c2da8145163e432c59f86e51676) (ReplayFast.packedGroup 6 0x4eac320835129cd10461e284112135539e2a9933fa67e11e2a72c1eb0add4eae2e385a708f2154c9d554e3865207ec91086c30fa1538619486a7100243cc32687d10afa4abaa61c8010afa530aa6fc4db02764764360857d0af6180c23e54dd87620e2a9a0c45326814d362df93fd269a09229efd3df0bd9532e9958478a55f4abc3a7532389be4c8a7cbc6271f2d53262ce94caa89716a4a644397872e512aa18c065286142e632090b8a7ab11bc9ea529b8c9e4a6a3e4c4d90f9148ee028923aa7c719349f14bbd8b522ef2896c3272259422e320908aa9271384a4953cf89c205929a9c5d3279d1f2e32887ca8af315e49a954cd8bb25332a6dc5c7235151f61d4947ca9b3046c08654a5876652928b3c04d22cd14c60ef8530a8930eaca2454d78232042221dc1eb08754e6e0e5939a831b073c0c6537f83d64dfa946c6432519475e37291d6a97f03aca5f539187764e42a6ac3b327214dc619f9370a27b0ccc89e42c383c60b0aa69c1e528654d860f59360a653071499453b98b4e4ee23ffc5cf0ffd4d6e066935aa64f0784993533581a64cd26cac0df1b294b9e2d492e6a4f3138c93c47f58c921fd23f5c6490fd51f960ed87e48f77079c3dd54b781c252daa68c6e724c94f0e0ec93c280af011402b47338cb21ccaa67c5bb0d7d487e1d5921ea2830eac8a05139807e44e29f1d3e30fa1533632c9028a9974da404c8146a93f0ae4a4f54c9a55e46a2a63c2e30cc92cc626c8b30a98b0d0435b54c3a1e60c0a9a8c5710aee4d42861c1e7218553061bc8029016552fe0f08231055152f60f4856ea9770e9406f86f2a97316ec87354b781124d642f180c0a96b009c0594279841a09e492854b38b1a10e2a58c5e3086d52be0f3930f05f552b60918704a8fb048ca3e437180761dc4382800906e152ae07291c8a953165c2d0843ca94f49fc2b242458b0e165c12254a5808203b41fd807d2947008c1bc548781da521a661c1e91985528604c80970b45527e15b8030a93b00bc0ce43f18b6a0f0c26383f0a2cf04948b351598d3a45629e4c3272791526e0a0813d2315526637685f0977b0a342f64b9f8c2a186c3434b99973e2e6426c8bbc973f137c26a8b9e85071a642f086d70c32168a13dc2830b2e09ea12ec5cb04b944f689e863b292f163c873549590264334595549382ca1cc4a48c81b21f95236270948ca75b169c9d6548f81c649caa46c7c121e305943978818a11718b48a8507f83f643c26f1cde32116105483f50ad870a151c856548b80ee044aa44c70f28d1521e1fd80b2a88f0e2ca23838ea6d304149b4548587da520e04080cd014108ae11585a2a90300ec1cf8f32a8ff0ebc03e547d8cc21252a3dc3ad08520e2aa3cc277239151de0738429018509361de94728487090c2c7824ca8eb05b40aa5473825a50ea298c5310ad94d860979360884f0eb42135471825e0beaa37c0d907d60282a36c3ed014151ae06c83ed28d3020c050546783d601f2a32c4650985518e2c6843ca8c301ec17d545f825e449aa2ec3af0715516e1f48370a8b3119425f54578bbe1b729bcc04926f1515600b801f00f9514e0c082bea8a3005400e807ca89f0fbc050544d86ce0de2a25c04906c64a02161c2c3033d51261b291650716511e2ed853aa88b04649ae5443811a023c2d154418e0a0014084540383b2500a383c0370e0d50fe01b811d074a1c1aa1ec237054150ee01e80e900f950e62ef86dea84b10d41e584332706178ca1254378c5a1a9a896c1f522594dce19e9372885b10b421885a2a86b099413885a2844703e43bb421d843a15dc1115433876e15ba87dc42f071535261d5842f243d330e07990fa996334f41a98d48995f32c46614ca1a86632841ab8caea8670d4c1aa8c9c99630d4c65854298122462a666d429199950c60258061050a0a9aa17c0cf184d50b62f48c80a1cb16f430990e4a857149456d542986a632e28fcc51315f62bfc2a58afc991b0d4c61d4c8b991647e4646542781c2509604480c0a84700fc01e824aa843020c04f541f8a2e4d32a0ec0df01a2309a8b4d169160d506e16882f4991707440e58c8aa83305e48a95413a8261c029b1c7050e021c443909362a8271c840864c478b2216642199413188d307e0228c1e9937505c65481c71935505e0ea81cb191d50561d793a2a827144c6248c43187230dc2f48c41082614945d2541180f201ec17e531b8b4e4c6aa07cafd0a8e2c12a06c7a1092932fe28b8cbea81307940cf540788564d623a0c513251e490c65647038e821c0a9d1c5130a2a0e3a87fc3b306f1379640990cd0609375665c8357195136ae169827c9ad71c743794cbf83c6067a656cc89197e0d5c6564c2d83d60bca615c07900ee15a2453c143027e00c223cc5c70c821d3a02bc0571b150be687f849280af30b46158049008e376c6d584790a6614dc45380570d064e8c342405780ae011c6d582f91b8e01246ed84790a6637b46ea8d6b1bc9447e0c282be9bab011c6d58c2b185a01246ed84790a6e229c9cf916c914f01246ed80471b5611e42998ded0a6e015c6168c2b0c2e18d417c82d31b8e3694a038de526d6229c6ea4479808e36ac0248ddb08f206f4015911f021d501e31a8d6b8cc222da23cc0491bb601ec03b838f005a043a02bc0471b5601246ed805708f2049c094911f1b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x17540fd87bc8c7718ec35a562f8d2a07d42d687bcac5b4ee49f3836f091a11ca9f3c62f27cd537e1da847aa4670bd4171901ca19f48cc86794deac5713845dd514d86fa4532b14c57310361d943d5846109a61af42bd84b6ac4f168413f55eb8c8e18b4af556258a961ffab11c2e305ad130e23283d50985160615682e3064a191c2c096218eaa0b5ab0fc5d309ae1af2af5c2ad2bd54c1e100827ea0ff175483f428b85164c1ab0ec0a907a21012b0dc54b0fd558661b793b6ac2f02ec96955dfa6a24aba3fbc7f70d65131627583d5098a577ab0ac0ff0229446688c82d4a897171ca25446d822a466c2365409840650223fbc6150979130e15684bd0986133c09987f70d814f8e0fa93e2ac2706ac3b0875505a94a961e085eb254a1072b08c1df04f5555e9cf8114aa1f543c3cb53b78aa64edc9dc50f98782555a3fbd0cf061115fe2c1857f21f21fdab07c2ad027655e2b06c54b0a4d582e32091caac13094490656078b8e4832b02c4e1090d569e1e295a6a35f46bc40a56038b2e0922911c32b03ea16dc91156018b4e1ef2affc15502b6022c0a355fd81c6030aafdd12d0e8547360fa91cc858b0b14314425983e20a2412c55f98b42130aafbc6412bd157d601f82d0a39b174c1e093548967473425955f3864657c630e86deabdf202c93155ed85124c1a8c7c5110ba206ac8c755eba6a2538237ec5ad0df91f7e26987deabd317543a753e1a16a11e22c0c761102a4f822bcc5810af1579e97583428147020406680a2abcb076c14f55e38d3217847c0537780ea4ddaaf0c6990bc24482aefc4eb2371577619c86b6abb71d841824ce9828a33a2aecc2b50662573a259c32d0965575e10083e0abab0f1409d84d908f91fee17192b70ff61dbc1ad52c796564b1c95b55d3aad6101aae8c2010f99573e1a2865aab9b176429c5529851a54a2ae5c28d0b9617c2ae4c0e3217d4ade32392b6ab8f0b8c54e55c5aa961b4474e446d88da4382ae1c5110b9e0f143de52f18a224bc2ae0c4530a0956fe2e48ae2ab7b527c31455bb89ea4aeaadcc3a701b256de8bf80a0a643194c990816aa75318549d45283856a4a0aadac3a70e0956ce32982d6ab630e9c22655af8cae14e2ad6c6170c3a1a22ad5c2a11d1156a636192b8ab4f175c3de55a5809e01442a055938b42091a997c28d0b96564c997815d06b954fe2e2953eab4701ec0dd4a5f94be0a244f455a194660a24542517fa2fe1132acfc3350ded14a62e2854b0c8614a2acec2090311566e19886f6a78f4ae48e693c69ad70b5c16c82af008e35ac0d755998a96190c33255978882277a9e3c32d278d51d62e485ec8e7f04cca3a46f18e7e1bc2acac3d509ca1302903c02d005e481aac9c1fb060d56462d987bf0e8a5644110836f013a100aac8c5b30a35563e19d80b1271e0f82ac4c5c92b1156362f183d50b45562e2dd93709ebb0d441ab8f5cab1311042f55587a77a17aaac2c1dd04f5560e2b3952aab03150ca63557f8b8a152c9ee5119834a4462ab7c0b12ae255ba8f5c1fb051a47ac18154ef856e53baabec5d90cb214eaabdc5df2a7555e634a87a70f5a1fa42b985810611370681b81631b8155dea838762aaeb1c149cb5573870a1f243ff5571867605cc8e1556f8b7e165c9c193fd28460664881556d89d250e2a77c20329dd55ae2c685a1049554ee1e5953aaad30dbc201556782760f1423e53c985264f22ab2c209036e0622ab1c03f007a090a1f1c3e30be15586229955f87961012aaec02d028d556e9b48146aab303ac05955578b721ef2aaac1e7053d554e0cb824aaaa30d546bc554f86ce0f72aa6c3531af33ae40b08d78aa973964aa4cea902c235da8adc32f22b5329e2e48ca6aa8f05846ba554585c6550e0d5951aaa8301cc03882fa9e170d4c785553f8a9617b2a9ecb1305c62abaa9dc453087154e67e792851d2954de1a2953584160c7a295d0a70a560c82a99c4bf0982189c2d083209e173f640af8f0aaa632fec5f5854717e954be2a98bf8898b186c262552d87ee0ffc2d1530d868a4c32805d00b1f9a0d547a547b98b4e154c9dc93bd0bd91c2638487b8aa57079c17d5497a92e0c82a94c5cb0bd9549e32b853aaa4b056c0759236aa47135474a4a9980be1e3c22649d79532275c5254fefaa3a2c526dbcdb708323fbaa90c1e905512a6614982891531547e2ee81b70312068c29d551d85c62ac2871c0f305512f7e87185a109812ece5ef8bb309a22f3a4ebc28d13ad546e32185c50a9614a43c88664aa3316b411053dda3264f74a6355178b9e54561c287c90a59544e17d82ceaa230394154550f8eba14b28c2c4e12309543626d86c0aa17136c8ec52a3a41a118426992a3102554268c991970fb1541e2a985a70f7e1d143da93b904420fac2fa5505a2961d5aa81c28d275554066e393ef1b1553fe9f782cc8823175c14481f1082153f626a8ef6a9f70ab409d846121f22caa302d221100243cc85a86310b5e1f4c18386050afa1d3aa7cc553298d4cee320862d0eda1dac86b90b526761a9a5dec5cb1779229e23588a7097e130423683db006111ae23583d9097953de1e780b129eb16fc20354c78c8e531a147c3c3098e0a3c94b54f380620144a6654f1805e0daca6654ef832e0622a76c2b52511440e22d9102a9d7169c2a987bf0f6a4ee41f485eaa9d3) (ReplayFast.packedGroup 6 0x4bd640b92f4a5ef1a442e983c10f7a1d8c40b92f706054ebea87848aa5534aa4245533b8bfe4882991c5c723b14c862a287fea5fb193cab9529fa6ee4a46079845ca433135492a4ca78a8a329a259c4b3257142ee19490baa2df0ec46aec1e50add2dc63d687ab0ae6202c9804b6f86a217b25b6c6150c1e139c34b93d696d70b8c99d835a96cb190c2d4854b27e129f62e485cb14f92d7e2a5854517dd2d5e24c87038c6a1a1a2afc7030abd2d3e2ef8432968f171c58ec4e10c961af255ec43314df0ebc1c74a03851a130a481c3d509d612f247ec43f25a11ede1ba94f68e575284aad46a581de0aa2082c091028d02de05b8b6b020a2dbc37186e716e22db4b298a0305264eac5b24105820a2d7c395810516be119434f80b70cba1ba4273964d08d62af431e963c820b041426a8b56820b02dc0828b710dca2db43528b4724ba2d5a352c0b7020a2dc43728b6d0f6e1fcc35287db0eda2dac2d48abd100247844048745016e1b945b684a516d623fc481863d16ae118432296610c4e11a447e83250676280c1498a6f169e02740a98b1d026610fc25b857b0be12d3e110857d2cbe17b258ec153080604cc237966f0a0929be192890182da0d7247ec63d05a20b34aff81e309fe05cc0ba929f00f91a965b6862d16d616a405b8901286e4ae435283251406131c5a38b5716ca159405891c30c8a154c27c850127ce357484a86650922123c06c82e922291ede3168b6b0b5202dc3db90d7286e4ae435283251406131c5a38b650162470c9dc85012ad104162528b6b0d3e02dc35d85c70dd2542c24c88131fbe435c5a38abd163a29a4b3293af16ae0414099948d02da57fa05bd66d16de02dc5af929109ce2dc45ab864b21ee2d3c39a96711026435c40a87b30d1e23f41928abd276218f4246849916ca2db431892190cce0aac97e48fda86e1cae5b68abd083712649d840b796ae02dc5b892910e5604ccb3788012cda2dbc25284cf230a13b47ef8b472682280c5b2837d8c624ae205bd291099e2d5c230872b026613a45a783c5096e1eb439887a70d5e1d54b3787d92cda2dbc47e8a6f049e2c7432991e9091605ac0b2932102420df405b841b2ce22dac2f8829706ae35aa537d2910e5604cc5ab8461099e13a45a783c5096e1eb4398916f14dd1caeb368b6f252259cc40388010d5e42d4395967509ee2d5c230918516e213a45a78b5702da2c7498f93231dcd59d6948967310024784267966d16de59d45a3925516ad59d6b3988070f6659b45b781532cea123424c8b6d0c5a4adc58e56758a160fec23a5673acda2dbc9d78b47098e4a5c5b253af96ca18c495c9665275e280ab38c5a916d559be26791e1216a59bc25b846116ad59be2bd83c5169e13a45ab920d16e159961929664a52359bc948849b1dee4c7c28354678776519ab37d66f169e137c5ab566fa1ee2d5c26a8b5eacdb18ec55e566ba30259a614984c2acc3202440387bf0f665982b33c4d324b559969108b64acc70eec9475661ac5a2d92b2fc55316c959763719258a78b1b8c36b85872789596e3c28422a8330714a0c565981ca0a9ab2bc6330d6559561da80410096039486152b3a51a151c9594ce981d60aa23fecce90ff9591631e82d0ac330b749e455ef82664a0aad4c4d524b54f2619892db8c7a4b6a964c20b25914b1e3d595eea46711d4233837897e30cec17a47d186521f4239fd5a923f51836306832905c618b425582ad0c8e2fc45f685a90e7e1a9a5f8c32905c60ab432392210e7f5884403460d8e7e1834b2a84ab279227ba39fc60d0cba0bfcb2986e9246518365f8860d095629049e48bec8c1b183422f862f0c7a12ac32396190e7e0cfc5ff460d8c5e143c25582ad0d2a191c3f3860d0fe615cca7c91fb14951cfe317863d0956191cb0c873f064e292a5f8c63d09560ab434a86472ca62ffc5f8850f0c5e53e43f987e708be58623fdc62d256e1fcc3e8d0cd21ae1f442bbc5770d4d1cfe31e8477091a4b1c39f87faab1b1a6cac64101820245b221dc04b08754dfe1de937ea3af18d48eb47f78dc61fda161c18105851ff619c81450642185cb2287fca4a718bc92948038c2e200ab2ac4ab162148ce1a59232aca70d042de86beac3329a423d848d2c31584e156961324251fde27396530d661fdc307859527ad594e27385870b1a4f5c30d84bca29b0f0422085c9083e107405b80b9229953162de94c4ab9b1964ae656518e920982b27c43f08095936273926aac971b5c89286daac7301e4b1c56498a96151c57e463b867e18eab23c06d007e01ac17d82c8ac8b1634873563980e21172653c5c50bd51c2628787088b0307ec18144c38b56329a255c4c32c8a12ac2c086bf0b7a136c17196392c8a11e432382ad146647ecb108760ac73130cb2284ab099e1604af5d0af0b1a1afa261d5eb2c8a191c3a78479098657acb2284792c722f62261c5d30afa130c5d65639ac72591640a96438eaa0ab4b11c6472c4557ae19495eaac830d941bc52f9a19a43bc97c52338cba48cab1fc5c70bd543e62e990f8a2431a6c28985dd2241486631e850f102e20543df87b30fd2117c534847b091a0dbc2908667031648623bdc04705b50e1e3bd8386ac7b11dc23d849706f14be697c84b6ac770dbc290563989b612aab1bc37908f558d687b8ae0ac67165420356318d2a)) (q (ReplayFast.packedGroup 6 0x26ae99588fa854726ac27884f309de007c00e84e511ee051c24c82a3016e012c0328067121e242c2b6854b248e3e1a151c0510096176c21b82a30b1a23b412a84c7122d26ae27884ef099e0144025848d135a23c427284e911ea23dc48d8461135602dc2ed95a5086e195c2c6890f04aa431448b49ad89de0144025804d1dae3b8420a8d849357193c26784e91236173435e88150d5e58124d4c7950c5a16a42e3864108f24cfc5b788168f2b16a49f0943685ef16dc17b44b39292251c01843c789660f1c0a287952b2a269e27084e317251e565e584df21ee2eba379c45308051bae2708b5889670f1cb3f84b28a5b0514aca44b38a5a1bac25984df0fee2f22259c52d028a12ca295c6e50dad12ce37584df03660d142678a7f12c2258c29584b301fe1b9437944b38c5a0b8c2598335144d1bce32a86d70b2a46ea375c4cf1292251c853814525062b72296c3c7099e45aa1e3cb5909be43dc5a843878b2a42ba16dc3c7096d09861aa904484bf0144a3f41a98602541413040ff9676291c5eb825f09b61aec07f8bab24f20f1440990ef03522dcc5e38461096e04cc8aa8b0c8353097c3268a4717ae04ec1568309178d03fe5e38a4717ae03fc54a81a9026604ec5b9820b25062c320d4ca4717ae118412f84db035205ac3eb87310af652420d4ca4717ae118412f84db016a06a425b87ab103256f2151c3cb08a610da0d4c0ff152a178c5238bd708c2097c32684db077e15ec1e190fd1716205422986af236d03fe5238bd708c2102c12f864d09b626ac4d385d50d82205440988190d5e43bc39791e909160e6c16d81ab035203fca4984b702d6033c09083c7070e017a07fc25f049e1aec1a78a4717ae04ec5b9813301fe0a8a16dc25f0c9a291c5eb84db0d8220543aa86bb1356269c82b8b73161a55cc32684db0d8220543aa82db05620abc23086af05b242c424591e907362064397881321de1754a4984b702d6033c2c183c70792435437581d30de5097e5fe8be916e6097c54a95d91619097e5fe8be916e6097c59d416985b20d5c0b4425f8a5a2c3212bc25f0afa095a296c24f135a26a431e82b50a5a2fcc32c85d9222611a423390ab25060cc40a082d129e6065cb30452da2f22f1c5238bd703561744a8a8bab0a5a58a45fd86e321d514b60d58523056a18f45e39179049e291c5eb84d50bbe13a464c852d171645f4a7f8e8122121e54165517d864a0ccc3568bfa9933145c0e08c9897d32cec5238bd702762ff41568be9099e13a45e39179175611841e292f922f92fa65238bd702762ff48f38bfb06522cac2b9880d17d1479e1568a4717ae04ec17f86e324fa592c945860f178e496423084d517164be41e1917d8e5a1d4c25b816505ae1eb41a98573165543e62ea9132a1d718ec5864f3b898e498a6e7c33102a9291e8758bfb1b9e2ff479d84e51756174c5e3864b135a26a43fe8b732986205c586869126e6562c5238b8b03ea0c9c2bc90f8a1d7373c5fe8f3b09ca2eac2e98bc70c9643ac5b994c31026435c1948be9a4422fa2875c4652ad22c3279dd459028a2dcc8f38bfb1b9e2ff48be8f3b21d6479c5fd8dcf17fa05145b9813322fa0c9486551e79e76096a8bec4e1178d3ceea2c81331b9e05145b98bc717fa138432586c11026433437492cb148e4dcc5864dcf89ce11ac6e78f3b28b211941ea84e7135a26a48be83db161945f65d586cb178e466c26f8ec89e77373c1ea8bab0b2a139c9eb927d0c362f1c5f990a5097e0e148cd8f0589be3b626e7c4e7215d0aee27388a68547390c127813b16e61f3c52382892b5503fe127919b0226045498f82bb00ee01c401280ff037203041918205148e0a8c6e78f0502ba3d0c1298f3a9e0b3c141298f0c9b9f0a246d7474b82ba373a296c5d1079645f42298a470866479c1bd874b22c214b2b40c5df087958a63188be8ab7b1f0459d430989a61184b1492f90612204c2be86bc87b718f434d859907b656f2b3fc3d509d642ba25cc61b09721b5ab09c6512c2558062879600acfb16b4a8451878a1e16bc8c39220acf714843d78807244115ae289856aa9c318c4a70534f83ea0cac899d1332cf617f49a7567b8e9e17dc89956798b521a9ab3bc7ab10321eb42b99336aceb150429d836929b959ce0f2819c85770aec1078322a837506c16556718c7a0b4416681e325c159beaa686d11d79463e0f88289231d59b622f84b6abbf022c01854c389c61af29a8c60b0c0617ec19493512bbe530c35356658c7a00fc16755138c7a01b401f806b2a25598689c90ad8a8245bc29d46ef8b9e42b2029c7230dde014c084510f840a0cbc887564d85c6169c2a99660836305e40d89328a833011ca0c52ef8d2a4bba3fdc3290ff5574e2df95d2a9ef118409d84b68faf593425b46c386561f5c3619220a5df136409d83c529ee1d8c3d4965f25dd598614685cb27bd597e30584b6a14f0c64853550181765402b26c7ad0e6205aa2d9c50f0b6557fe14c87009fd73fac28c8f8cabf3039413495e4a9971904a6593e6a7c34f844004b6f8f6a2dbaad3d5a709f613f47c255a7a12e13fc7bb54eb967a12ac5ba5129a9d64a8a2d9c5b3225155ce0999154aad30514afc9282aab7171c8ca532b8c82582c99593e6aa1f17fc8ec42f783e20bda99bd1d90d8215f499b54f783f6569a9f8d579096d) (q (ReplayFast.packedGroup 6 0xe9c06f84510f162e8e391810a969b10a48a04a1fa63e318238cc51322d247e209bc5130ac9017e770805f026e3b8438c86230c2611dc289840b228249e42798cde826f144c205914118fe105464093310c46184c23b815326f6313a02fcee100be04dc2a4d33d18fd04de38c8136889f144c14fc453228104de3118613026e3b8414f80b50b32164421b8515076e0de42cd86250a2e184c95d8c652ce605240a78c99221a331419089de853f0a7c05a85910b32166c31285130e1a10dc66c8c4118ca2d141ef81490162053c64c8c6f198a0c842a4844f174e02dc1958a1e8a932e8c50e832b1699113e01b83a701a601142a28549089e047466a816309e6335a5e3c713013d1c363118613026d0a7e311861319a604dea0a847680bf3b8409b870d053e1c64670839d06f6333c62185990b2202d421b86250a26145c309805f0fca43545e38bf3059e2b6a5e3c513128a01045e387e080bf011405a8ca5283a017c5d5d3ef18b1017e67081d5006e32cc08d805f0f42338c27f947d19b91c66311861309fa11da14fc37b076e0a7c06680d10e324cc46368c0a853f14541db837907be0dec14f87112906304438cc515076e0de405a8baa853f1c8c1bd80b5053e002c0408bfd2662042c601429f816a0dec14f8515076e0de41ef80bd0e321c3c0508bfd1823186428986130a0213f42b2928f0d0d2ff628a83b706f22eae2c88599086e30442cc859b0c4a145c30992bb029232640a7967306420b444ef8cc6853f14541db8379049e2ff45d58c9504a632940f485990b12101407492bb053d2eae1278bfd076e4cc46368bab006a30241298c0a98db144c9214bab9756093c5fe83b7008a323c63e8c9103a631b427e8c9698fb144c9474bab8e46094c5d54c6d873652b25d5c3b70a264a3c9218c9d29b230e2386c5130a2a32041d9933106f2301c1ef80350102033405087110e1a1c5c05e824f17562ff463b8253248631e25d5c045190e0e746198c4f27de31ec08d81d70e0904de5d5813719092eae09b8ee10b320dec2c880b5087e10dc63285990b36189428b8613029232640a7832119922d1495d934913bd04de2cc837b0b2202d421f843707323b842cd86250a2e04dc5d58c65029232640a7832118da2d1495d934b13bf2ad4570832b13bd2d163118515168931962cc85890a2a10145e38378975731945d580d3180e02041f695b6975749646274137826e188c28a83df168b184c5d58378826f1664099837b0b2202d421f84370732034c2cd86250b12184c22687890e7604dc192832121ce31f41948b4525760cb44fe4c7d899604ec5a9413781a611340b187890e761e2c39180b5087e3b5c2cc85890a2a0ed41bc8405099204dc63e814f236e30cc08493ef267d31f663e84f319954cfe08d8c7aa67b144c8b253318a2a3e1e1d98f8699bf337c20a8cd6824b04949075259809a03f492c529b8cf6159293cc4170832334a931d1bb1741496628b8515007a577a672c1db04d23392041c08301ae027a923c27f068d48f613691c8a4130fb40524b3b83d61a0459d51e7808e072c3804bf38c4a184c5f982cd283d46ee2a3854501fd46de627815d182d45f6025804f05091bb62f686ed2cf145e603c9460a21301e403d82f2a1ab435466950c7a18e31fa875c2172229435667085251929431e63b8525190d42ae097849905f5429e097867f05f5425e2898517280942560f390e29bcf166c3128de697d3145c5f4509186522b12842c51303d6431a7e0cc0718f2085c63a4c6b98d231ac1ab8c649f37188c2cd86250b12145c28a8247014e05349984f8787f60de2770c6230c2611ea76bc6230c2611da6f5d2092441379ea4d83209bc30ef42044ba98b8a17245d44c998b12184c0a790e697fb077c6724bfb80ea48f25f9c517045e2fa60f0819c97af321ca168c78978f188c3098bab876a11da5c5c00b29ad2d9607e942896770eec2b549ab81de555248dc5b7286d243e1468fe291ef3fec7cd82171aad23d62c394b291db0ca435546ef8caa1b949eb42a388c24cf212dc6ef05460184028804b00ce23b4a6886e711ea23dc12d88f091ef1b9c31988f691db1bbc1518051009618e447688f1086a13ec47bc6b30b0e518a476c6ef00ce23d4151806100a2012c20588ed24c2096e12d845d11ee134458648ed8dde242c47a890f091a1b8c48d84dd13551bbe0258051054623b459d88f1091a23d45b288f709a21264377890e96df42446f3841521092d96151928711d92cee229843491db0a8c028804b009a2d9448d88ed11e210d427d8ef711e243dc47b84d311e923b648588ed00c2019c205845d08820a8c0268b3b1dc52d9648b890b11da0184033848d148e02dc5b78b6511e211742208b8b0dca243c316929b11e92e2e028804b16e7378420c907c96cb291c05b890b11da0a8c028804b091a10d41ea84fb11ee4714263890f0c5a2d925b7ca47016e242c47682a300c20144027804b00ca019c4d688f1086a0f5427d88f7098e427a4d6c40b0882117483c8fc1212e149437289ac9677137447a4b0da12e421c20a8dea952b0e1426f9086935b15b484a43d587aa5a0247dc3c126a50a8e267848d054623dc273891b093226b448742a3854623c42678499121e123447a86ef88c226b448d8a47016e1bbc47d4a478bb21964ad249ad9216) (ReplayFast.packedGroup 6 0x4646198c7324b2317a309cbab0c260e640248ed7025e1624005855f053e3b845a28599080a017c0ec811907be0ed402080af224e3194619845118d21c6692c8c528c272eac76b812f0b12002c2af829f1dc22d142cc840500be076408c83df076a0104289859b015e449ca0b845122ca328a2cdcee11dae0ed49d18cd888a300dc1d385e908a21e2c39194408ad7017c770829f0b122d142cc840503b204646198c7124b231622afcee11dae017c1da816d0a26159433d87408a93017c005856a853f002c02f80dd01b632920eccee10a2645947708ed7168a0f7c02f8c4518820764621800b1872036c1cc829f08a21e2439d84cd0d3e16242cc8405076a01041ab8c3b187e312c09785490cfe1ba405786d1224e311a14fc00b1dae30e428985e918964a6c62441d980be002c76b8c3903b2312459d8357187507667708b45053e30ec22d81d8853f002c61c835700bd0766770933100be05b402081d9182a012c0a98b65185d07667708ed7076a04bc0209127186e1494601800b18722d141ef85910b36144c05a948304a609fc38888650e7a01f49cd81e302f230d2005cee11dae2d141da80410b32162438c840501e631b40058c49053e31040ec81d7039630eca2f8c3683b3017c0058ee11dae076461d811f0e32300c06a8035076a16245a28599080a31b462480f307be4de4388948328d230fc60a923d1861076638c8ee11dae002c1da8589168a166420280f30082430c0268c2e80173b8476b83b50e3231b402f86250c26002c06a80cf18263004b2a8bf3059e12640ec400b80161c44391805f089f0464086429f9dc216245a285990e32113c202400b8b123b845a285990e3210142898c0d1812002c14f8c0e801730346048be900be04647708ed7076a16245a285990e32101463683df0082287ca4180a100fe000c00587070abe01349d1918b01fa31ba2afc5130abe2d3460b4c0d9dc23b5c1da8b450e3231b41ef805f0082304c50f948318e630a40258b6518bd3026024805f023200dc1ce941317d316247708ed7168a166438c840501e60ed402081d703a2072c5f48c0d28be30225f4cee11dae0ed45a28c6d07be017ca4192e904262fa46458ce51839287e06a94450fcb4c44a3447198fca053477093311dae017c02086230c4a1c646118a1e8e331f940a6805f183230c438c815d18291c6628b93271dc23b5c60c8c352662310c38c8b4507be0ed402f8ce52caa30dc61d8047038a047c9d18c41073255d260cc7e5029a3b8476b80410c46189460c8c23809602248c58b29020d30663f2814d01d6145c9938ee126623b5c1da805f008230f48618c1902ba313428b93271dc23b5c0758041076a430c3f2814d266231c43128613059e16442cc851302524e8c03e843703d2076c6338c6f18e61054a154c1980be04647708ed7076a308c60c8c27183a073c9d18c2500920e646194c3d809a017c60b815d18991f960758517264e3b849988ed7076a01042c885990c4a184c16887e52caa430c0268051086e316462b8c17082a224260fc3991e65266e1ce8f328fcb3b8402f93310fca037460f47e59dc23b5c61e805f0232145c993810d0e421c8c99883b50a2632bc3f28c1f2486266a60fccb306a6331a4cdc05f199a3b8438c8b4507be0e9c8f3899b272e307a61ecee11dae03ac1da805f008230f4617804d21863232632c51719364c9c6454c6181ca48f2627d4890e012e2e5c580a097fb425c5fe4c3381f21c1a60dc1eb23fd30461ab8c0c980f036c06a8c0a97fb01240238c9297af1b44ab69358974f18bc9594a1f81ba50ba4cdc5130a2e1c046458caf0fca328238cc037007230d22b5cca506ae32ca2afcc5f073a315a28ac089012205620ecc51323f21c648dd85531609017e50f805f09fe3b5a02fca1f00be3b843118613183607641db8c6d0a9214545fe84768a9319f484245159dc2287c02f8c1b03b20edc31186130a2a15ac33d84768a2b31ec63c81d31902037c619811b006e14541db8379009601042cc85890a2e077c63b8047080a022401880f702121c9479993a3225d07660ec9331182107666088c330096010428b8515011200c407b81d90236047463d8c83076a59541bc8c7917ae2e9a0ecc04b0a2a145c0208089006203dc6198c81190e076463a855f01be31e46728c7702f2509c12781090e3e1c749cd85488abf321c0ec8c7503a232041d3855f0096145428b8041011200c407b87071865157e024854883b3321c02580410b32162428985170a2a301c64083a7189e31ec0eb8c3317e62d1401b811b18f22f5c20280df01c2022401880f718ca320c0ec865d0e0e266c8dd898c83b30ed46408c7901be2f5c64383a70082144c630849f22ca01f463f81d90092431c2af4c6598f6321c30c8613091a19843448c6197ae03fa627cc87180e145c0f1819d0b324aec5a24c078096010431183b301ce301c0f18cbf00fa04bc5344c078a262d3463f839d2662301c01a8c7b189e084c5f4913918f231dc06b8c330236043439091e6989f31ec0eb8513169a31fc1ce80490a2a0ecc1bc83df2662301c6198bf3023631e406b9114943f287c6444c118082012c6278b6502a52ff699883b318da2ff46038c7901ae14541bc83df167630cc63d811b014a1c44391810c97fb145c10996731f812e9e1ef8c81190e)))) (q (q (ReplayFast.packedGroup 6 0x464c8c094da853f487414f432b8672220214fc51711de0a7c2a485b90a2e18ac31e85b111ae0cac40090b51066164487b889c86571a9c19588808b2316441098691119e174c1e0873511e625740fa9171230d233e467859091af145c31e8833113a00f40208475028a054c27994588a2f24f414f85170b6216444198957130218b495c880111a742d48c248338a2e16442d885491066134c92e88e50956244c50f88bc906716c44698a1f11290a7e28b85b10a92164435d806d00de0a7c374856f124220cc26382a311ad248601e804120e635841f790a08deb22942a988ae853f145c2d885490b221aec00b80150032006c036806f0dea1ba42b78921124643dc4a084b3053e253a491c98712f226a44c049218c820f7c034806f0816117459d898710661d0446bc95d0aa62582419c9950aa626ba3a0c4dd127a18ac020847508ca174c01e803f0b6a4544192956b097a13cc90546f5906624f431e88268b1318bc320932b27ce134c3f990d71e7625a228bc04108ea12344c685b10b22145c4b994cb12f1145e2c4804108ea123431c847b0c4e16c43a08517106d16260208475091a18e423d862708be26342c885b10c821bd43a0898b12ba162495a960a8e831644317874112c2134c85c88de8e83164499584d32a26225237ac59112e6261c4bc862f0b8e4f7446b45b1932225942a48591007a010428785b10e8226dc31c898d08f603fc4be845f0b8e0f0c37a84d3241a204c87784b70a2e04cc423815903ea0ce4486474192ca1d042a48591003601b403780ff0ade171c3e3897d21ee252c1c583c108824d4c956899e8f8f0f0c26392a28a93164401e803f008201b403787c7126215244c847c78b221f1c48ec9270d7601ac034803d0066006c020806d00de11d4201843f09f613bc229856f131625741c5855f1abe569c8518e3920e2421c08c80d50aba0e5a3e3c591007a00fc020806d00de24742a4c475080613ec27784530ade4a1c29987c7214514ce35d85330a9124762c8864123fa123448e87f127ce24aa48ec9210b2242d43c68735123a43dc491856b23d12cee01e80411ac241cc1f59098943f0ad4a8948ef8c7a18e445e48d38b2223cc25588d2919f23bc25588ce935b0b8c1ac498792f2154c4b94839807a010423a840309f613bc2299287130e14cc8514591a43a20e42c888c4931b1194020896f8c7211ea4a9c5af0b52262a49ec04123b524b62d486aa9083058c7344839925a005c3a085e10dae010423a883900d2005427f893d018643dc420493d808200f423a85e10e8224b436b84fb080613fc371806d00d6487417d8939002e043c36f883900d2005400d803f00de552c0a9815b028e0d0c23290af120608042c6838b111e091c93f8267127a259449880ff133e137c4d6493d85c621e249cc0410c7a4814b32492d802e010423a84f3107200542738841828e485241cc04108ea1d043b384f125c91d0602087198c1e1c3630d847a8c6f0f0c8804613a7961e9a2cdc3330c6d16464dd88eb2a26183415a89188b13257426989728ad7248426989228abf266426e89408a93255c26e893c8a6714cc26984d112a514ce4b784d71271145e1a082010b7a508a214c04f009616842ca8284875b1384271893a871b136c271893e84f3520c20a917e84e7011c022915f1d02361c139838d0a6634541d68429227244ec7398ef50a2e3a5410b8841107209e428c8ee307f23b3a28bc0e52bc910a60228d8722be10a4771851381ce144a214c3ad0a6634540238e8122be44e489d8e731dea09e44c6892d0a32145cb208ece875b14cc68a8273008e3a048af85bf22763bd421483ad0a2e3b8c13c892c885309cc2df80451b0e457cb208ecf0a923b8c07384288a93457c0238e8104e644ec77a85bf0a66345413c83eb125914ce0228d87071a509a28bc3ad07563b8c1f58ece871b01146c38047071a3a02218c3ab2c8109ce0228d87008e3a04139838d84ee3b22139c0451b0e09cc0738ee301c234540728e9500e6011c740915f037206fc9e181830a6639cc1238ef5042e210413cc5170bd23a52139d15f008e3a0462e80451b0e09cc13c8c5b086242fa13cc0c50052009c04980950a6a568c1c64273808a361c0238e8122be317462d827304f210b40614517808e3a040228d8704d2076cb2c4513875a10a6214845c8613054c0aa824101650a7e2a989a883b31934156830880bf09b4060400b80be3b8414f93310016301c0ec8119168a0f7c289872108a2042428b80f7250a3012289c05f03b204647708ed7053e4cc40058c070e1a144c2a180370a92425c64d8bfd0e020e7427d8cda8a930a7c76b805f02da002c27d8cac8a2f002c02f8c111815144e02f8ed7001605b428985170a924a6c65645498a2e017c0058dd48a2f3b5c14f8b3b09f633aa228c70f0e422e2a14fc00b1dc22d142cc8589080a0a7c2af851708a23384654859b03a632e2228c5170016152422881d703aa32722a4c517074e1522228c5170b2216240058ee11dae2d142cc840500be05b42898cad08a2012402284f122ca10cc9ac8c2488a30764770829f00be145c2c48b450b32101408c800b07be05b42b58c3308a21c6463545178b12157c14f8ee1168a16642028bab0a2e184c2cdc59b00920e643a045178016144c28b81c3037a326a3a0c05f03b2) (ReplayFast.packedGroup 6 0x15262e487b50f0a1104952452f8782172420e43e788ba0d261d98474867b005431087a31f010cae31e832f05950c0e7b382d186ae4072055c5bf040e02ac12342cd80724c5a14fc63d05720b42110c20d017e026a0ddc20b04f901be121824902fe067a036d1e121e61bfa035cf4f1b2e10547a640698716511c1c7852f0871010600a804d236100f600a863d059a4ed43138802806700ec1f5801b873e4a0200cc5870b2e092a00ac29f002a218400a829f0b12006c318829f002a214c0368019037200f442b80410fa21fcca634015803600cc00a828d11be538c4c5401580360ca40fd801512a6088435385fd0b0243cc3b5806b06b100ce14f806900da0a9c019803d002a0cac4164033853e006c019803d003201b403788f90c6206e448385cb27e6150cabe81ba80df07c4144801b065a01bc11092211315088600a8801101a43cc3b7830306b20aac16e966480df07c400d832d0b6e005403793c70d4e0b74400966521e60aac181406f80360cb400a85fd23d601ae16e8938806700cc035806900da01bc110899886570cecab14221803600f40198919053e21cca7188ea807b23bc00a401b807a26bc01e829f10de0a3401e8995053e01a4036806f003615bc153822080370a7c034806d054e00f401989bf0caa265414f801900da01bc11085690bb240a401e8033137e005c00d806f0715088601e88e500da0a7c00c81b910de00cc4df957d134215140d58faa837723fc2a288f8802f195437291b4802b22bc14f884f051a01a403682a70066231400a80c1002e06ec44780bb1b721b446da84df112906ee00a829f00d2030401988c50bbe13a4a9d8889044206ec8dc4221912a00f445e8033118a1b9445a90f7113a135492e4017853e213c03488af051a01b4153806b002e043c74441bb915e0a7c4278033118a0064036806f0cb219540dd88ab116a15b49228878808300cc14f88730a86151cabe8862807f3f6c69d821b1f1900f690e8033053e01a401e806d00de00fc3718873132e26ec4d982a70ade172c14685530f7220e48008d3907de24d201fc29f0c76213c14f94c523e618ec036806f116a209c144856f0dea4022019c29f00d201b415380330ad6088417f85b30d560a3414f806900da0a9c2ea86bb007e01041a48f8b1fba0cac3ec833d106e0f9c46d433d8b4e1464a94432b844216cc2ea90b5225a1522110c5b30d560a34110829f00d201b415380330baa1aec01f80410656166c19e88f9105a0d244658f8b1fba46ac28c919486570a7c034806d054e00cc2b5832b104d0f9631983e4865700cc110863306560c941f2c6e70d690cae35585ad0b6607c4146829f00d201b415380330baa1a4401e803f00820cac7c48d2f1faa327c45285192a120efc1f288890b76101a195c32b00651aae11080330d56241c2cd88ae8d5722bc01985b30baa0cf441f88df07cf0c9c9f1422180660884457833f2c8d088611080330b66540c35588f907ce2292355c5b30442540c25588da844316cc11095e90c962592110c0330442243445a83e78666591a110c0ff0b660a340198991053e01a403682a7007e01042d388170f6a54a47f587450a1e07ecb1888b5067a591c42383250d620f9c11040338d5600cc3a088bd053e01a403682a70b6600cc4d7890f0d76485c1a44741806626dc01989af0b66540c4ca46f387da3f92355c6bb243a1ba22c8c63d21d90f9e1df803d0082101c35583e707ca1642355c33f111116ce2d986f3053e00cc43788670b8e0cf4410874106661aaa3a0c29f006621bc2d9833d1042219c2e386f30c7a00fc87686ab90a64f8c42b433d853e01a4036833d0d551bce31e829f00d200fc036832521da215c19388210d570a9cab145b3853e213a2c4d21d10d515ae1a095628a930a7c41588208a670ca44794033807a00cc00d803f008201b403785890a9224f423a921d0a6615ac201856f087e114c27d84ef2b4e0e2c8518f9f1abe38e48388119210e074406a83968ad7010423a848d0b12152449e8533243a16cc498932b124d15262a486350c7a16242d9804108ea123429988b50c6a4cac48e4533807a01042b586f30a65152631a85b3008243dc23a848d0d5620042a490b510b91aae31e862b119e59e22c4c5b30b121aac315863d0c6a59e479d8741119f0c9414f8069007a01b40ac82a7028a558c8a747418d3e248c4be46ab8b1216cc2d485c7008224f435587c70e8259e4192847b0c4e57d444e47418c5a48744be46ab927a01044ab84c71e761aac316832512ca225448995f48b13200485a8041243a16243a090f708ea12342a4885d92ca1cd44a54549900242d440387b30b661aec035806900da01bc320960b27ce15222c4d21d0b66171c3e3869f008211d424689650b1225723a0c801216a0a7c42e95f712f916ce4b0829f10ce175446786910c961f1c4bc90f7128e262c3a083c10e6a20fc2d988169227189c346482ba35620aa467c8cf115d23ce0fd90f8919f233c14f806900da24ac41f82a7007e262c3188953053e219c01e8243221e0c949138906919f0a7c01f88af0c7a219c4c586312446241c87682b5064a599414488ce91df18f490048d78f6a58fa467c2dd1bd5220614990b729b520ce85b91d88b7310fcb1f45b18b8e17b22c8c0411fcd157e2e391928a93157c4ae45178b8e)) (q (ReplayFast.packedGroup 6 0x3a6401293e896cb13a4402c9f5100a0b8c32e927d147228ec2b2854b207e2d369f78ef8900b49f451c8a3d24de471451d89d1143a27d4402854323ad284677b93ef207923ae3718a3f147618b497388eb05c61a9c8d3959882d329042ec8b4d147e05a450e801709d228f43168a3b25ce23ac3538a25100e118426a864524ba1abc50890dd24e105a65208b4d147e102c0b48a24969b196437193d924fa287426783c5144a11844fa8653169a274405d87d70f2e04cc09d837b1402533419c8778969b194c23089870ece28f450082e302760ab416b8257a5f21d4a0b4ca1d169a274405d85d7078a13645b287a90f4e1eb48a587850eaa1cc4211837b070a28e432c85d90a8206944fa865302d2095a5b2c461143a0f1426c84b7027628040998b4d13a202ec4fa86530f2e0dec1c28a39299a083c94189e4969b118450e83c509b22d3425b813b140257644f24b4d930e28f431689f50f4e1ecc3578987147a191423084d909160dec1c28a392b0257324c3c461078a136432a86e50ece28044fa813b055a194c25b86132af123ae4758a01065228fc4f286e30c7523ae35d832523da27444fa88eb147e1fdc3718a2f24fa28e45128b4d0ca22d92475c9f5064a20ec4f2863d056a24f451788eb0cba0b8c3169543147219642ec9661283523ae4f2883b147a261c32a845f11d52e2e19492e7286d2d960d5951714392d361278a251482005c2748a3d169a1b8c51f8a3b05420b8c316828d2a86279451c863d056a444c4239522969b005c51e865327b228e40d582e305b21d5c3ae85291475261e4f28a3d066220ec32a88eb130e04cc3cc4987944a0ad419895cf13a2135400b8a1d078a02ec3eb44b5856a4d2cb2281950ef204cc9e4883b169a28f41788a2513ea0f9451f84b5291a1264508816d08ea056c1bb8986969b0ad49a584db2c8a44e43bc81330c822d3451f958b14220f0c8f186c0969b190426d93c905ba00bc86284c70d82284440a87b30cca199c51d8543091a152c23a938514720ddca23853e968b002c31449bf937e29a259dd3cd0f5129f6a4a94da8a4f01c4179447f8c8a45843d992f10a4e11fc3314a738b96465a1f1c5c703ea0a4c193912d132a4d543ec83e291db20044764a1f83ca07ac16749bf86621e62029d4df08ed00260f381e3048500160048007000a000c029935e937700d406b8f32936f16ac3da83e30f7926ce06c9468935f0f0c2e3920d2252205a4d0c1f52c5e1d8c183499f85260a245394999924e561224ec6570ac212724cbc60b060926560fa85c7052657eca8c49918b0e1b5a25ac3c31e76131c25a498da88602ca4c5c0b12ad64aea290c5af0a41261e057807c930318d424c86e512fb19543434979806a00e4149821c92e70ecc22e474f83c60bca354c3290e9e204c86690d70d5217f486448eb866223aa4b6c46b07b525a630d8a6892cb1ffc8c88734900b0a34402495389c24ad44a94961870e1bba4aed6272961255e1c28f0492a7138487e494f89ce4a1a290c6310a41252e017817f2a5a0de24a3c3291565005600a8f9a8577005415d43db802a0f6a12fc01504bd1ff600a87fc92830054acf493d802a566a49cc0152a4924d600a9102914f005445346f7802a1bda498c01522cd24ae00a949e924f00548614923802a330a490c01527651e6600a879890070054401491d802a48da48dc0152459246600a919e922f00548d64913802a45ea3f0c0150fc1243600a8f96920f00548d243cd802a0f32152c015054923fe00a912691f3005488d48f3802a4412018c015006101f600a807c8de723cc3798ff507d63f9a379c3ef0de523ce69a8d3307d234c2477c98512da254497e89a287bb352c10b8f92813302641ee48eb802a379c45a48478c46186c30f86152aad0cbe00a832f1bce0ad434e863d108e4f242c884770c5219cc0f1947091d3543cb3c4053806e014a429c04910a5114606a845085ef1a3c17b48e58d1e461a46fc03928311bfe02486fe8a5f110429748db8d3a4b22467c5af29c1232e3648bd6838b1654b3a41b1838a06c2462c4d519cd219e317886689d718f4888432b856a0caa110c3d70441118e196891a80bf039402f42db88c60b6a1eac4eb07a922f62e38a7c916b18f48ac42cb8c7a0b2a457c4df229922ae34a94fa914b18f4929489d8c96581244ac2092a3d223e1ab8f0a88231a4c20848898c7a436243cc62f276d21ce2d693da90df0cecab7486b8c5e53a2433c64129cd218e31794f88b331664a64439780760e5a430c04f2861217630a93d490af00541de81e922f500ce1f583710e220284001800f0065214e06e8c1e909f3d9c83381611ba1211e00a94ed065e18f40a090ed032e0a923cbc46109164b4c3c28796907f161c2c684369073245c4dc84ab11d120de6928f7507d63daa416c121023e199a415ced9082a3b8a413c45324e210d4a5b9382904303f49f491c880d30054028838b234a01a2167c63d059d1f8e3f18d55073635423f1c399074a354a3c3c7870fc51f1610c80828f470054a33474181ca472406183cb28691bfe1ce82cc8de3011c37881ae8deb00d462746ab873e00ec06e811f0e010d8e1b1945a8b6701d4039856c883b19142e483850a96149c3e2841c8b37005430d8683173e07ac95f45898c6a11da2c0c39f074e41aa2b5c4dd2655) (q (ReplayFast.packedGroup 6 0x119c37494d5052630bc6188c331ea2000e08e83a9021a28c43928003178d30ce002811914620ea42ad90351452135451a4c3198523862617cd3d18531b3c3954c2781b6035c68e4c2594e60cec0a68c1d1eae3c740ae8dc72686114c9ac4c1d86760cfc31e84fb270a29a430f8467184d29ce60e815a937717a41438d5720a61f144e8479f93761e7c08d810d0e4a1c4c04185e9050e30a46178c311aae035c539814b184a2742539c5e914e530c608d810d0e521e84a3e87250e2617a460984ff0c4e355489b80d7029630947954c2f81061e7c4dd8c290bd2053c89b8627182629ca614c11b021a1ca43d0947d0e4a1c4c28084fd14d2189c89b814f0296356479780d7184b0a4ca1049bb8f3e046c08687290ed21e841ab80830bd251f44dd8f73222e3dd424d84f12b4e309461481530bd2483c7314c298676053477f84a709920f7c9a181631b3530962f483511eb126ee3cf811b021a1ca43d0808328fa1c9438983570bd230944dd8a6908ea348c23383b306f2035c1ef8293014926ee08d810d0e4a1c4c0ea84fb1a4e035c149809f00fe000c04089bb1b420e74a3b8f70984b0434394876903aa18f460e833f06760534612861f0c36119c6138f831efe3c04277846f01f2569c7b784a7074613241ef934300ae36840688706984f03b400584fb08ea1a241fd94d50dd225cc2ef898c984b18f4534847b09f613bc1fd8f851e024d0c0b18da0983b18f489b82c902aa189c0458a6908f6521c24d819929493046ac596532981211615c863d08f6002c1fc94a110051e7e1ab80830bd218f4608938514d21a2431391370676211414c879e908b30447038e350a0238b23cfc1d502460ea4330947d0f3e0a4c422884990923cca608cc1109fa13fc7184c119c0a13ec7044083982230746128f5505260a5c80d8eab1c42046408687250e26036c65d8cb90676466c78d808302ba35146e280e101124d0c06094b704ee09d47d9952d26de011c8109031073e30ca612cc1106ae308e7358c1f908e2ca45344c1d982230747aa8355202130766088f5c9833051c1a38091012e09fa60ac63d00a6305260bcd170106393a60ad47314d1304e27f8a689823304498f8dfc9823304414c829302360d4408687250e264c7c75d814f0296345ca108e4e98234c7c7554ba397461c42607cc050e21088e1f48222981b3d4c7a383511eb5071e6068c0f03aa071c7d94c0f981a3e8c0e58fd0981b07240eb81d31f55302e7da81c71fa530260e581d71e71301e79e81c91ea91aae0228d0d1d7e3b2c761808103ae51bc38786aa89774dbc059425f8b4612ec39541298252097a602c1d72b69300e7e7902f0bd240ea4a9c64b12a5300672e815d1af521065fe884102be361a5fece3d108235ba5cfc11b0e0d2e2e5c58b9f1ab60fa46a74bf38dc218cc32a86b30b0e1b5c27986870d0607ac095863b05e52e7e1f583ed20dd2e2e8368d5707de424a1eecb0d082e104c6ed4215873e00ca01fc03f042a0f725b2d38b1ff529ce1a89052948307ec5394a3f902a1d54b114a3d86ea00c20d4c1ab09be0e140d448e5835639ea1b6c36d00611e8e27494568e9b04ec3a641d9827607623c5c5070a0604ac07887a28963118426a84b0867b189419e45d7878a172447242c58c7a0b120d4c0bb0bae0c040d487570b06596a3b8c1e1045e0aa2000c3e9073e0364226878b0f121dc43878001289d28ee30b862708e528e60488097050128c601b9362945f52749e94a25a73e4b5a3c0c63d0f01166e31a859b0b112876858835b0242121a420c15d1081284e7b483ef1a41283e08d811f1be12836072807c9403280468080d71c25280606c80df19f527d69e9800b240d10de1e585db086d27ce02781df00f9235e2a188d693cb115c22a807c887b16342c3804b00a210f24e8cf111e5a17a479a490f8b1e161c8be48eb941a284c3ff8a0e90770e345cc4805805a00bc15f465b9462273cb0989f2896b046c0918e3287b709d421285a283770dbc22f847282d3289432d8a2f03760f6c50087c9061e05a4520864b09a6118436088150eaa27949e484b505ba17f416b89f4866718f415a8333292d1f260b483db140245544f2465b87b6280441d893d13c90f6e17f81bb02d20d2a16ad19b1d9906ee51d89f5037628f416a8a3f02d229043268cab102627941ed880514010f6e86b90cd2602106c51742d5837628f4373863b13c906ee0dd89f502d229042558a0105aa0b8c32e8a3f0dd2512c80e89e5064a560c15a865b121e27420ddc169148227d425581bb14010b563168a3f037744f44f241698f921b8c3728a3f147a28ec973862d07b205a451c86430a960b542e28a0113ea0b8c47593df2a86546c366828713a206940dd42d585aa27d20b4c3d90d761ccc2738169145d0b563e486e5147a1b8c51f8b8b100e1ecc3aa862d14760ab432382e3298e0b54acc8543034a55f451c43d987b228bc3e486d10dca28f435d89f502d223ac51c43d98f921b44365883b215e11941ec83db13c9201615a92e30662083c9a547c9900a28943e484e7145d261e773931f1ef51f264fa865316ca274440286bb09d205a450e8a39070a261c3e48a3d2c4a28ea5b2cb65173d2fa615690570276095a5ebd31f1d992eae06480c7004e01cc0dc4b9f943a02ec1278a3b05420a346dc80c9018e) (ReplayFast.packedGroup 6 0x53c53486272c8a078c42481d50bd207340c78df91c923b7c7698037023a0ea49c080490e4257fa160c2c1001a00140e68159058e304c22c84ff1bfa281c3928713182e345c10b8e7488b304aca0542c1801a13fc002800d039a0b04386829501d2053c0958a6908ea189cb2281e308b1214e1cc908088b3212406f8e4f1dd603e476d804908b1212602883ab00f91c3614a8dfc8583063c002800d1dca0a5627f8219825630a20e6c005001a04ac0c7814b0292073410c85e9241e3b9a10ccd611c76035c84c90a120be0fb410c80a50e221c8c0858ef901ee043a0e6c00d09fe0a540e685e9001a001409581130292052c0c7829903aa0b04001cedf00063442160cd1104323aca14ac1cd0bd20034002812b0226063c6fc41cd801a13fc002818f001a0a540e6812b022605240a58a070e4a1c4c1604459852e50fa160c0df1d76345c10c8c40852b04ac0898ee4839b04ac0898dfc801b063c0068005169a17a49f78ee6801b00340a9818f183e0a540e68c23052b036c60f800d052a001433f812f031e18f40aa833f06760b04374849709e211642f481d51bf200dc08c810d05261c940b485550aa6212222cc69908b20384044934311fe030c413957d24764594386400d852a063c0028c3f001a1cde73581cd8bd2398a006c005031e0a544298c3f188617a406d815b058e311408c810d05261c9438987371a2239bc04f800d039931162f48df89887036c4298295031e001461f8ee51bfa046408682930e4a1c4c620cd1724123bc261fc12f241d214e002818f10a631042f48c3f1cc531069498e6a987b078cb224853829a063c61e85e910a630fe9498004987b0534002929306aa3aea613c00b273d0a560c780050a0a142c14a85e9187e4a4c613815b066230f261fca6908d2142c2828dcf250a30f661e8ec2984f05349498e6310a70d547594295831e142c2828005052a056c0a98331252630f47654295831e29a4234846708ea4e140028295058e0554045863728924a4c7358c27006e281c08c8725052e0d5482888532095309e1aa8e269823187c005806300e20bc41528c110dd21b344a54637809e309a14ac18f14d211a4313861f08ea002c28585052c8a0cfc19d8331052a01d403c807b06ee043c2e080b31bfa26340139145187d0a5653486272c8a0534198833f031e11a42858505000a0a5431b810f1bfa30fe50387250e6e0a4c61e8fbd26523e5261ec6d1069518de002818f0a0a142c53486272c8a0cfc0a6829508ce11d447f8537815e0de214ac2f1024e1ba446586d11461063e0c784fd0a6e063c534938508ea03c4002812b08d2043c0a782c7067618f428086831bfe0a541d988ff289214fc234810f0c6e346261dc10d023a3bb231bce77042e05a42a9854514890a561d988ff08d2043c50387250e6e18dc06b82951a524ca4696463788d20ecc0878467140e18dc618c3df06f1281e086811d1dd518de39287131cea345c10b80a48bcb0a4c0b444599082393a22bc0451afd063e22c80050a6e0cc419d833f064a18f422b90f708a630c427d812f093213bc61d818f02a637fc7368037026604640868293052e1c942f28091028e00b4234963c8bcb036c02b8c3d1e6617942ad8a17145228d45038a4d098e135431b418f88aa115c09788ff09de13ec22982c7067605349a18dff1cda036c08c884105260a347818f35031e3c1a61dd293021e054c01280b29863116422a8453246629a222cc00508b230c461d4c3d985e37b261dc45914d211d423390fe986f37ec0b08d6298630ee424c954108b930a6a058a6888b3001431e83df08b230c40a99293185213ec61c8dff1cda036c08c8c37021a0a4c3928d610e264ba261cd21f071630d61b5847a9853001422c8c3102a64a4c1ef863d001614dc198833f27624e145348475254e187c23483f918520a6401b8c3503aa30dc5e3810d0e4a020c7304c3783aa00dc08c810d05261c94389808325d2343a61ace6b0232043414987250e264ba468b4c298c7a30d46ff8c290dd130d622c845b05de0bc4619d451028d30a66148df69863116422d80050a6e0b04163863d01520fec23a847b09f604bc277861b11fe30c402580c52b3a0a92618c331109e592c1a543d985260f62617c1611de9309e495803102fa5912612c1611bf5300e04081611a292f1e08e8e6494e753bc05382a4946330047214537800a14dc280812b0c7a13f49c28a690d06189c4cdcdd92c89208e149828d104506be27e81ae8f3f5144a434537800a14dc168812f02aa483c73683551d7914de27d82d182b606be534847508ce3e1a041c0491335001631e800b0f3e020c2f482d1205a40cc65a80051826186c5128ea2800b020c2f4879f1c3a32d481981d5050e3d3c7e58119021a1c7c392871d0e261cdc149828d06aa40345398d41000a4ba404f8a3107de00341d4839d0a9a407c0e681af205640942378f8f1f62459429b82c494e70cfc31e814d1e2a05740af8dbf1806232c27886e9270a1a22168c63d00161e7c168850109fa33049c28a251d590b463cf808303aa30940a98c2714e63d5c7118d470232043438f87250e3a1c4c149828d05a2001404f8a31001a02042a681af1b8e3ed4073947894e71e7c0418c25184e054c539833b067e18f400581d5279213ec27a93b1270a29a423a86890c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1403480030cfa0bc43408a6908d2043c28590951d3101a6002849914d211d431383b7143e0b3cb39802100d205fe0b9817500f901a65348627059e11d4b39817f004e00841db8a1f0ad2119c9e984690c3e4ec49e4800b00d20a84098807d126a02bc07a810502a504c660f813080d31774a96814702a50016002833b039a050c0344005800a4db41b142c18bea15c42f94005800a189c50f82cf29a64bec23a4101944a3a62002c3f10c7a11eca6982cf0572040403b810f000a0b021f8ca69000a01a419f86e909e20fc42b2443b8b5218b437643f1a7920d1c39942c18542077e0018e98820318f4029856e800b00141de8775000a050c31e847b000a000c22c801d004a0404609885722da3a62080c63d08f6534c16782c908b24f2400283bd020201dc0ef81e90a62449430e8621067e002c2f286250b81040697d800480d318f489b82c90c4e1f12002ca6908ea189c1db806880070a1c001810103d60b043388681000a026e19d8a6908ea119c23483b727a615a405883e10b7e165cad28920800b0fc4080800305821a040028475076e026c41181750b350f36149828d139d026e08082c100061a0453482f107e211d421d867103d60014143885d08ea0edc53484690c4e15a42ee89c50b3650ec078938f04fe44e40db84eb079a026c15243f18b3a040400182c10d02001423a89a90202000c160868108ea1e7c2ce84670c46187c9d8867105e207ac16e80050c7618f43e38325066226ec4ea89cb10460dbc2a1850b087e23dc49a85c30bb216a42f587dd0fb645843bf829311d60fc432d89fe93771f1c198810100060b0434084750f3e167423386230c3e4ec433882f103d6001431e85e10a1623de1db93910d5a1cac0a947c78202000c160868108ea167431186270c3e0bc40f587c711ee208c60d49a98676056c058885c91ef056cb2280af145d1f1e1db815b2c8a4a3c9a585dd12951e7e001810105821a042ce8475076e11a49d882f103d60014283850b05a20cec19886ad02a613b44f2801d028d1ab6076879e8b3b040400182c10d0229a2160c59d08ea000c16081008b3b000c0808143825e4f02080c1010932050c3138003143e4bec0804143820212640a1458b8b161674202420da44218c48d941439376001431d833b041a275431e814308f6000ca6982cf0c3a04049e4854309e6592c47b422185260a344e9420d9376050c0a7814b000618f423d845904420834a6982cf0c3a0404096833b077a4f24002863b0a860a1c0ba84f309fa27cca2c964b069609f42e19383064a1f1c14989f90b5226a45cc86ac8f8f0a4c5278a35149a285c3e38a289397177c97f47c985260a344e5414382861f224e4c28d13911f2600293c9068e0c0a0a1c1010932050a312c2b9146e28640a9801d041a0244422827f01ea27ca0a1c9bb000604041de8005050e1f2415c86250c420cec9e4863b0c7a11ec22c80290a6244940a185c12942305c0a94143815215bc0a981df02863062298c53102a615bc04496108a63024451c853104f51f2600181010f920b3a50cca1910051166a698459059d305e4c6944300c224aa51bc219143301944e2856888b315942ee845893f3282430689f88d5b422c3168a19146e1ab45164c15942e11045114b4d84324d0a4e3c63d004656942cb83e12c6d22261438888938b1774ad249bb800604043e482c891ef275c149828d1352274a444d23906aa0d447ab47c98c7a12643e2d4d308f5040600180050201116630e83b72b4a24ac1b2925f0a81040631e938514d211d4343862729a60b3a002c003000a07ac8538003000a19f41b1400d89fe056a002c10106760cfc143800308b20ef433d84fb09e2003427f8153000a275424693c905260a344e989c70ff62712002c0050eeb189c034ca1f0add001619f86e90bc218f4005869906764f24002847b059e187415c82b700d2170439588a7215e16849184069a50e0dd42b794a7028e077c048806888b3000c22c87751302534c23a4775859e1c363138a688bcb0834928827e88b3040419d833f2792000c2a1828714d211d431383b7059e287c89c819d0ad205fc22c85dd230511664ea88890bc90036001800d0cfa07ac853836388ea0b061db94e481a303446cd41cd94d211d431394d32c890036001800d067e0cec0a681cd077a19ec374849b1aba000c16782c100e615ba160c63d0c4e11ec0018217052b0194a6082198572189c0548802842f15b4523807c839b002c0018a6908ea187c3138a1f059e150c1db819d0ad2252c2ee89d51112063e14987c882533a8c1ab8e628203000c006d1370592189c002c63d14d211ec33d94d280070a1c002818f039a000c4e8800d020217a47188d5701f2035c08587250e2626eca1082c711ed04066b08e3b01ae03e408587250e2650843e282171f420b1c82f400d831e000c09485e91dce00340a78005009a086422c81e302023052094c0031df20a540c780031c76073414389d101f2042c3928775001a03a40a78005009a0b04850870d08b2078ca398129076a42241b190728e1b0e5402081e308b30a7c8b642c1831e000c84c429580063be400282190019000e14a82c1001a00140e6818f02b20b1c609845909fe17a40ea8df91a2239bc06b821700050a5600684ff001a001414a82c1000a003409580e908ea) (ReplayFast.packedGroup 6 0x13242b8459d9b723feca429002899318f400582a103c2079c0ed825f049e188430e8627144a11eca248dff1a32132407c810b0e3e1c5c6c5935b02c62c322b8c9d11c2e3fec6dc8d3b200603e45d1948489933c0c78e8f291e6a132422c4531a90626cc6d8445982361162264c0cd01b2364a253d13707e313f438641cd811a01a4074814f02e60fc453484750c4e07321f8c06902e61a940748003056f13fc24b807d0433013474c41cd812e0ddca5a934a812f073403e408d80d203a40a7863d00f6019409886270432530423d4083806e046408687251a12035474b80831d1901a6046809702b60cfc15b815301220b3c034937b000614c474c436786ce035406e8d3286cf346c06c8f44859f019431e800b0542097c31086270572200c495847b06ce1704a1a42b7812e054c15b80fd011a01dc08742b780d2000c16784fb056e13bc1f842b780d2023404b82cf09f6054c039806500f6001431e82a103b6097c310861d0c4e0ae415b847b09de5124264845d094e09bc42744c9920e43d2253c62710890b3e04b808d000a000c2648dff1d320a540f385ea852b0a5425382ce89930234034800309e213240f382c6899301a4278857100d213c400184c9058f0b1c72b44c9812e01a427880050542093c2ce82951cc6129e06c80d319e10b3e69080cd1b350a5606a80dd019e33ca04bc097291602320cac4a70991025e0468295012e4d0c04485f5029a01cc032863d0016196c0ca82cf03ba06242c7859f0b2e082485f465b854a11ec0838a3c852b307c14a80031d320a5404685f5029a01a400184f1037918967368e5102ba362a14ac08d04be189c31e807300f60a5423d4623908237ba2fac07300ca04c410c891c8be7011401b8d051cd6399c72c94850236303a163cd7502c23a52046c08d02b60cc40a98069000a000c24b849b058e012c9bd807d01ca3a6424b849b009601f4072853182a64dec24c815b067e13c4374869902b6054c29886cb1d1114c6048804b066218f40059369028e11944b684bc858f126c24b8531058e03d403e804d1d32125c24d80f500fa026c2f2804d068e3a22166ce031aca058470a42c789360a8415480cb0bca4dec6ff85eb058e39b402b8119021a3be439287131dce0e9c1668d2b1b4a52147ce45eb9cda015c01b8119021a3ab477c872503ae3ccc1d38ee68bcb093c27890a7241e15c42cec59b1ade3414aa58e67023604343928713290a398a2cdc03702320434aa5871f0e4a1c5c2cd8d8119de36146c483ed03ae0e9c9ca459b808a30bc601816103ae02f477184431e6515c661b8df08a6f047c6fa453189f613bc87183f19e9236e40b09006811b01a48558069092e126c24f8ce9000602340a6924b09e20fc224fc04b01c201f21f8c113037b210471f419d9c0235940b18e1481374cd46ca8db0812f012c5a6408d859244dc15b819c80d300140018069270a18f434482ef05e2026c1988a6908d2043c32e91d7011a043c1a58e88811b0cc4534846927620a8487182a901ca1eec12785050196054c27681470696102c03f8df7011a3df45e3810d0e3e1ca438b87a1017a12546ce408d8232043438f87250e2e1c4c05e8cef1b0251b46c2406994d2189c034825f026201dc23a8003011a025c0de8152812f053404b408d800600140348a690c4e04c419f86e9011a054c12f833100ee11a4233861f08ea4ec4005810f028e14c428286e904be53542b894a0811b11d404688cb0112521c282408d94d2189c098814d04be0cc403b807308d24e1423a810f093e1414a4383fb183a02344b981dd2872177c923425f83c2079c1674131987a44da04dca690c4e11d404d815a80d304c403484750006142c29b815321c606f69078e98826301a400280030ace045c7fe8e1720123a641d4810d024e1ca4524940c812f142ca438089249501a6534846908ea4ec4002800300d20cfc19886e9026206f41f88153020a000c002847514d211a4034833f0dd204c40de83f102a60cc4233861f270a4ec431e800b021e051c04b859b0a0a03d4366825f28a20ddc2e0459b8dd218f4a6a872b0ae31b3c74443f1829a14dc28286d1021e0fc229bc3b30d5906f61988a6908d2187c9c293b10c7a002c15090e3055203942f0850500ea03ac36884e902a64a9c39581472b9a163c01381bd0509116608686ff0e4904c6034833f0dd20cc453484692762000c2b3845902a604c416e8127028e02442988e572a8e54e2298c6d11d1111662b3833f0dd229a42348003029a04c416e812708b24d0c24f8bfd1c7e057ca9c449f8da20b4222cc5670dd211d400183fb0a0a1b441f8c8cb05a3300471f406994d2189c23a815b00d2026e0e6809b00ea0ddc48e41cd80424d2a04dc4670a6e01f2034c15502b6022c53486272c8a44dc168847500f23044282400580060014034833b039a056c0ac812501361a041de867b0cde0b2489b81e50c4e15a41f888571d310fc619d8061138e2714153409b867607340ad863d14d211d49c28627076e287c89b928f013619f448b80ef138a4e320e6c33b0c7a02c405681cd0d020ef424f82c9226e0794313807d08f6008c9e941cd94d211d423393d280d3001400180690cfa07ac1788681039a1a945348469021e19747fe8e171876047439487a102ea125447c839b1fe10d8e32988aa839b)) (q (ReplayFast.packedGroup 6 0x37c068403b876a1264001803b0386126c17e801101d6395a008c1c3042e004201dc471076a11bc24c80030076126c27d86e31cae03ac12f86f91cc60314085c1e9042d0316075891d0472089c0aa808b00161a64a26808d1cd6168c14d83a70bbe031472c8df1141e042a01dc4fb08e20ed43718e570196002c34c800304be24741138239289a168c2ef8e6308921114563400f86e2129c01d87050e220fbca27800f2501129e388939288a3114468480331d1511662f48eaa88a30e7c1d38fe887e30d44712439586aa3a6a1b9c3571c250b461b4838a859f20141bc425f84be067215cc43106ca44d215bc049008e39f2022c047008a35ca14fc39f01ba0fa41b8839f07d24e5a0bcc43f1eda399c0bc8e6a84e3442c0c8426b839e075c79b4269887e100c7338d051cd6394c72f83ed0a322b32132c04f03b601f20bcce531caa397c0bc851907d2064439c837284bf002c34c814d046a0a849a183430bc20994986952d240908ce1198e2103a2382a119c1cf03ae383a118c1cf03ae39d210cc0371a0e35c473883ed008a114438041df887e0a542f98d6e835f5534aa440978da20c3caa48343039e075c1178c2f1b4500460e18011012d067611a82a119d20d0c2f081db04160d141424199876e10c4204410b819a04060228d6e819b00dca0940a38236046472c409f8d563a7204bcc09180d020616886d1037901fe2ae85570a9e2f92034c11f021a1c943898d11013e02046c0405b8096283202cc1c3038e0046027807c800b17843954003800a01a419d863d0202000c0d784a70012140427e938500b5000e08080690676084c001809714d211d40ef862708ce0564b228125032e01640088d091be6563c298859d06f21c94033871326ce0a92008c0690676025c53486272c8a065c02c8131020244dc00293850c7a004402dc68325c101660258515054900460808069000a025c23a81df14d2119c19d86270262591489b812b09f24e140ba8849054e093c119819702b20494234861f2762594c109863d0016016c0338395065e0a94395807f04d609bc2f086e90cba37dc02c80a3019a004404f40cd889203346c040a38146043439487a1092a344a02dc849086a093c109837928a201f447f83df2576051c21483450dd2197402c883b1bf5016602c805b014a004638887230e7a281c086810b023a004476a939b1cfd016e3f180a3021a1ca43d08cef092a016c6aa40a3823a344a02dc10d0e4a1ca43b987a1089a125420b8de280b3016c02c810d0e4a1ca438987a1092a066405180d91bb906666aa80d319e9025e0808069000604b424b84ff012e066410c817e83330cec0cc829f021e067204bc1010932125c0ba812d00d20cec264809712265154a288159004654ac19d863d279244dc0a3862725a258f204bc33b016208c404b410180d20cec0ad810103bf029c058833b14d211d423384690c6e0de40338a72820301a419d815502b60404025832f0936125c24f8199053e041487b9358820301a419d815b015a02c40aa800302024dec0ef809704623a620efc069033b0cec00184c91d31040624b849b00d20cec0ad80ad01620554001863d09e2040403e80232c7a189c85391368203132490782c6817f3d247ed83531fa5025e31e96450592189c097808d88f6014ca51807c80d302340348101009618f40058003012e29a423a93850c3e0ecc280817f144a0fc474c4097811a13f4034408d833a29a423484670c4e187c9c28475017e01a408080e30096001431e800b000605cc512808d04be01f4424839503be145489b934b0182030c31b8177049e102c17d865d1a1237cc2ce871f0e4a1ca438e87a104d2025c7fc8fed27363ea204bc773012e1132134c05901b212547f9425f8c7a002c534861f270a289431380030262077e0a58d091be61674392871303be38fca348e8f012f0fb4749408d833a29a4313847500d20404071814f268602341bb8096833b01a408080e3009604b40ce849700f9067605f8101009601a4001808d09fe13cc69d819d0a2a0564098892b05720ad42358146833b000c00280bf1c2e01a40a589d101f2042c39287130339077e06c8e8e833b3feca359002817f01a408080e302da001431e82a1055209a4138808d0992078412f81e7067e187431382cf0a7629a423d931f017e450427f8d19033a077c6ff41cd839a42641ce907c83bf3be47568edd08b239da0e6c3a7073242220cec0d9130d040603481010d4a06740e6893107660ee423a41cd8a02077a0cec06902021a940e68003056e05642b881251a1237cc2ce87250e2635d40ce8e8e8ae3073415b815900d204043528003001a049474c4531819a03646d842b780d2040435281cd0c7a002c001814b02e605d415b8a69270a187c5128df30b3a1c943898d090ae236346d88db307da14c22b8c5711d1d1676086811d1d2115c63928713033b5214749410180d206741f8863d0016000c28084fd14d24e1430f810087e30fc412f419d839a01a4001819d0262187431382b514d20034279964b06963f8c264c1e103ce0b220cec1cd00d2001431e800b0006052c2648a6908ea4e1430f862708ce097c5128d09033a274470b80f902161c94389859c833b097c684807b09f2067471f80f902161c943898c310a611326034814b039a001400184ff09e6) (ReplayFast.packedGroup 6 0xa542cd8c368067005423784970022003415f815300160004399916509321b8c27d849b0d32000c1a18237044a00cc1ef961d028e03dc3a084fb052a084c0c2856507fe441c15b805d00b201fc765405d8aca067476540598e0e445467f40158022054c00680010e66459424c856509f6005409e833506260c440a082a10bc2218414f803babf21ae40c489070865005624c80010e66005423784970022003415f81530aca1b8c27d8003068608dc11280332c3a55840a380f70d72040401d82951be23de40ce81868077077c6f8403380161a64a2682cf01a2168a007c3ef001d000636586e3092e13ec0088499000600340058153061e0d0c1098001012e061410c80590ade1594a53913b00e6070c019805d007649cc87b810501ee08ec0848e8f0e4a0d5c389902d203e35041f792e880bb0614109806924e6102c87b810501ee017405283571c36085467e40a59c22085467d405d82121c94389805d06ae03d41cf8447014a34fa07ac707008e39e202ec7130ee61bcc052844d073e34c2019c30f092e1a642378471057e00cc9b4810480b308640c28153061e125c24d80590446020c0e1805d038e08cc027807d01ea024413b80c9081643dc08280f702121c943b9844d052e1bca111ce8f06ae3a8a041c18508a20d5c22c405982a60c3c0058699000611bc23882bf26d20dcc8b2810501ea00ec02c8083059a17a46fe40838432020c146859a8433036c1b340978426054c24b8097012202042b794a7227601cc0e1927321ee4d040a3843101ee06347318df101460424392871304320e7c22380a51a3d086638380471ca906361b380df01ae348204bc497053e1594a53913b00d344741a34033a43e55ec21840018dc6000c008800d02a60c3c1a1821300161b3c24b84fb09321a646308237044a0a542d194bd053e0fc40c6927f06d20e2c205954b012e01a40198c2f1bd2374c0008cf680d30a540348df8806706141d38007184a359c0198cec831b0614a5e8c61052a0c3c1a1821302f242940c68ee5044630bcaa58097000e35a20c6c185052a01fc0ce954b186e01a4003c18d000e03320c6c21929b21c9c0c643ff89f60a5414d85e487e30c3c36586cf07e10a7e14f8df087e31a642378471057e1caa01cc037007200d467c4395805255721b9d57d223e444a184c435075e05e215fd3bf097909ae1358e88853f077c731426b9d9617a4761423b86e63872111c3990b0106762aa855b0a9a2f92081c6172409022601581468077398c6c081611dc500562b2826b00fe3d52008c4f10932000c17a803b0932004405880af002a053438c94cf093613ec24b808926b2127ca1c81c318c247248f68103029a000c1ff81bd229e06720dec29313d906760a68e5a811305340d780888253043470883f11c3502260a680b107be000caa58e671cb637c4051810d0e521da4266914f23da0a842534015802a004400186e302aa02c41a18fe1284d00560018bfd0dc606f40ce81ae802300ec00884fb0936125c24f81c3011200540a6871926b250e4630810381c2061408183570729040e749829f1d15005604484fb002a39240af8ee281c304a4747401580224d0c0449359057e00ec34c8015111e040a00ac04b047609041168015030a10b428c83571bea390474f8ea104463a9a044c2bf011205340704089857e004424c84fb01124d62070ce571cb20d4472d4089892e4d0c070808900961a640aa8309047608b400a842d294e020215fc0112686125c24d849f0536509a008c497057e05340d782bf029a0044aa58e5b094f0d4472b43ff9e823cfc8a7953c86e305846b642bf802206f45fe41798bbe10e421a83d3071d004600182bf02f2004211ac419204905e611a81ae802303ac24c800300760afc24d826509f652fc0088e6306e245d40f4817886e30044132829b042e05e215fd55901161b8c0ce81af17f900ee278803a8137036c04d403b8932000c17a803b250e0dc41fd80af08e211bc00182bf0e6645941ff8a31029a06ba1ffd42526b106f625381bc86e313c401d83fb015e02c4238846f0932000c94386e3057e1ccc8b28565284a4d641b88e5b07fe14568a7934487ff47b4150808086e3000c0ce8080857f0ffc058800b0d321b3c36583712a5a18a40aa83150e55061e0518706818b031404d40818e6e395a01dc471076a11bc24c80030076126c2788081014e0afc0c381550a2a002c37c822704720de4a26802d226252dcaa6954a8a2b0bd428a418789e20afc24c846f076a11c401d80810d32053451894b7030d146671f815f1d290afe24c846f076a11c401d84f10102002c34c80030d9e1b2c314851902aa4da418b9399057d14661da8699030d040e754815f1c810206371800305ea040c04089390a2b3a241ab900a81034d0c001814d033a552c1ab80808207000c00586990d960dc4314815502060c5c0458147277e42ba253c3572a95061608c8536807711c42378499000600ec27d84f1030a129c72e800b08e211bc34c86cb0c5214540aa831713e914561da8335059d129e01d84fb0e6d061e0058241045a51342d141858dc60a1c005869900064d0c39b84a70b6619642ec91130e660dc40aa831726d20afc0c2818704fe27548a78e5a894f4d0c059808b17f90dc6371834304bf1a64365830b0c510346363936a818b))) (q (q (ReplayFast.packedGroup 6 0x422e80730006457414f411b8402027a072c2232c7903460008007007e1422044d37b02a500fe27e8001000e49f40448159007e0344a2b8c610611034624c8003007e0004003927d092e02240ac937b238213f40bc8159291e04b437c817504ca3b9c1ee80d123a622440bf829b13be416411e8d4a81a33b9c1ee82a1054e084c0f0811b047a346201fc08902b24dec0018001238213f4003927d007e46e42ef83090e324fec8b291d30866061c74c8ebd229e06f201fc001000e49f40bc8089093213f4001815926f6523c134805d26fe090c5b2803f01a1022624c84fd0002001c93e80030112125c8fa812f04aa0d049e2858716520a8438c86dd04da45941848ee707ba039477c412f825a022424b8001000e49f424c91f50006052c27e831300660c240bc931f1dce0f7477c927d01c9022600384990296000c27e800124fa04bc12a86390aca161c2c68b290dae186c38c805305ea45941bc8433005205d40618088825f001c24c800124fa159409741299d3204a477341ed868e1b72097c4fd0002001c93e812f2372177c307861b0e32014c8b2944d086504be24c8003001613f4000800724fa1a640bc82cf23a6499c2f0964b06862ca417a860f0c360804029923102fe05d4134827723be04bc0f642ed81ae14c2167d31d0002001c93e817909fa000c98f8269857e0c4411ecee707ba0fb4563408986223a6406b81cd05a2274407c80571dce02240e98b9e8437266c89b41a38002001c284411b958e112422390391f3a38dc7e3811b11bd04a61ee87c8821716a4a4c9678815f13f49c1409b81de0a9c150814b26f9026620c8dde8117210472840458a32395a00dc21b07d63e62008c3ed07d2347a003c011000e13a49ac400780020b3c24c8099077a13cc008937b01160f7c2b2814d016202bc00184e909de126c11e821713e609a40d1936d03860e2c1b0810b0136001c706804516ca0bb400d812885db1c94a408ed08117126404c83bd297a126400082cf09e6004404582ed01660534aa080be85db126404c83bd09e60b3c0088001029a02b424d821703d602fa10cc2f5017d026600082cf0022101424d814d09de13cc24c937b0006423c37c82ec802313bc167801109e600040ad840309ce1014369830f24c211c4001859925760d0a008c499059e10b427384e9072a5174008809904d208640258091054a18e4b1e4269877a529a10cc2cf26f6126427784e709d213cc216809900020e54a2e863b02b60d0400881a10d3e126c24b8379211e1be401d8ead1dce3be476881d704d23bca04cc4e9059e10b4273839528ba12642778001080a1b5427484e7072a0264279815b26f61a6424b800300160d0c10c94a7211d10b627982cf02b60c3c202c001059e4dec7664183830606e21ffc11b1d590fc61e594b086e70dcc0aa41098c3204221f7c5bf04910e7e2f4906886e7054c058834286db16fc1018246818b161cb19409b813603121b4cda7082a3e9a1b3c26d23390bb67568e6d06a659ba05fc889017d09a61348ead023e0bb2189c2a1262a0d0a188cd3b1ac217a46ab42d185a2385a176c0dd29020fa43d884cc85a338ec2f48e30859f13cc27480011652054c9ac8624859b05746e842bfa126400c2f490a0856f397c722815d1af90976146825c853f3a6473683571d590a5e2b1807c850b0f2c2dd840484d730bc6c44267811602ca12fd05b1e3e058c6e4423da43e49fa11dc75b05d908ce49591368463099c153422baaca0d1a111c46b0729086611b921083bf459438c419d879653d202cc0591ec5066e232846b250e58da0c6c3eb208d061e2c68ffe830b161cb014007830a001a0bcc3af072104be114823c821354b438c41018d3255f4ae682d10a6903d633485f70cd5039603f8ade81c307a4a8840d1ab2e2772052c5c71751000627f800081475154619409f8bc209fa04bc29313d60b8c4ec409585260a344e1408988b201a2041c23f045502062c6959280ff59242a98afa80d33f3c78481631b59016602c901480032ca4000405b9b6e401200ac55315a100365af952f17cd000600184990002003409781e305f90036278800c8023009c044400d802a000424c805b0e66017400884fb001a1c6436f85e104d608bc150405d877a47da02dc0150002004424c84fb092e1b8c0068d5d0006054c1878343045e016c04082d3038e020c07040158022000424c94d30006056c02e80150022054c0ad800b08e211bc000869900061b2c12f936b26d2514a02ec00b0d321dc411781e101ca500c0cd82a1255608242f0936b0d960a1202dc21903190006278800080b30d4c820403b8092115a003c0a31be10006001849905ea001c24c80010e66159400ac4fb04d5001e00087330dc6125c27d849b0022000c00a8059000e04f40a0805b29560a840bc8335040a4c141c893ff003255ac430862706d9001e24c801109f6000400a803b00d2084c39985650e32061436f94390bc2467414a809f1bee552c6c0823100ba001a034c00300221b8c1a1800c80b31ccc0ab8059068600cc518405b8e324b9202cc7cf1fc20a8201dc01509320004399856509f6004400182691ec500ce072805b053603040638029012a0e3c5a7401589320004399856509f600448b2800d02a60054019813d066a0c4c18881410542093c2f088610076) (ReplayFast.packedGroup 6 0x4f442f8809d077e593a13fc3c50a31076e0ed81e92af90826104827e8bd74c3c491400d801a54c22b1c1b50ac6549a2f4c64510f109760fd825c8bcb18b433145b3824e4e822d0c6411659166631685988a3359dcb2f85188b3b44ac1c84599855a16622cdc5dd036e15022ccc7d10ea6588a2c0c133261915c630e86868a9f1eac40593088a9b150c09b45498b56152229bd2210d4e16dc0b4443b8a9610ea29ac43f058114c60d280b504f514666f291d8888f111c60644bd8b4257ca25dc61d0d0908e611c8fe2894f29bc8b28c34888f111c80783571fb1127e0e481d31f59122691991bc88e34b6c1ca8232862b08046d541078ef20c5410881070061116623a83b30895115e131834c88a351dc014947a888f0d541a98fce885b1d2c792426184c23f8a212c8150f66205c3df8553114a189cb1644058b5e18c4b3d43fd824639621fdc11f1d490fd630d847287d716fc0c383e1080e081c1018a3c87d319d4336862887c711942c4439d873a41d2042c087010a1ef20c4c18908110f7630a90e884ff06dc13f43db82e2450a1ebc5c72c1212da1e9c5a90b8e4d3a1dcc5b7269d0ed630a861b0d050e7e1018030872f18d496e438ba61e42721b8c3c523c6587a1b3c7ab096d0d8607f8b770c1a2cfa076c0ed09750c4e76e8ef90a4a3a12188c2e315410c0e025805108690bb6483843885a3433c579426f8b4e4f7a131c26304de168a11ece67047a3bba167c1631b310b16162945285933984723815d1afd0a7e14f8bfd06e2393215fd13906760b4a041ce6d01063bda10ac0d904290ade2e388e884cb0e6413242319af2396a0edc1db04610a7e099884085071a4cae1420d8b5e083213cc4d92c2d09d62d583e284d70ca4302426981aa1bd2132c0d904f108f60b08d8484730e7c831418983ca0622113c3031fc502062df8081080d086e76c8ef50a4a3a0210cd265068507b6aca91df0981077ea2c90f7291d073606c87e4838f561c28e41bd80a200c4152836508f5068e505860d13f5064e5d9819309ae134c5ca4193973a13745dc4137995646042d84011906e0044509412fa09e40bc1a98f7682530a3414989cc82330a7414d807c8213192c35e8d9f091103ae18b834a81a30fa41f68d4c815f4e9c2f8409b8b4e16b40b440999cce3bbc0af8e4a8117039c8e4405d9cda39440af8ef6807f1ad435b860f132100ce04c9076800f2ca401f805d01d60004003927d0066022c09491b8806700fc02e80eb00660004003927d0d3203448dc85df0c1e186c30c8509077202bc11c8227013502be9a190b30165026e2d183d32c79022e01f805d0066000400381190a120fd41fe80b10542499c1318282810705846c5405d807e001c000805d015e46e409b80af000e00048dc86190c3a177ca2b805d007e1264019809b0d32022c212812f2686020c12096450431022e0038001007e00cc16381090002001c019808a815f01741dc8001000e00fc24c8033013649f40bc935908ba0b1c1ef856507f6022473681d501b602ba094c129026f0fec38c412983be509208cc001000e00fc019809b00ba0ee422e40af815e04260a695511cd902be311884117fa0adc08c83971c8d01760d18033807e001c0008699006602c402e82a123a6499c2f082630212592a02ec03f025a13f40a4814f0002001c02e812926b20004003927d26fe274416e8001000e362c0b18a1080bb00cc01f84fd02920004003927d09321594057927d2372077c4134033807e03a40038001006601740f382a724de4b82094d1b9238a187410d82f480bb0004003927d00664dfc27e908e806713f4000800700ba04a493e803328ad04a60008007007e017493e8179037a053c0a494bf09fa4704a2c80e505923bcc5708ac7098e2b5a072c3dd16e62c3202ec001000e49f402e91b903be00fc0a78007000201748dc861d0c3603a40968149020e183c27e927d06124d0ca2b80e504ea177c9188433120e4dd40c9808c81f30d4481f405d807e053c074812d029213f424c81c726b20004003927d02f21a6405783bd00ba04dc4f980f90bc2027c2c78201131903e6094824503d902be01f93590002001c93e817905a23b9c4e880f91d3202bc2f481d3207d071e01f93590002001c93e817923a61de40e0856513a20b440e380f9015f00dc01d81cd07fe3b9c05784490e0d02be1ee8a9901a6037c6dc409b81da142201fcb29007e00040039261250e02bc04d8509092e126c766845b02a6056c001830f0686028c14d8346815f000424c809b0006099204dc001000e49f401f84fd015e1b5c36e8403271e183c30e8619076a4594b2e927104d208f4001809b23a63b9c1ee826b05360d0c4ef8ebc84d722440bf409b868e0a8494485bf013509a601f84990002001c93e856509fa100c057916524e21b5c307965d0c320f7c34c82bf02ea000c134931d291e477c8e995e702b109a618882ed039a3b9c1ee844d0f121c3ca428d8a84cb0bd414f40e58bbe13f418480e3018200a41eb8abc811309ac735403f807e000400380e5011108f6630826d238e0d1ca1e931880670c2413682a126ee4c3c01941bd86ce499c8ce4089811200fc068c001000e142424b9290811300fc044803f0002001c07280d0825f0f6c85f40e5a372186c307945702b6054c18780e481a3126406883b9007e)) (q (ReplayFast.packedGroup 6 0x4ba008c09d00060b4437184ff09e213ec24d849902122b1414980030c724b3419c94cf0d7e57ac56a801115c611043ad8ff70df204ba008c58d0b0e23d421993430862055c00886f318c21be492480591962034400d818c8213000c16884f109f61264246828506f60c1c19c94cf0d7e57ac2c3858d021210cc200881529b6581c39a8b2688031ecc32585c703f24f9c5788ad9159a59ac9064307850a0dec04e800305a213c424c848d060e04244138ac1156a15ac55d43078932027400182d10dc60c1c87b8ac111ee2aea183c003156e2ad430a8ab2850b027400182d109e213ec31c849709321234142928728b249a40a28c39156e2ad455984dd088241e2142c5c70006042410f8af529962bc210fc64b241a134c23091ae8213000c575800329962b9a04ec00305a21b8c31c92cd09321234183809d0b8e0a1419385ad052607d41fb8275225a4f449ab80350e861f64043835906ba087c2af85f1039e035408f80a10e221c5460293790f1e56c420783c502122562142c9eb034718344ec409d85fe0b443718639259a12640d184990c720b4427d86e30802000c966848d08fa11bc04e87f916062bbc32293e6813b11f423791fb03ea0a4c19387452a32027414288e9166911f60fa8293064e1d8c3a29519013a0a143598b1488df47ec5a144018c724b3435a846f000611f40fa83270d2a2c54359883b0b7610042878553077e2b8c2e4967c8d6b18e4966800308fa2c54149800312de0dbc41d95bf0f711ace4748b0288fb0bfc0d1430780060b4437184f10c724b3424c90af28b257ac1df8133064a11f44f781f505260c9418390f30ed63fbc1ac447d8b8e15e44d0847c8bd313842718a1a88fb29f44ec42d18c724b3424c848d24c218ec35a86b3064a0ce42c685a505a2119485790f728ca1fdc267813312de0dbc476891708fa244c2f4829303ea4b2c0fc957715a917a62468a4f0bd228b248bcabb158a244e99581f891db2afc5888acf13d2473456e42d18c721acc35a8339064a18ec93092cd09320b42474c48d11d111f647c816885a311f416888ed02d22aec47ccacd04ea2c0a47bcab315722b144d78ab691db12340fc94cb11d32b544f78aef0c8a23a2168cabf05a22c4223ec00701fe11f447681b288fb2f4c5b38169178204ec26a81f508c211f41e18b8691db001c287862f15d22bcc1b18abe91d71c8c0d948e98aa60a4c9f388e90ff215f49fa48e9a7ce541c3fc48df8b0e1ac4b30964491b70cb495c8293239d1a0634091bb151e154c5484681951a1a0454547b79d0604fc3db839f840e0e7a1fcc3f907e6168a3b9c7731197136c2708bb6916b1954b25475b97321d6c26d8b989157135426c8b24911f0cb44f1487989aa2d62430c329157d0f361e695a08c53267c4e4862890a72da41718b1a909f1e9c32a93ca8cc73ac43318eb8908b2a1c1468bd890832eb41468a7a9077183459a442d89c210b23adc4e30eb520de0458082900b0d4c34346ed82764402005c00b0dd9200e00595c8845b002c11645b3801616ca22bc00b08ad0fa600583e881db002c07642c580160b123f7c00b27410ae600582b8800b002c00247e58016252a3f1c00b11b51cae005872a8fa3002ca5047c98016578a3e3c00b2bc11f16005958c8f7b002c45a47bb80164da23cfc00b22691e5e00592ea8f23002c9b7477f801642fa3bec00b0fdd168e00585a284f30e1413c406d865201b2176c5df05d91dd6089802500e2030a3b8cbf9070a2f3235ec6bd06451cde39b87708ee72f6c26a8bca8c9f182c327455188c21f5a174c64305d21544332477197a213545f0475b89c22e3a3a5c63115991d0632282e325520b62393c4db0e2d17d62fa86430e4d01b603688ec8e7b17642a446378c6e53ba39cc7b52b111cde26d962a8e4f1714b064089aa9602243308ee91cca05846c1472385c603fa131cec90e46390a11bc00b046e098a216c4e317290b3e2168727059e3bf2393c15f02c23642216c42d1ec915c630b857083b701cc0ed43d789a60f5a2ced0a50b391c4e03d87128e47057c72e439788ce0e5a38fc32921951c662e5915687ef0c9c4ca408f811e0fda104c5dd0411158e2ee85628e2f131c7ef91cb0bee0f0c30192c7095d006e1f6801a8e2701944cc470d89a21e5a327c64f275d1c1e1e38bd28e0b151c45246ff8bc625720d1c1a3149d1bd615284768ddb1a6c891449f893e302a363c19f04851af68b98a308d73390472c815d1aed0ff693083fc8d6f0e9c1d2885287fb18e436243fb87fa0fec73243f58c1e0fd2355c24328120922335c00b0cd50fde1fb954e8483190432686aa8247048c743422d845a09042d14221844203fa356ca83051a2f5206fc0df0ce91aae3248b38806700cc20984171bad0ff609083fc852f0a5ca9346878c9a46248d442978ac20a5a2ded0e50b791a062a58553151119d61d282f88ce3025452f45bd840a16f40c281870b4519be55182e315d519b6a0780fe86230c4456f452780e6149a037c5bf00dd19aea9684748cd34a5c0b4466389023ad20e3c5a7038d0f5e23083d68cb708849dc818e8c53267c50a46238512289a30fc54b05c655142fe877c8c332a941718af48b43192c2d042598ba2096230ad66b0e6918162ee95ae8b4319342d042818bba0a0213fc4d704fd17d63c895988be7) (q (ReplayFast.packedGroup 6 0xf7619e8af5029a2b0438f813328b10d9e19e8af5019a139c237846b24fa2bac1c98adf152a2c1a19ec14d06ce2b020d7c329219d05360fc80cd2bba2c4c0d7833513d6053458a833d15ea14b45758adf230a205c3da93a515a259a407f433d83f20334aee8b13029a2c540d783250f9a1ee440941af91721bdc57a81f9019a5774589814d162a136c3ba88131fbe435c56886b513d60cb43d2414d819a22e4347814d15ea2504273814513d6130493e91d30b6e0efc5568b07231e29820a6c0cd029a10845308aad035e1de457584d50ca60cf42748adf01761c341bd8385299a2c1a19ecaad14c2033493e8b070382121a0d7c13315d6466c066814d08c213542108a6111720bd419e89eb0d6a2b441e192190fae1eb405a80bb0e622b7c0b284e9035d0cf619681f105123ae4223880e829b0cd44f580cd029a4c545308289066f0a84065414d864a03340fc814d061e14345758b0705162b44ab08adf0b3a0e14830428ba432131c2a740cd917203344f583dd15821ad4568833705161e3a19bc0cd13d6594c5898b1501fe03344f5833715ea1d940008ad1237e03344f583dd15820cf4206d1ef25110cf619b8af502660a3c57f40cd819a03fa145c33715ea136c7ef8774819b03341458213067a1b8c589832d05261f5440091e1081a0a847eb440d87ba2b0419b8af52a6e2bac09984b0867b03340fc86bf0dd103361ee8ac106721ba41458001064a2c4c149833d02da0334145832507ba2b0419c8b13264a20048f0833715ea2b4490c8aea867b473c992428b852610343718b13065a0cdc57a84c715a21f4c000835d02da033614580cd15bd0a2e27495c0819b1b8c589832d07ba2b0419b8af503f222e41e284d9019a1f6c3ec90ef21ae1d1cb3c828b0bf6298425b85e1067a1602066c5c905261b8c589832d0b5a1f4c1ae817102da0d6408f8001116622dc3a494750be20e9c21f82af019a14143688e2a8fa71db43dcd0d70f4b488457f440d8dd20f742068ac08bdf1d8c40b933687bb17bc589833715ea0f743d28ad087bb17bc58986e3162a0f7407f478faca62c4a2f7c33715ea0d9e09d80ff0b5201b42638ad10eca27ac3618afe86830f141b3433786822c4c3c787b915a216d4a2c8133028a2b042f78329066e1f4a3dcd2870f1f139c374834191721ff456080ff0fee2c541a08ad107bb09d4b2989ea86831aec37487b90f4a27ac57a878f06820f723f7c49b08e91f3626d87748f731aec0fc88b901fe1ba42f987a515821ff457a47a58eca27ac0fc86e301fe2c542f990a9158117ce2e385ad052607d4896832707ee1f642f94765aca62c4c9a08adf078a22e435a8ac101fe13641b3c32902760a1440088112cf21d942fd83668f1f0f3cadd926a8eeb1f04556474da99e0de23a4c1d303ae17b23a1cab509862aca166cf67059a3c9a392c28901951c567a18daf02ba3c32227c2e31421064e2e38193232510ae24687fa862b0f0c1eb4277809a362a111c2a70195011e0238c62820b090c0c2831481fb2b942708af88197032c98f8e9881973d2474c8b290196401c0b0815f1b723c447f180fd250a05b405f830f020a088c857926908ea4a1c7e291de81ef3ccc392844e81970454594802501ee03f4788815d1b723f8c0658715085610bc7fd8ff100924fbc0898e171ffa01c40608277093e50fa38ac0fd1e2205743ba8db88197032c06e80c308563fea388cb0115e2131c5664235846a370c8178415204d08d611a8dbd082636fa11ac41704691be64158d8684cb40bc6a18dc304ca409a379cead06a63af235ac335040a1f348ee81e101621ad40b9817f126a1bc61bb84028d6b0cd48e146b3857a04f4944465f829647b230ac00301fd15ae4a6896725fa25fa262c5e10db1121e0d58fc888fb0b5c32f848688df177c26284b91205111e84d83c50f4a1d22207c4e9000e141a200d22b0fdd0f96194967910122004406914b21e61dbc99742eb905a0bac1ad4307984e045216dc34f0f9d0b4620f878525e90abe22284432285064e13a8192850b43cc09d89970e9909a6318967884af43a40b4421f8276095cb11418d8bc21bba097c2930006277200ad65301a2192c0c68cab102e1ed409783390006277456683e5002a157a0c6c12f01a22b3c5c3850f0c9624bc3fe8b8309a60ce436088150d2211841f280ff0c5e1fa4155881321de1d5449486bb0f0244f419985a50266229416d84b70a8e15641e48b23069e0b8c15782b1049e1bc416c412f821204bc068864b031a4dcc10f84e10d81087e50a8813219a47ec591418d8212000c097c0d10c962b3c65588170f6a06340688acf0c9632ac40d876f1026433440b87b50e8a222c09781938b8e16b419381f507ee0a4c965887306b217c41ae81cf074e047c134418d8abe04beb2989dc82132acc0018b4881a32b240018b7e813b152c97e4059900259e200dc46109aa1d32008c499002203fc16886e3091a006c1b08b3f136a2f2c3fe8bed17b618bc95b87f10f1a231200dc499002203fc16886e309fe13c400d8339067e2afc3068aaa803718e496694cf2bd6232c49c891d2a82111a008c2d10dc613fc27884fb0c724b3424c848d0006027400889db0672533c35f95eb13de16342c381690b8e006c219837b299628d410f8a2880370ce417a801b0bd24caa00dc193182a) (ReplayFast.packedGroup 6 0x1cec2668ef084a70144027804b050e1bfc258825310e2594c41144b1809601346c442c9842e048c10d920304b7133c37d881309f2007c00e802100461b9c12d89b106fa12cc258897b12c60e141648133028a1c7c48544b18df62054357864912c611841c2848a86fb435c87784cf09ca25ec4b19255125e4d044c7837d1085096e12d84378006230212dc5a9099e1bec40b87b50b9a10dc2f684b12b12000c143804f0096096c260888d260e165495d44b1850e0144027804b0006224437f825a886f151400188a88437086c3728419936a0da600188c88437085c091821b06d2270408188c886d3148c37184e909ce26e44d8854b11dd086e091821723ca1b4427484e7043615ac8dd89928437019429180670ada007c00e80210046086c259897b12c64bf48dd898e8437152c0268eca8247048c10b84cf06d21b94373841904360144027852f0cae150429f85db0a8625244a88859177a4604991441980a2013c4aa89a50bb649ea1b4c123042e0144027806500ce106452383690b0225521b4c21700a2013c2588437129a176c1b4853c886f0144027801f003a0084011806500ce10dc2c084b2886f0144025855f086e2544ac588908abf133cb0588170f6a167448f85ab0abe154c4a1455f809e012c2d8855f2a520a1c418911d10b11676028804f00ca019c2c0c5db0af3102429e44b1948e479220cc05100962514274883f083247944d14419a6e222b21b4c06500ce15ba157d12d0fb2157a12dcbbd10a1048e10b84f102461b94373840b06d2014402780031132230446488ad0e6a14bc32b881710a214fc3da85431779048e243825b02460aba209c02300ce470c225436991624ec427642af8dd2040c458412384b6104c4de8735102e1ed410b84f10832000c09196530dd1048e40f806300c20144027804300960134032884b05fa0aa4149855f02463a3c1b481cb055d1066028804b009a3b7c6c184151da9104e10b825b09e2104c23291bd0dd1104e2678413082f000c450441380061914030804b009a019423086e92ca60aa44648735102a1abc24584c11d1e10546ba425b948e086a10bc25b148e085c10dc99d000622b210bc04b00a210d412d857900c6018403280670dca085c028804f0096013410d84170832104c6c0441780a2012c0268ed3082e35fa12dc25b090f2264001896284b7096c2c080510096013426886f884b712c412d89c1130a51642f78145093220e212dc58104b626244ad804b00a2013426e86f884b7160412d8801216a4b644b884df090d096ea2c81450bde096c24c92870b3a24dc85d89bc8b3b51642f78051009610d41d6859c8bdf4a1c01180670895167609981450e3e096a2c0c04b00a210d42bcc9490a9f000c448452f8cae2712081d6530042008c033833f0e9a040c9a544c190520a4c45844b18dce1b8c008804b00a210d425883ad12aa137c4b844b180a20134025843509621be449d44b18962012c0288435003e00740108023009a1be425944b18096014421a848712aa2534258833f112112c6028804d0cc621ac4a1448780a2012c02686f885930144025804d0591088e0308065049e0a34111445b800e195437092f2806700cc5b743cf81760f3a22bc2a113ae032a210c2e3019910763118a7e87d30f2c95d83f90339076e0ed82a6870f18bc1b3c00316010676058819c860b088419b42d189ce130425f85950c364f5a115c4e7070e139c11586ef27ae186c17a84bf2a7a09768cd8eac84571b940668ac309ce42bc2ca945902664a1c87b86e5020a4634a9e822b0cb20c143b187610f6a1d545878ae115a62abc2d595890c8e4462115cb0f15c22b4c5578b090b562cac2a587390ec5041687b81f9020a2c3c003825d09ce08ac5b685070a0605d44b992b0845707e45708aed09be097456983c1161e11044608105057600ac27386e5162610748578b090cb208ac399425d83f2230428a832505a20d9c12e43dda6ca0fa2115c1c502fa447c11541f983f204161a5810483f30ca41ee894703f2294c20fc5e1156e59fc55a888509be0aec27386ef00562b0417a8a9d022a0b8c75443dd8652221428a832505a107e61948ab72cfe2ad40fc80bb09be0f3e501878707010b46168820305750b463e382d0870317241e08441083d0b4605892d108b60f8496f93fc8503138c2e980bb05a1041612e8329020a43dc55a410584ba0ca4848810514a6145420592d9102e07e43da85a9051a572c47e8742820b0ca428a8325040243dc0828ab50ba64b640fc88170b521ed41c08281156d0e06968875f2bad0a061948ab5128e1d0c22088fb050e0a0405b425d84ba0cf4b1a851504020c9420585d309c604140fc9323102e1ed4576838115a64b4489095d7087e2c2414393530aea17c21c0c441098623ec143828116110976561833d14c609745709595026641fc557425d94c60cf456180bb15da07e439a914904b90d9e1a6869b079e16fc22b95d6820b4d64082829d24ea477ca32433da1222c5a0fec8c1065222120fcc861161d05360bc93870d0503360668135162607e412a4135867a2bd40a68ac1116622dc1948367162a4d442bc84210e3e17bc1ee8133026a1e143da84e515d62b7c8c2864b102a206c357876f143a3a0c56885b525ee07f407f84412c7e130c29781d5070222ba210c4e115d5))))) (q (q (q (ReplayFast.packedGroup 6 0x84028803f00d6012c02688cc8097012c43e406b91c2012c48540518c72008c0338339292e1d3451d404d807e004c21f85c729b6205c3da80cd26361bf4417833904ad012e25580cc8043004437380b2803f16ec2f9401d8026027c00e80a300d6007c01f80b900961384010404b80a2012ca54804d007e1aec76488a1028a1f141a640b980260184033845d250e2282051c06100ce10f42dd845c80d7004c03080672b1602e49b84021807e0eb421e93711131007e00e809f002604cc01f801f08a610f400a9371078600fc44c83d71161007e252801d00c601840328067003e0ce4051401f80ce004c03094cf08b90076243806b026600fc009810b028a0074229801f130a26c418a8932803f007c20b897a803f131c069892e803b042c0a2809f026600fc35d801f003a0084011875b021a153c259410d807e1cd440b87b5021a00fc2e98013087e15d41e283c1124a25ecae585f10526228442f8287106a0cc410583e0821b00fc39a881321de004c21f80630096013403293f726a60a044ba885f0a5e236417d897f291a0b8caa4410b8216027c01f83ad0d760d2c0268ec8821743dc031806100ca019c05140f5a1de4fda04fc09f028a004c27a803f0d760134021409f802613d40318061009a019403380a31d9a0c3c026801309ea13dc75e84ef00c2019473683551d32104c154408985f602fa035c06b0026013427a8ef280d7012c026823d007e004c280806b213e136c1d690f712b501ae02684e11ddd013e32587de807f106401f801309ea0184028804b00ce013c1ea928708b9013e01f804f002613d4280801f003a012c0268147053d013e523803f0026019403386e509ea140427d856d009e019403182fb00960134044806a809f00fc03286e500c60bec9e4403f80c2013c0328419148e00fc04f80f5054e042c198811b021a26c44ce88e110d2210c0d5832d05123e9208dc09f02160cc4030806501ea0a9c009806300ce4774a76845d09d2005c21e82fb23aa02fa086c06100ca0a9c10b410b813e03d4458822310a103d61a281a6813f00fc04f80f5118200fc04f80f5116200fc04f80f50686004c21f822300ca018c179810b10a2013c025811a8217001c1928a47050e22b42e2843b021618ac318897d132503d619d806100ca0aa407a89b10436213207ac06100ca0aa4523804f0096000c4ce88e11216210c2db81f523f61d8c2b9914b101a0964231886901fe178413d80170dde0434141897a813f027c01f80f5000626c204fc0f50006242c194809e81eb00fc0fe809f809a3af201fd4c500c2019415480f500a2013c02584e928ae52a401f809f24ad03d6009806100ce498422e40b9887a1172059c051009e008c03280672cae0ff42c384090769010e1a58ecc8027004c02180b906d2004c02180b9024602cc069c003111902ce0098043024602cc05c80d3060603d42678717082d034e00980430172000c0698890816702cc05c94c5086d02ce05c8061003a008c0328067055202cc065812f06f22e2a091c013008602e403080650246094c15480cb0526498442642538026048ca62934101a62542091c013008602e4111804b00a2048c43a83f101a6255210dc2930195048e00980430172048c028804b04a6086c20584ed01c9094e010934101620e349c793230006204c9a690d7064a09a4454421b80c2014402580650552032c411829307e220c2091c06100ca4b4407a82a901960a4c069883081eb139418140b9817226c431d88b0817326d406989490606258c8c2837d1025010e00980d3148e02e44a2804300ca019c2b68051009e0134189404381ea02e402180d3021b23c400f801d009a4494377814727ca24fa07ac04d1d99010e523804f009a010c07a81a70172043409188e51289048e025804d017635ea086c051009a219442d8859070a3b0207ac043148e0d14086899d10d206ac00f801d0042008c07a80b9096504361a282230086291c086801701a62162086c86500c60194033856d10da0bec920404391c2010c1a2822310a9010e4708a4700ca019c02186d90caa15b40914043834e215452388dd00a2012c2ef88d10176010c6e683850219048e52388e30246237210bc8230195069e214890f0f91048e2a59068821b23540d5895e80870144027804b008503ee26386ec81eb012c13b8051009e3efc20a8fc281a7012c0288277009a3b9c20a8edc817313a4181406b80ca018c17d804b009a238c21095c4808736a47dc84151f75004e10b81230436096c06980ff0592034c028804b002620fc4d893711161004e069894900260b8c47040138246085c267821b0df620543d980d3103a096c40b875d1032192427c82530fd61fd43ff866501ea0dfc1c185fb0bfa01ac09084930f3a1c84086812109261e842918063008601940b882f9034e004c17d804b00ca019c2b68dc48027057405c80fb002501ae03180510096019417d806a84a7048c10b821b04b6018c03282fb00a2013c0268e790a4a3a82069c2170246086c12d84cf0df6205c3ae80d304a6152c001889912ca2242129c94d13264c844b340d38246085c10d825b05920144025883f01a626e49b880cc81a7085c20580650246148c10d825b00ce15b416484cf0df6205c3da875d2c3614a42a582532a7e0b042d58399009a12c4069844d0f12) (ReplayFast.packedGroup 6 0xf7c02d83210dae06640ad93fb0a0210e4161814527864b6c124807b03ca55f4132c39104ca0f9c019953c84cb03441f8823504ca13545bd4249a5b647b41028243030a061c0e483ef07be016c19086d70332056c9fd850108720b0c0a293c304921694363802f06820e4c1f583e707e3108454f40338c320c44263803287d70f9c33784212a7a18641888461026a22ac263923487cf15941f0c2351d5601fc56e42c3824a056a0ccc1850a55060633d819908e9016e30b8627062e060415e82b526ca0b0ca00807703ca043c36b91ed02ae13fc2808473086210cc0ab931d0dca016c12fc07f0cd9016e755825f06220d4402d43dfabe24b0a1d7c4e101a10eae090914685031dcc001828087330cc415a93c9026251c4970850483a738bc70a8e1f1a0638cc50083a503a600d454c43658a8a04da1abc46117d10d0e1a18515006d0d062a094dd0a750c0e15687ca81f716d41e180fa8573185c25d42838d2a2902140c6bb0731085e26c8340825304a420e42158fee08aa08ec11d042903de18680f683f302c410b41cf8d3e07e20e4c69d0b7906560398712823f0e6c141411b8b3e0a02002c7670009041e308866a81ef0c6408340cf87560ae202fc1410061015e2b886170c3a046c342405588aa0f9a01bcebd006e417402a8f5f02be466c79040559652415401b905d024a3c8496b802d1c52015482c93810e521da422c83df0329015601b8b290a0500de98f93ef00be41347af80cf2026047c07b905506ca015c2178d4908a24d6482490531a9600dc02a821480af017c82680f720aa0d947af80cf00ae00da07bc05f209a4dec79083af1ebe05748b683e11b95017e7af80f726f63c849f7901302ba45b46e59045004a017c1ab80ca81ef41541cd8f5f0092033c9f780379c5200dc82a40d584260c0a01bcf5f006e404c1ab8fdb024203dc80981c9039e3edc7c9817d227e4112067c0dd01aa033c8298d4b280e372a1b2c3a506ca109c829436587360e848268365209107360e6935c87c300b487d43d58b8e17245da41a98352137c1c2864e8783072c16c43b582e235aa1d6c3c509b204ec97786070bf2180430493f0873f1354a7b4307860e2ca49c2437fa2120dfa1ccc4db01f90e0e2189433255905360a686e30dca0e0a1cad6230c161d021bfc527185a1174095850a831b11dc42e8474829b095400b837f04aa053405b85630caa1a641ef863509321274183817f0a1611740738625072a112a0a6c3990b6a06340a685e104aa195493684cf16322d2c5aa8651098e2d5c8eb82dd0a860eb41cf9235100e182cb1043ad898e16d42fd924f0f521ed4ac48b5887330e640a68b5c87330954291814d07322fcc32a8b59000e116c34196630a1506360c68254873318d412a414d84aa18d41cc86550a46053434c830724ed0e6655a800316a1095612a8382871b151c2a58b6684ab18ec17a83ad2ca60e341cc83df04aa0de42d283b510a63ab21dac6450c5e2a7455a8abf13b61724171855305264f7a1d6c46f09d20e341cc927d0c76159417a8ab9157e001c26a9082871b0e345bc863b01990e661cc8b5d0c762ada1cfcf3b06fe2d521ccc37f16aa131c1ef83791de50e0e1c1838d871a2d640018ab6871b0dfc1c681358c5a185409a438dab522d840018ab886f32ca408a811308ea00b403c837887072dd40018ac286ff0d3420f437d836e07121b4c62d27da4ae2197c32f14e10d3631e84e72762125c0cd432f8006294a189c4c720710c0e149833685fb01dc03c857885db080caa9407f80fe0332118c2c72a960d4411842c98c0612ba0a8c7bb02a10aee1719500855f171c15742a58b5218b4b1283850f8645842fa90d70fba59e41a8953e852f1714194843a85070e941d4907a8503165c2c780e70efd09de31e842484b70a34065425996da4b52006c00d0d69095e00687b684a700341cf424d801a0bb2120c00d0de908ce0068296844700342f54107801a041a10dc00d08e1085e00683ea8233003408c41fd801a08ca0bfc00d02fd069e006878a825f00344df4123801a0cba01ec00d0079046e0068856821b003415d410b801a24f2081c00d0ff9034e00689408173003449a40b3801a21ba057c00d114d028e00686f6813f0034493407d801a0932035c00d0f31019e00691fe80cb003448d4063801a2462030c00d0fc10146006890c809b0034483404b801a0a9201fc00d11e500c600680308047003403e4021a7d650da00ec5c7015d004e2d38ca6801b004c0068021136200fc47088cf131d004e01f8021001a0bfc00e8013087e171c00181fd086e16a489987950a66160c06688510a5e2264456864b26a61aa444884532b2a223426388a0801b00340118003007e171c009843f00962d1c44c404b902e1ed437e8828804700fc00e86bb12164554458400d801a007402688b10c6a126401088c10b52007401f8013087e018c032888511324a24325861d19560bcc40b88d70d11003601f86bb00421ba400e806300c20194025804d05fa2214944861d0046032c15389c5048222c401f8013087e171c65588170f6a17c416085a90019008e00e92890c4e185c19a80130046019c143888923ba13f4362404da9da000c485404b807e1aec01086e9003a012c00191551215012e0308065055213040654021803a004408186392ca6)) (q (ReplayFast.packedGroup 6 0xcc000804500e213a40888e9c80e3011400080710116141459482628117046c86085df2be501c6019804500022084048873309460304a55808b217a01cc28281bf000e06cc0388e8701323aa426a86ac81333ebc75484d5150901c653f8faf1789011602292e5001e01c49c2407d9d4a3aa42408ea080e347b419292e50c7e1b8c372848d000e03fc587862d0cce1fcc86b8069a4422bf2022c033008a13a49398071241e000474e40458066000498696151d3900ce00786e505e900961e689d5051604a2007c00f06621642007c00122b64b8c107934727910006368834500fa003c0008dcf0dca0bd40a99427004a363c78c81611df500960128d9702be370a012c15d02c63d4a000c00f00fa000419a815480030b749e486e511d6000437286e32a7a003c03e83450d9e1b4434c8505037a1864012815302aa0c343c88378804b0a8404c829f008a131c86084530c51003e03e83450d9e1b4437186e50d32140427f817302ea00cc98e9427100607b4060858d0b1e00a4013802508664a0c96b82f5001e01a430c953d0cde1a641a288030b1e4a0c15082f50182009496b931d0b1a10cc2d2840b284e118426a827301ee0c9414584b503a604941108f0f1fee073469b412586f618b4322870b0d4d03de2c784d508c21a4c475834505420c84155813514760dbc74a82210c8a0f64384865a801f0d1419a800f26ee076c1c7406985423a1c4ea8221079a3a9c2638629080621240d081c30252135413990351a8640bc7c88491074a0364875403389fe140403e83450da21b8c37280f70066049409782a105ea01a44ea8629036e131ca2c83cc824b05d41a294ed0d660cd496b8779009a09349bb81db054e07a41c882f507c100ce07b81750a0201f41a286d10dc61b9409294ed01a61acc19a953d0ef20134126937703b60e4401983f0824b13fc03e86d1024a516403e86e5025e1862092c6e511d603dc0b6823309fe01f409740f789fe140403e86cf0da21b9498f8125029e02a43bc847506ea012c07b8106845b0ad4b3841c9854201a41e6812909aa3aa2092d53b271e4a0c09282f5046104969c7928308064fe411e407d868a1b3c36886e5028a050418c830f062e07240b6850109fe05249fd81252ce201f411688eb0c3208cca9d8403047b0c4402f921f0df108ce37286e32a7a04d4337842111b656a44f8422d8dca0bd437182310d3211d4116954f0b82168a118d53b08060ddc90f927f07cd08b6218843480fb1b941878317039259c417a8125068a4fec0ba81490a02051436786d10dc601f4006937703b60a9c0f0956b087209920e4c6990da20d1418782330d9e050418c81c9045a0a840a286e3047a0b1c1e6823113aa131c3144231868a072434c86d10d9e050418c830f045a1b94119823107321e440ad423185420bd41184233a84e056a116c2c326f603b428241c9861e05141a2800d02460722104c62f0c8e59320e4c6d10dc61b94104937b02b6509c0e442098dc61b94282808b06f2072617a823d2a961864a9e84c707e106f6aca84bf2182211c14f408f811e08b20dbcdc11e2d06661d9944c8313195c29f41818ac201e403a85dd0c0a08cc1c481b7006105f65998003154d05e617892da8257154c13740f19f8a099a074d3bb25410396930848880b74a1c225405584f652dc13e404d840a01f419094ed009a0bd424c91ee809b0134122937500fa1de41028321057a003c053861729da1874a99805502561b5c8f784fd037a10cc9ac875b01ca0c4481e405580fa081419091f1093215c2026c20500fa0c84a76800f01f204ac02a817909fa03c400780e900fa1de41028321057a029c11f804d086a04aca76953301f2016c00381b30e460bea02dc75b00b50136afe80c1009a1f8a0bcc07d040a47bc190412b840a01f48f8832081f304ac3a740558ae2015415c40f1801e081403e83210ef20af40538617037901f60a4800e80bf0c4426c861880ab079403e400f80aa1264007405b806e05f4065405580b60154095800902460bca02ac0550a09016e96d820500b6003c12183ef030a0b4c02f81e50301017e9d4858880b7140c02ac00f00b6056c02a85010d15015610283ef02b603c4004812b00aa008a02dc00f0486017c283867d25b6003c12181e5077608142b4865707de016c02f850701f2189c18d818505a61b1c0c4851304120d3a07cc1e50d3a1ef41ee405f877607940bf400f82f24b6c12182d300be061400781e529a645bc6f083f4801f016c10281c90dd2032c01b805f0c3a0c8418d817907de061c0c2824306a2003c6a340d7878e1dca007c6e90196035c01b83511c4602fc07c82d3093e04941a783ff260e523c81c800f204610c421984fd2709003e1d1800e82fb0d4481e405f82f2016c12181c9030a017c0be82d3215a15940cc417d82f24b6a02fc18504861a742a1825f215a14e4169817d0c7a53b43de87bb06d6017a12fc17925b6097a0ccc6e901f200da0bcc00900b60724374947125c2141a02dc20500b6183c30e861b0caa1964190819902f200249704179a3da4fec96d847709fa001c18480ff036605e417182fb846a2b7207cc0f90195066602d8655030a0f7c3658199001251c4283419980b606141ef86cb017d016e0cc815b02e6016c124c00905f5016e8f68205048606140c381c907de) (q (ReplayFast.packedGroup 6 0x1d542ac8d6a8137005400f80010c1a27da00fd653002a05a4373801f012e00540b4809b0c8209dc23c4097867e594c00a80970002068a04bc339002a594c4ed401fa756025c433401582be0ce40af801f02ba000405a863d2972064489e81ad0c5e1e042d282b50c8206cc1a780d7261642e445283a90ab2040c985881321de20543aa848d03660ccc0db83330266068400a41b7849e0b8c29181330c8225dc5db948d09220ed20dac0d70f8106b6320817d170e06b40da87c12a1a1c1a0dac3330266205440987b321de4adc246810317a6136c0d0c3c3034106b62fe80d7147e4c2a0c8c19102be02d43c085a5056a007c32081ad05c62cdc38291a0835b057c05a801f0c824cb431e94b917120ccc099810317aa543426d83c3102643bc00881a1acda29a20c8c15f016a0ccc099863d2972007c5f18b872342204c877810317a6136c1e193f7178102d600f8191016a2aac57e8b0505c64cb20c8c62f15f902d600f86e705ea000405a821305422aac33882e3032102d631c801f02be06cca5c815d04260004373801121ce161c05a81a1147611cc44a94970282012a0d0c431070606d42a040b585c619041fa843101ae4c2c40a87550f66531c2a180b50a79057e00f815d157e007c0d0863d21ce057458f82e302be4cb405b862f04261b9c37590b9091a47bc9c288de8343057400f86b126e22afa0afc15d16ce007e00086e702be0b8c43381a10006007a0d0c2e30342093c171829329b6206c3b7835f0b8e205c3da86fd01ba16b432081370a96156c2ae88150eaa219c001816f114635aa0d0c29304260a840c782f503230d3c7e6418f869e44f20aec0010c1a05740afc293275605f20aec0010c1a06ca09ac1910439007e55d801f11f104ae00086e8805b044c08a8077005a00ac0dc8340824b094458e411b8bc24b7c00c40c1a9d62ffa047c5650cb242b201ec129019500862e9827e80031b94371803d000203fc0d9859917922c3c323869517d60d34317809317b10006371803d011e1a540018001155e21dc43d862d065216a4a1b83e51012201c400880d14a21d743d9876f01822aa42e286430a960a5c29482e900420bac2f28299297619d438e847f056606b2060c0030cb2030455284e7215e43dc1be810c81830ca400d8aa280031b8c0018001007a023c060822b0c8e1a5457b8aed070e024a047c6e5011d03de1fc847481c704d439f40c780062762060c3290c5a59e4b218806807b1b943718001007a030404786e50dc6000401e80c1018e000c00086e31585031e3168003153a0b8c9e389da818303fc5ba8b1f140a0b8c323862d08c6201c3aa87b3298e150c1c680b72afa02d60d282d8807b1b9401e809181fe023e00180cc807b000401e81b300062a7201ec001011e00f4273894f078e2d240a68379012100f63718001011e2dd43168b61007a02d45a495a916b102d637280010d3202d455f85bf067602cc3e8821a816b02c417a833b2ae2092201ec6e50002023c3718b7516c202d42638b49016200f417a833b02b100f6000808f16c21b8c5ba80b5098e2d249a08b5109b20b8c34c80c120321b3c1a3879707a22afc19d803c81831a6427884f90d9a01c205ac6e500020b8c04786e316ea2d84316868f0c8e02d4060886105ea468c9899017196e201c36887e9095a40da060c0010d3218f419d830716b2055426a84f91ddd02d60008f230da221e4798408f80060004371808f0c5a2b0a047c001011e08544a790f7039e59e440487b5156a2acc5018098811f0004371808f15862ae455995a9156d02660a6832e811f00043719341158602643f990d72cf20c9455a85bf0c8e0b8c2e4808f01620a1c14692ed065d02664318aba81270ab4230857f073e1184b074091868e3b22047c12b157501f61c692fc80e305540a9808f08e9017e09a9678808b0ca400d84612baa20042bb4033878a0e142688b3b27ed00862d48020801f172c2e48a5680031b9437180010066017c038800f0122011413186cd0d9213a427884cf1d8a1f3c51880b50d2601f4986953505560ad419288eb2a7a0c4433783c50b92118409a96791012201c3c28423090631543f4407d94621af406482a117560ad4014834111d60c44210807d051a3a22048c4e717bd01168bb8618801f003c37286e3000200cc26784f109d2139cb0c88eb0622033430c83c5026619bc9fb87ab101654f4316925d07e259e41928141027a11d49ff83750061003e038803300021b94007809122d60112048c6e5006623ac000956d000e4e12038d19b00be00cc00086e30dca01c427486c909ce211cb0a906502261ef4191930d064a4c3c475953d062218640f7820522e6175c0c7871480e300040389615064501c67f0805f00022ca4282811b059d017e98f800109f213fc28080330dca01c402f407d836629b45358a67054a2992038c14b270a47bc24286de80bf2f7c038807d22ee011602f8ec8806700cc02286e501170cc4116404580664c7c01986e505ea000427c84ff0a0201147f08bdf00e21f3c0e4407d8bbe12f421c40719fc2038c06380c10bbe024caf94045808a197c9fd40458e6604f40a593ff23da07041268071008a01f411a8b911f5e2c92038c04500fa08d453b4045a28211d2019c033000201148cd8e9c808b011401980011e963c4c0ae8dba808b) (ReplayFast.packedGroup 6 0x128c8cd81330112057c00680770466000c14c407789be01dc11882cf039a172423083c5088212dc01987a90e7a0b1a03bc4df000246d405d8077043a2df42a840778176137c00091b5000e059c1b381c900ee110494f8d8082cf02ec26f800108c20f140b384b6837f01740008767236a0554251808902be08f412f82a5000e06fc006838c837f0af411e828d01760a840df8c210b5a10420aac05d00021d9c0aa9289066d01de6ba8db527de044c36a868b00f201dc016856882ab0274044805d00020ad418584990c2e15c43418c2d02e6055204ec05d00021b642cb809d06465854766409d800201748da87670a1a0c6c00386d90b2e4b8c044919b013a4c1415083191d11027630b85710d064424947408980ba00043b391b50112143436c831b0b2e001c971819105ea0c8412e83b2811301740008767236a089c04e850b066e003419a8073ac7201cc94f8088813b01740008767236a4c7404e80ff036608cc15d8230813b000402e8227078e1b5c27b91b50ece05d498f816d02be0cdc006809d03b6032c1b2828d039a11044c3409d87a2032c1b3836504120ed404e828d058d082615e827704120ba21e8c337295e0a9c0f0832b079b0c8475643c780ba00043b391b50daa0cdc1dbc00d066a013494f850286370edc11e422780ba00043b391b502be123400380ff036608cc11e8231043a0c6c05d83b705c6231438685d90f360dec3ac904280bb000411386d3068a0f1c2838b290a1220dc02e43c7a63e000432a861b0c1e022c05a800708ed02d617a80b4876f06cc11882330352086a1dac24d04a209240d4827a844f187411383b526190b3616a82cc844f089c30e93050541089e00083b717ae089a1dbd3ef00023b321dac00105a90ece5eb82cc8413187c1048bbe874700043d1439d865a278201ec12b0079073e0e78ab8872318c455d438f8f6a1d1414985830af60f141e495190dfa56e48c941a9835617440d4438d8e06475c001837e87131a240db8682866f0c6419b4387a90e11d21c2c34f25c50e0e11082ad04690df60a68b48804b00943144197866254ca060c0af273a065cb22401180220302012c01100490dd600883d486e700441c3433d80220cf2082c01102090dae008871086cf00444224365802221021a6c01129d50d26008922e868700443b8433f80221cda19cc0110a290cce008837286430044a9e431b80224ce218cc01113a90c5e0088b62861b004445d4309802222fa095c01102550bee008898285e3004447342e980222cba167c011150d0b1e0088a928587004453142bd80222a02159c01112d50aa60088b52854b00445cb429980222b8214bc01117dd09fe0088a4c84fb00445c6427b80222ec213bc011179909ce0088b7884e300445ae426f80222b0a133c01112290996008891084c700445ee425f80222eea12dc011161d09460088bf8849b00445a0424980222a6a11fc01117a108f60088bc8846b004459e423380222eb2118c011152d08b60088bb4845700445ff422180222dd210ec01117b1086e0088bf4842b004455741f780222c5a0f9c01115d907b60088af683d300444f641d380222c220e6c01114e907260088b848383004456941bf802228aa0dec011141106e60088b00836f19dc33f92d4836b0e9c1d4839c835b004499941a38b4232aa0d0c00127b10646860931d0a15059e3d487ad0f0a1cc45988167087e05b428540c7818e27da0c7c0030002001c09a93850ecd06362e9933b2a15057e000814505a10576001813580220d0a090c50502da43c48ec403d854200f2081c7b50a6a5642074cbdb00062be206ed0db0d810126024848a81b307849b240a18bbe0fa2023c0470e3501d603a816880e3184403840858c920d9203ac0a1052616b42e3817d29b6193440b8815102604dc3a287b50eaa435c37e83a708920364196944b010a24b44bc88810bfa07cc1f682e105be1dec03a40a182fa03642d682930c9a04dc2e394db102e1ed437e83a710361dbc40a87550e8a0cb4a25808512f222041ae85fd03ee07cc17082df01ba1dec380870f2216028409a40d980220d9a042c2930b5a171c34885171102536c32682e1102e205495787450f6a1d542fc85fd12f2546437e877b01b226dc04280e5980a4e2206bd14312a501d638082710439005634980928023005403a80110692039205ac8eb1d5901d600a926100ea005400891c1029e142a03ac01501ae01d405a863b05ea03a43918aaa81d340e481983ed1a8d035e03a80150c762b3a03ac639002a594c008847708ea0394234807500f201ec1db83b3021e0aa484740b5802a53440088633031901ce03d807308b9025e15083cd0195024619782a104b500563738001002a025c1b08097002a00040018ac5012200043068003002a2ac204dc36f087e4ee49de82c0812f024400a80010dce594c19c80110d7e169404b8003056a4f2423a8a6917da0b741b7861b174e237c5fb409786721afc2d285870206594c4f78b112a3a2be45818ab10c5e154c32388632afe03a43f88b0b06de1d443c683f515de13541ca40918dce024200fc64b09ba007200ac6e70122594c00f8097002a000404d8a05016a063c4f440b593d228144fb816905c64cb4127862f107a19043c08333056a16940998a2701ae06d4a4690b9102a22940908171091e)))) (q (q (ReplayFast.packedGroup 6 0x1a8c192950b102e1efc018806b063a11cc028816906de0ddc10880a9275a0c7c0ab89e7069e158c0bf4031865a00fc00689ef018e193402989e30b8e542c40c872f102a1abc3aa84db072e20941928133028204f401893ff073a0d3c4628461291a02341eb824f091605ac1b8835306aa05c41e4839b017a0b640238136815b12640748aa50c9a2bcc2e3865d015a04cc94482ab0d0e0b741a8854d2b5902b65528ae501fa03a457985c7016652343058804813b029c351865d00a600fc1928635093211dc22f806b026602b426780b3098e2b544458887153e0344567864d0f8252342e3881506a60d540b887550d5e04dc1e0809c816703a4552889f11362bcc572864d0f8252342e3881506a60d540b8816f12a61d5400e8137074a0f048a140ad8d46014c05984c715aa2a7c06883af015a2b3a059c0e9154a2bcc57280fd015b1934a4685c702420d5421f801c814f014c01f832d064a029c056915502f24f2417780b901c60524378817e814f00fc19280a722aa0504029869d25b6164417780b30c7a126423a84ed04820ddc2f1817f0fca056a059c053007e0cb4056c123000628cc2638a14814f00fc1c2803f041e081401f82b5064a4d2a046c16f02c901f62ac855701fd014e01f8325014500fe1948325007e01f408880b308ca18f4029847b277e51940cd93b10006029c87b84f109e613bc61c815b238602b49ac808d026213240758b5104c23d82059c03f065202cc0018b608167045401f811100060ca41928b6716b218c432584d308c2599c08480b1268205645a8813306e1029e0b9849b02b629a405380b2822b00fc001807d06522dda071c5050cfe1422059c46708d218dc025407d865201f407b810880fb0444071803f06520c942df80b101664d04176810d16a22d6408a8b6100fa03fa08ac10d0d3218f432a872b02b101f61948699007e18f4192807d02b202dc32c872a8223038c1968329140903de0a680be81c7000c01fc0e301ee218419481cf007e1c9c08440e38652073c01f810910c20534393833c807f218419c83250162038c84880010222575c14d8007007e056c0bf84f70de1044607180f7817e4242071c3250672038cae8818b2bae0a1c43085c7016216a419481cf26822ad426b91d121be205c35087bf0f6a17c421f84032c76458a071c339016221842d48329039e0c941979341156a135c8e890df102e1a843df87b52b9610fc4c58403247e458a05fc3470051027626d864d2926231423083ab0915025613b809516b602745e780bf07a603fa05fc0cd1452038c19d80be81c702545ad832904ed017e04a8b5b04ee0ca402f80fe81930004168409d800202545ad8277065200dc066833b1452038c5964095805a2f3c13b8095019a0cc404e832d017f04ac01b409d82162ee413b8a2929da00345e18133051e034204ac2810a5a10b203fc34500510196000840e8053000401484c50c1e1a641838ecc805300a404a80010a1a0e8c03f8065036500a604a8029074600042868095013a2e9453c8b51017e0c0c0d940bf8a86475c931409d874600042868095013a0f1405f832f14fe2dc41cf40bf874600042868095017602fc05b8b5925fa150c03e91d701fd02fe09d8dd109463c9a04ec233047a08c410d8221078a09e43c1839e812b00b40008007074606449c286d9059a0ecc0a5817502920574044c11b030901fe00084e70db61b7430d869680e71184ab3403d8d6e06d408f908c805b00a4003805d00021d9c8da802d007a0034039929f253a4e32039c077000200a402e815f236a1d9c016803d001a032c146800314a2295c52d8a5914aa134490c861324b500b6014805d00021d9c016803d8542032c0018094805b00a4003805d00021d9c8da800d066a00b4039850a805b000401483350d660454003805d0ece00b40ba84f7007a01fc04482432786023c847407f80ba00040168175007a1b6401486b3022a1d9c9bb81db23ea52bc15381e1065601fa044c149081901fe03f8ef8807b0cd42c386d50f9e052408d91d4805b00a4003805d00021d9c8da815f0a0e4c7c1db803d29fa025a014c02900ee01740008767236a057c0d9806501122f1453f8b930a2217440d583c5017602745138123005902760f882f72ca102260af805d000246d43b38029036601940448a79151e4bf42a191d70d010226044805d000246d43b3809d02462b7204ec00105421c945104089800206cc0af805d236a1d9c014806500ee02ec0d4808924322e2400682a1148616dc208828918a20444610408983521ea48a595ed1486048c5824065976e2a145cd81a917a900b658281a915d100a604480010bb201743b391b5005a143404e830b061e00a40328981016900a60d98001236a1764016927d0d3255f42a083410762487c01494f101922d1431a82f50e4615bc35c81c309e613dc0a78ea51d463a7c685811d1be9027604480010bb206cc02e8767236a00b405f809d00cb149c17a81dd00c6019204ec001013902fe000927d236a1764abe854106820ec490f94f108ea1a34a5e84f326da02fa04ec9810e463ab2044c0010bb201743b391b506621ef4a78834127861642032c0010bb246d434c8b570c6a475c24e8527185a07ac1bf8c3902e60bf4032818301ed01de02e80010ece0cdc0df805d00021d9c8da809d02aa) (ReplayFast.packedGroup 6 0x4ac1bc80b4809b013403f809f06c201fc0d9869b01fe12ac55f863d060e010a026c04d00fe06cc04f80ff09e2029c25593b1157d029e9d88b10809b01fc04f8465009a04ac95e409f80fe03fc0d98011000200a44a7834704b210ac1be407f80fe027624c83e28127093c05f407f80fe2f6c5db8011006246142ff807680ff12640008981002e0b745cd809316c201fc54281912a01024e8eb854313020b7424c8bb70366194c31a80110d1e0ab416b87570ea61efc5e9850f0b5e18c428d81bb0fcd01de008922117a5017e29b8010807f00c4008c235002208ac000803e802308f432986bb09c201dc11886c11026433402f822107060044914405f84b601dc02f86bb093218f41989155069e4ffc0a0824080ef027412d841b00bf096c03b80ff069a1aec02f809c80ef03fc11e84e10ca61b0440a875500ee182cb114077847a03fc118809f04360d3427086530d8220543aa825b0d5e01dc2ea8953091612341bd809312d21502049c23d09c2194c36088190e5e165c2ed80930465027e27086530d8220543aa88170eba17540d592250b0a0b64305866112a5027611e821d03b20884105869d08c21384329825b056a4f249418331026204cc0a08371013a08cc0b685e30246056c076809f025651c4285409f8932162423a810708ce03c204ec4e1279e524c396857b01e901de32981a500ed024e05d95ef02d501de17182d880230bfc00880ff0276087424c846514d2096a01fc1b3047a01dc01f801704420e0c07f90f7043a118426a821e80ef00a40d9823d0466137c03b86550da6113c07f4077846608f40d98077043a139c9eb927d0bc20c6a03bc4df078a01dc23086930ca608841c1813b01260e7c97c87a70ea64f2cb1180fe80f70ad4165406b869208b426f823e80130024281403f800200fa02ad221160501363b990d300d500260ba809f015a13fc0548037009a029c04e84f309fa04b402a936100f60024250941080f7041419e80cb20ce08e426d836706522d8202ac0ad02ea02a4053809d09e613fc27e812d20ce01540bf88ff03d653bc11c80af0ee50156833807b077a030411c8772801308040ba817f11fe015400440ad809a029c1a5404d81520274279804d01de027e04f84a122f102a624c8bf10139029e054809d09e613fc05381e703c6091493686d70c3a591417a40a9813a13fc279802d067622d417a406b934e01aa04ec09d03c6029a04ec49905ea4b8427e84ff013a13cc16e848d0732000c98f834b036603fc93e964b2516187430d813109d612fc19280a904420da450240a981521fec10e40a982762cac726857309aa203451384630479029e24b817e813b04b404e80ef03ce018ca95409d813a00a427984ff09fa419c053814325c208e40ca81df0ee5029e66886790ce616cc766409d935600a427984ff0196419c22b84e10251025e018803680bb1914af480310c5a4684a6392b705c626b402e82eb0752075406d8d6a811b052ca2c406b9796137c5d7404f811a013c03584cf24d217a2035c06b009d01461d483a10419013e046804f00a10236046805281230cc401b408d804a014426d806b82d200c43189221056e20044698a2680a728cc00189e2808f203440d90d0804b0094046806b0052000402380c7068e014c2da84c700da0952012c07f00d600040278031004902360358001009e00c4046807f004b0a8401280ca811b00044c0849923ae069c267806b008e00c40ae8a0501f62852035c00100d6022e1e584e9034246d4229808b169e183c253406b8002011c018808d012200dc000806a8123289c0b4850f0c62031c1b18090811b02340238a2101fe18b45138045012300b4502408d800202340c78304811b16a40238031286e20040468a1b003600b44fe408d8002011c10b802d031e0242045c4e9252901ae01680030431017e0a2915480bb00c45b54047808e013e0af80bf0bc2057c08684e700021bbc064802f24fa11bc099919b0972031c1c9926b009e014e50b85990211013e06380310b6a05345958573101a50dc02f8a2312ae2912023c047000204d402e8767012d011e0018a32806300c4196804f008e01464f78003149500fe02e91b48063013c018832d007e03340b4886b13d100fe01f80510282013c0188325056a022c9e4813102b651c41c3812b0a15014635d8031007e01448aa80cc80a30cb402780c70d7600fc8aa82e3009e0cb44f4886702d1013e018803f0d1e0034027805300a2033417a862d0c8201ac26383f1011a4a24155812b159e32f478e8cab09524a62046c03f001a0144029806b098e00c41f882f5233604ac756406b809e00c402880cd00a60a8c17a812b0cde40e2029c04f00a6014401880cd15e221ac5794051824600fa027c031025600fc023800d0246014c074803115aa3fbc17a8312808f00b401f4031807e00b4029803f065a00c402380030932048c0978a331496289c099804e808f00c4029803f065a011c00689e313de27a426d93231026435c33440478062014c023805115962b5426d8a9f0f82204c86b929715990146028805301d22bbcad48631160501462da803f00a602b402884db1fbd0146a86864b0c9a2a8a023c053065a278c4ee89ef0786136c9818fdf0d821eac1644031865a029c01f809d001a014c4f184990c6a27bc4f485c70d42)) (q (ReplayFast.packedGroup 6 0x4d0401280b909ea1fbc093809f0c2208dc3ad8ec8804b0084007800b0032004c011829b053a018c31a93410d120e241178325001a011405885bf04264aec201961d077e0ddc08c80610082090401c81531872045c28281770b3604cc01e84cf24ea029414a803b005e09bc0fb851903d9008e00980250932008a012c00f00420a1c0058325001a011405885bf0a86088c95d83bf2abe22f402540238026008400c863507161a22007c00b004208941438019064a003400980450c6a16fc109800700ee008c9bb847506de003c2d3805d0bda1f743ed87d922c2433486b8747244209bc161829903e6009438c9213264206c202ec5430a8a1a2408081d305ba0282025c5a70a1e08342f6826f05860a0c3ec402f880a08340e891528047002c010822500ee004c00c829b000200162f087c7000e18d42df80b5000a0bcc0b980708043008400c800b064a01142d38013016216fc01182010ac61774123819f03160afc01780270056166c29d81810a86012c1b784050a3e1ebc3ee879f0d32162c2dc81f6809706741a040238042006400583250026011405885bf00460afc114804b033a0714203404b83160dbc20282c3004a150ca9381890b26033a012c5a70a3e4ef4a9440238c6a02c40114021802618d4058802100470db4055804b093211da010c0b1004a004c8eb800d0026002c00c8023016200940c58325008a18d424c868901f24d0423a815306de04cc202826f03da07dc0108298804b07945fd8c2b01aa019c1dd840280471194870813f004a1df200cc01309324e12005c01309324e14009863500fe02c40058019018a4e0c0f0837701e6008c0b9815a801716fc02e846521c24a1c12b800a80bb004c31a800d00fe0a1c03780450162017c55c81ed15f20ca402e826b101a04cc3b7890102ad017e00680130c6a0114037807f050e4d0418b80b10b7e02040428ac500be2ad2042d341002601bc0d7821715c502062d381f706ea0a6426b83c523a2021440b81d30f6a58042f681ef0a86092c169853a80ff02c41f78203040e4e3c12084fd02b501be31a80b10caa001c03f80bf048601bc0f1868880ff01fc00386550d32003431a80b10b7e03bc044815925aa1caa03fc007072e195434c800d0c6a02c42df815702a207e4129824b269a0364013877d028d011600986350932011496a8af0808b4d0456c81b9001a085c55d4013801a033403f801303722aec05d8b03129e4d045738af1008a2b62009c00d0102004c066812b006e21ac19e40818b4e03342a9807f01620c9404d92a10a3a0dbc0c58403010210fc14382c10fba1f6c3d990d7011d026e19285a70aa61ebc3df88070ff2023e35394c70429004e2d380cd0aa601fc05885bf0136062c169851d0f5e1f74009843f2576100caaf818729a60a1cabe953f28ea2b6a009c0cd0aa6169c0c5851d0f5e1f7416981c700260b042e185cb050e023caeb957d14b9026e2a980b10486574c4c582870135036e000834a81ab07942b440b58caa001c381405784260a4c0658567213a04d401680d5064a015c00d901d06b209b4962876d0ed6371c78e90d7216a058c05a932303ed015e10980d50526032c09a802d0ace015c90780db258a3b3206dc213026a035414980cb00ae159c9078133005a427404b821503ee1bcca4681f280af04d42b3909d00ae1fb492685672a4203bc089862480af159c15c80570226038431240c7aab64762060c02d0256057205fc5bf01621aaa05ec293006248844048631020615f49f940bb80621e52056c0030021029e00d82dd1301006e05d801b0c32016605380070021006e05d80ad0cde0c8405b802d017a006c02c80108117000404540bdab8e033205dc0bd0176004205ecfef09c6136c18890f70c3102ee7f78321016e00c415b40b78c5a033205ac463019902ce44781ec815b00c419040858b4e0212054c4d506ad016e235805a814f000412c40258c3a0092050c0311bd500ce2e78032813f0fcc0cc407f8c5a0dca03ec145032d01de34c80a080d31aec140405d806209a2028c031125901360189436808f00048da403f89b2111a012c6210589001634c800480230094034804716ee00a403481b3004a2424482804716ee017401f8011224a0d1c0a68b670c624884403880d0eaa1abc3d9876f00ee00dc19d8a05009a03fc32382e3256e531c1758deb251a0d6c246805100fa0a4405b816d0a0e4e1417c84cf0729013601f8011244220343b788070d5e20243df86310b5e143c0d9804716ee1a6431e804d0d1e195445a840116b2133c2308653143a23143f48dff091612341588777233101de023800116ed01a602e803f008e004415a8331279204c4b228037214e062c016807708ea2fb4404836f0f7e148202ec025008e2afc0168b10804b0094574803f009a004400d880100d10096026813b007e004403f8001006e0cec012805d03ea4b2c3618573101a50dc35380ff0bf6005caea8ba080ff00fc023804d094a01dc3b982851001017e018818c808f06cc326804d09b6004401887c1219e011c409875921ae488457e8b6702464f24960805e80ef00449108bec80bb4b9c008404d80fe03fc0d98011009a01742cc8b6080bb01344bb8bb7002201fc07f81b3006201dc4038801101a1d543d990b50ede01740168bda809b013403f93a50216) (q (ReplayFast.packedGroup 6 0x948ec88170f6a1bf421f801d0a0a13b42058293002e031c2a183a710361dbc3a295ad063a04cc8cd83fb005220cc4bc835d03ae05c400181ed005a0e3c54c83d7056500b618a81f28053000c010801d000a00042e386bb000e00948ec88170f6a1bf421f8505002e031c2a195ad063a466c1fd8133014613b420583a710321cbc40a875506120c3401380b303e6193418a93cf02e20d4c16c81cb1531007600280010b8e1aec003802523b2206c3b788190e5e031c2a1801700420a4c0b6835f05ba56b418e813302c9005e0108293000e001400085c70256032c00b8567064a54ac0d1881710361ed43b786fd003a10fc28540218526001c24c812b0196159c594952b00060f3200fc8c503e500760b686a506be078403d8320802f024401b4007802e102c000804f000e00c414985a90b8e000c87b8069056e031c41985f703ae037400e889711262b940b78171074e1c9c54c401780021aec00b84ed009e0a4c2d48001002e01a401882b70bee007421f80dd02da00ba00bc001007a00c415b863100e90056b348022800f00c414987950b52171c8c284e10c96205c40a82b7018e20cc00e80dd0e8a1abc2fd81d721620e9c0b889790092450c79989530475001600085c7000a001c1dc804e800f00042e3800721ee0d248ec881b0ede204c86688170f6a1d140028015002e4f8c1788192802f000c0f44005800a00560018338800b00541328267000a16b41498007094a00042e390f7069209c415480c71066192c00f8443088a075c06e844102de008c79987b10996000435d834b08da3b1a00ac003000a000401887950b5a0a4c00385c70012133c0638833056e075c2fd85f7003a0374441887f156e2a741d3816f02e2035a003c00100060ce4003826f072201a415b4007800e433c02940078b8e0a4c2d683b9055e44b41fb8275064e07d43b587d9006a433c9e8835d06b21bf417d808702de05c4072400180060002002c04f03790006019802d007200540038001005204d41a38599019a005c0024015806600b40108014807300cc01680f7004600860058020806700b456281f70b5200cc074806d042e04ec2638ae300464d0401d4033806600e201dc04f0d862c0a01cc039005a0d2c16a4039805a3a0c019834b06f23b32019c09d025500b601c802d0066034c074800d004600c42638335001e1a7431a83071d6d00ce01c8031009e00dc095863509324b5401688c3118e2ac401c804f006200dc095865d052603a4577828b0046015401988070c62028405e86af11b60b7c170855507b6231201cc02d03ed00de02b8036806701d4581402ba51204cc09293f6803313d47664015802a0062012c4cf00120cfa00cc00303ed005600a8059000607b200ac01509aa006200ac0230126026400380590002008c1e180150033000c0f940158ca6009400a8019109e0e7a011c02b015a008c0198ad4804700440168109000e00e4205805900520d1c2cc8023000200b4001803a807300b40848007055a00c402c800101a2194c2cc80230caa005c45a8b7b099e04ec00a93cb2bb500ce0088033005600e40158031056e00f62678008806700ac018803d170218c4019403d805600c426d82b70073000c3a54033a8962c82015c0ad0381009e0188214802702dc353400980220164004801321ee02bc015812b004e034c03e80a325ae3bdc0358057009d009e0098009025602bc0158173004e043c766402780b20d2a004c961002602bc01592d7015e00cc051801300720414013846b007a00240fe403d8066028c0098501008500e601980a306963aba019c08d0027004c87b80af004e030c073802f8a12141424c812a802700bc041802f053e051406d8012805f02bc015810f22da01e402d4009836e002200dc4e105d1001e017803d002200b400085a9012e00cc011862d009a2034003876f007e05b4032850b015a0bd400d80391d5900fe0088001012e00c41ad88db014e0cec02740338022001c019403d8022000c0088001005a005c0148347007704d4002c007000219548eb898106fe07ac0024039a336044c19996388067000406484e70296141a017c01100060852012c4d50276118432282ad002a4be43a9879308f9008e00080c1003200c401b833b01990086000815c8033098c012827b078a00b4139813b0046008400c809508c20e7c3d48785005e09240fd83ad007e179c598402f812a176432c86990f2e071412681a5015100960d08020804700840d0827b04c600b4139802104fe07d4000927d012a06b4267807280430064131802d04e6008413f81f5012a06b426a8073011609ea010c01904c64d04016827304f60084124802d04e60eb42d38296804309ec00086990bc21e5c1a190a502763ca48cd8edc803309f4131802100320942010c263004209ec000806509d2025498f94fc804300b41398263027609f42208033012900661e1802d04e619642ec804704f613642a487a9073e0252009cec91af6058472e400f82460044009800d03820334069800e80270cd40958096801f00b40fb8309061a07b410a81b910ce532c9d5931b135e0b9c17280de8017004c005836f2435002e0078021050e002c19280450b4e00642a1820d03ee16c409b87dd0bee1ebc28d401980260084011829b053a018c007800b003218d41c486890d06) (ReplayFast.packedGroup 4 0x44001803d0002001c01882b70c6200240be4003800600140058001000e008c3938aa50013001c01880050002536ca2588130c62435c02880090006002c1b5400980061194000800729b6204c86b80310b52004c24c8588800f0004006800f0d760d2c0038023000a4b44004846d0031001e0068003001e000435d834b000e20543aa88170f6a1e1400a90f7042a07cc14c826f079e130c1c0905705860a1c298400f801a034c002400d800608540008003000e20543aa81ed002a204c87786af102e001410985c70d761a4432681f303b21184462826f0916003c006839b0cba008c1e18315249e00ac099813905560b6c1b595b30602093cb0082e102f607fc3ce8494802b1aec0124007a9b6006c99140058006001400381e8800b00042e386bb000e00948ec88170f6a206c3b78745018e150c00b865d00420a4c002801d064a0cc4419897906ba0b749d4801f21ee4b3c00a8298803f0004184817102de171c06381d723b2205c3da86fd074e205435781ed2286007c17484611139007600180010d76001c01282930b8e007416e8833000a028c8ec88150d5e1d540638543002e009c05981f30c9a118424582d906f614940d2818903a5007600086bb000a028c01085c7000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35105 : (runProg 6 (evenMask 217) (s35105,get4 s35105 0) p35105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h26 h31 h32 h64 h74 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R Z7683 u110 110),(R u1 Z4 1)⟩,⟨(R u117 Z1053 117),(R Z5109 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1971 u110 110),Z5954,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7056 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4258 u26 26),Z7825,(R u1 Z176 1)⟩,⟨Z1179,(R Z5283 u107 107),Z1179,Z1179⟩,⟨Z2194,Z6326,Z2194,Z2194⟩,⟨Z3098,(R Z7224 u11 11),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z428 65),Z4403,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1452,(R (R Z5406 u26 26) u114 114),Z1452,Z1452⟩,⟨(R u112 Z2500 112),(R Z6742 u74 74),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3351,(R Z7306 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),Z4642,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1776,(R Z5681 u114 114),Z1776,Z1776⟩,⟨(R u53 Z2732 53),(R Z6911 u11 11),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3682,(R Z7483 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4122,Z7710,(R u65 Z26 65)⟩,⟨Z1100,(R Z5144 u120 120),Z1100,Z1100⟩,⟨Z2002,Z6053,Z2002,Z2002⟩,⟨(R u121 Z2941 121),(R Z7126 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4284 u26 26),(R (R Z7851 u64 64) u110 110),(R Z250 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5316 u26 26) u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u112 Z2285 112),Z6454,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3177,(R Z7241 u11 11),Z3177,Z3177⟩⟩,⟨⟨(R u4 Z564 4),(R Z4478 u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1498,(R Z5446 u91 91),Z1498,Z1498⟩,⟨Z2585,Z6787,Z2585,Z2585⟩,⟨Z3413,(R Z7361 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z915 u114 114),Z4702,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1833 4),(R (R Z5739 u114 114) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z6945 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3732,(R Z7566 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4175 u120 120),(R Z7735 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1122,(R Z5182 u114 114),Z1122,Z1122⟩,⟨Z2033,(R Z6142 u74 74),Z2033,Z2033⟩,⟨(R u57 Z3000 57),(R Z7177 u11 11),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4308 u26 26),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1315,(R Z5337 u26 26),Z1315,Z1315⟩,⟨(R Z2345 u110 110),(R Z6532 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7258 u11 11) u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4530 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1546 78),(R Z5506 u91 91),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2665,Z6833,Z2665,Z2665⟩,⟨Z3519,Z7424,Z3519,Z3519⟩⟩,⟨⟨(R Z969 u91 91),Z4732,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R (R (R Z5803 u107 107) u114 114) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6988 u110 110),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨Z3784,Z7620,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4230 u114 114),(R (R Z7781 u31 31) u64 64),(R u68 Z160 68)⟩,⟨(R Z1155 u31 31),(R Z5205 u26 26),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2095 57),(R (R Z6230 u11 11) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3072,(R Z7195 u11 11),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4356 u91 91) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1400 32),(R Z5371 u26 26),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u15 Z2420 15),Z6666,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3291,(R (R Z7279 u11 11) u110 110),Z3291,Z3291⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4606 u107 107) u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1659,(R Z5562 u120 120),Z1659,Z1659⟩,⟨Z2700,(R Z6883 u64 64),Z2700,Z2700⟩,⟨Z3593,(R Z7454 u31 31),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5079 u26 26) u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1926,Z5837,Z1926,Z1926⟩,⟨(R u117 Z2847 117),(R Z7026 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3830,(R Z7657 u31 31),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R Z7687 u64 64),(R u1 Z11 1)⟩,⟨(R u117 Z1062 117),Z5113,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1976 u110 110),Z5978,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z7081 u64 64) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4266 u26 26),(R Z7832 u64 64),(R u65 Z202 65)⟩,⟨(R u32 Z1184 32),(R Z5298 u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2214 u11 11),(R Z6346 u64 64),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3102,(R (R Z7229 u11 11) u31 31),Z3102,Z3102⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4407 u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1473 u31 31),(R Z5410 u26 26),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6752 u11 11),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩,⟨⟨Z859,Z4648,Z859,Z859⟩,⟨Z1794,(R Z5698 u120 120),Z1794,Z1794⟩,⟨(R u117 Z2738 117),(R Z6915 u11 11),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3690,Z7502,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4128 u26 26),(R Z7717 u64 64),(R u65 Z30 65)⟩,⟨Z1107,(R Z5162 u107 107),Z1107,Z1107⟩,⟨Z2010,Z6094,Z2010,Z2010⟩,⟨(R u121 Z2945 121),(R (R Z7136 u64 64) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4292 u26 26) u114 114),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5322 u26 26) u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2302,Z6486,Z2302,Z2302⟩,⟨(R Z3181 u64 64),(R Z7245 u11 11),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4497 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1504 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2635,Z6804,Z2635,Z2635⟩,⟨Z3420,(R Z7382 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z922,(R Z4710 u120 120),Z922,Z922⟩,⟨(R u4 Z1838 4),Z5746,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R Z6962 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3738,Z7572,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4179,(R Z7747 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R Z5188 u120 120),Z1126,Z1126⟩,⟨Z2046,(R Z6162 u74 74),Z2046,Z2046⟩,⟨(R u57 Z3010 57),(R Z7182 u11 11),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4312 u26 26),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1335 u74 74),(R (R Z5354 u26 26) u107 107),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6554 u110 110),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3243,(R (R Z7262 u11 11) u31 31),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z680 78),(R Z4540 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5528 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2670,(R Z6839 u31 31),Z2670,Z2670⟩,⟨Z3538,(R Z7433 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z978 4),Z5061,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R (R Z5812 u107 107) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2809 53),Z6999,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3791,(R Z7631 u64 64),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4240 u120 120),(R (R Z7796 u31 31) u64 64),(R u68 Z164 68)⟩,⟨Z1161,(R (R Z5218 u91 91) u120 120),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6246,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3077 u64 64),(R Z7199 u11 11),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4364 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1412 32),(R (R (R Z5386 u26 26) u107 107) u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2435 112),(R Z6705 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7284 u11 11),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R (R u15 (R Z730 u11 11) 15) u31 31),(R Z4614 u107 107),(R (R u15 (R Z730 u11 11) 15) u31 31),(R (R u15 (R Z730 u11 11) 15) u31 31)⟩,⟨(R u65 Z1698 65),(R Z5574 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6899 u74 74),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3613,Z7462,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5084 u26 26) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1935,(R (R Z5857 u114 114) u120 120),Z1935,Z1935⟩,⟨Z2878,(R Z7032 u110 110),Z2878,Z2878⟩,⟨Z3837,Z7665,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z7695,(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),(R Z5132 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z6006,Z1981,Z1981⟩,⟨(R u121 Z2931 121),(R Z7110 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4272 u26 26),(R Z7837 u110 110),(R u65 Z212 65)⟩,⟨(R u32 Z1196 32),Z5304,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2252,Z6406,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7233 u11 11),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4413,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1479,(R (R Z5414 u26 26) u120 120),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6758 u11 11),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z7342 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z888 u26 26),(R Z4682 u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1816 u107 107),(R Z5720 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2742 117),(R Z6923 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3716,Z7519,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4148,Z7721,(R u65 Z34 65)⟩,⟨Z1114,Z5167,Z1114,Z1114⟩,⟨Z2022,(R Z6106 u74 74),Z2022,Z2022⟩,⟨(R u57 Z2951 57),(R (R Z7162 u64 64) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4300 u26 26) u120 120),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1251 57),(R (R Z5326 u26 26) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2318,(R Z6498 u31 31),Z2318,Z2318⟩,⟨Z3199,(R Z7250 u11 11),Z3199,Z3199⟩⟩,⟨⟨(R Z595 u74 74),Z4502,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u78 Z1532 78),(R (R Z5484 u91 91) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2646,Z6821,Z2646,Z2646⟩,⟨Z3467,(R Z7392 u110 110),Z3467,Z3467⟩⟩,⟨⟨Z941,(R Z4716 u120 120),Z941,Z941⟩,⟨(R u68 Z1854 68),Z5750,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z6976,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3746,Z7582,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4192 u26 26),Z7757,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R Z5193 u26 26) u91 91),Z1132,Z1132⟩,⟨(R Z2056 u48 48),(R Z6185 u11 11),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3014 57),(R (R Z7187 u11 11) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4328 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1339 u74 74),(R Z5360 u26 26),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2412,(R (R Z6600 u31 31) u64 64),Z2412,Z2412⟩,⟨Z3247,(R (R Z7271 u11 11) u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4548,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u32 Z1617 32),(R Z5538 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2675,Z6863,Z2675,Z2675⟩,⟨Z3572,Z7439,Z3572,Z3572⟩⟩,⟨⟨(R u4 Z986 4),(R Z5067 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z5816 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R (R Z7008 u31 31) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3803,Z7641,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4248,(R Z7816 u64 64),(R u68 Z168 68)⟩,⟨Z1165,(R Z5231 u120 120),Z1165,Z1165⟩,⟨(R u106 Z2176 106),Z6270,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3087,(R (R Z7211 u11 11) u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z378 68),Z4380,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1436,(R (R Z5391 u26 26) u114 114),Z1436,Z1436⟩,⟨(R u112 Z2486 112),Z6716,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3325,(R (R Z7288 u11 11) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4620 u107 107),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1734 u42 42),Z5580,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2721 53),(R Z6903 u11 11),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R Z7473 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5090 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,(R Z5862 u114 114),Z1945,Z1945⟩,⟨(R Z2883 u64 64),(R (R Z7038 u11 11) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3858,(R Z7672 u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R Z7702 u31 31),(R u65 Z22 65)⟩,⟨Z1090,Z5137,Z1090,Z1090⟩,⟨Z1995,Z6038,Z1995,Z1995⟩,⟨(R u121 Z2936 121),(R (R Z7119 u31 31) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4280 u26 26) u107 107),(R Z7842 u64 64),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),(R Z5309 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6438,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7237 u11 11) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4418,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,(R (R Z5422 u91 91) u107 107),Z1487,Z1487⟩,⟨Z2576,(R (R Z6763 u11 11) u64 64),Z2576,Z2576⟩,⟨Z3384,Z7350,Z3384,Z3384⟩⟩,⟨⟨Z901,(R Z4692 u114 114),Z901,Z901⟩,⟨(R u4 Z1825 4),(R Z5724 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z6937 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3722,(R Z7542 u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4167 u114 114),(R (R Z7729 u64 64) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,(R Z5178 u114 114),Z1118,Z1118⟩,⟨Z2027,(R Z6122 u74 74),Z2027,Z2027⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7171 u64 64) u74 74),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4304 u26 26),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u121 Z1271 121),(R Z5332 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z6526,Z2334,Z2334⟩,⟨(R Z3209 u110 110),(R Z7254 u11 11),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4518 u107 107),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u78 Z1536 78),(R Z5500 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2660,Z6827,Z2660,Z2660⟩,⟨Z3495,Z7412,Z3495,Z3495⟩⟩,⟨⟨(R Z964 u91 91),Z4724,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5793 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z6981 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3775,(R Z7598 u31 31),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4212,(R (R Z7765 u64 64) u110 110),(R u4 Z152 4)⟩,⟨(R Z1151 u31 31),(R (R Z5199 u26 26) u107 107),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u112 Z2067 112),(R Z6210 u11 11),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3036 121),(R Z7191 u11 11),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4340 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1366 u11 11) u31 31),(R (R Z5367 u26 26) u114 114),(R (R Z1366 u11 11) u31 31),(R (R Z1366 u11 11) u31 31)⟩,⟨(R u15 Z2416 15),Z6646,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3259,(R Z7275 u11 11),Z3259,Z3259⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4591 u107 107),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z5555 u107 107) u120 120),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2681,(R Z6877 u64 64),Z2681,Z2681⟩,⟨Z3579,Z7447,Z3579,Z3579⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5073 u26 26) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5833 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z7019,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3826,Z7649,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4254 u26 26) u91 91),Z7820,(R u68 Z172 68)⟩,⟨Z1174,(R Z5264 u120 120),Z1174,Z1174⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6302,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3094,(R Z7216 u11 11),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z392 1),(R Z4398 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1444 u91 91),(R Z5396 u26 26),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 Z2490 112),(R Z6734 u74 74),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3335,(R (R Z7292 u11 11) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z814 1),(R Z4634 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u114 114),Z5584,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2726 53),(R Z6907 u11 11),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3641,Z7477,Z3641,Z3641⟩⟩,⟨⟨(R u53 Z1036 53),(R Z5100 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1962,Z5866,Z1962,Z1962⟩,⟨(R u57 Z2916 57),(R (R Z7047 u11 11) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3862,Z7676,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R (R Z7684 u64 64) u110 110),(R u1 Z8 1)⟩,⟨(R u117 Z1056 117),Z5110,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1972 u110 110),(R Z5958 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2921 57),(R Z7070 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4259 u26 26),(R Z7826 u64 64),(R u1 Z180 1)⟩,⟨Z1180,Z5287,Z1180,Z1180⟩,⟨Z2197,Z6330,Z2197,Z2197⟩,⟨Z3099,(R Z7225 u11 11),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u31 31),(R (R Z5407 u26 26) u114 114),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6745 u74 74),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3352,(R Z7319 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),Z4643,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,(R Z5683 u120 120),Z1777,Z1777⟩,⟨(R u53 Z2735 53),(R Z6912 u11 11),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3683,(R (R Z7485 u64 64) u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4124,(R Z7711 u64 64),(R u65 Z27 65)⟩,⟨Z1102,Z5145,Z1102,Z1102⟩,⟨Z2003,Z6058,Z2003,Z2003⟩,⟨(R u121 Z2942 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z251,(R (R Z4289 u26 26) u114 114),(R Z7852 u64 64),Z251⟩,⟨(R Z1231 u120 120),(R (R (R Z5318 u26 26) u91 91) u107 107),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u112 Z2287 112),Z6466,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3178,(R Z7242 u11 11),Z3178,Z3178⟩⟩,⟨⟨(R u4 Z566 4),Z4482,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,(R (R Z5450 u91 91) u120 120),Z1499,Z1499⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3415,(R (R Z7366 u31 31) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R Z916 u114 114),Z4704,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1834 4),(R Z5741 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z6957,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3733,Z7567,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4176 u120 120),(R Z7738 u31 31),Z88⟩,⟨Z1123,(R Z5183 u120 120),Z1123,Z1123⟩,⟨Z2036,(R Z6146 u74 74),Z2036,Z2036⟩,⟨(R u57 Z3001 57),(R (R Z7179 u11 11) u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4309 u26 26),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1316,(R Z5338 u26 26),Z1316,Z1316⟩,⟨(R Z2346 u110 110),(R Z6534 u31 31),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7259 u11 11) u31 31),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4532 u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1548 u96 96),(R Z5507 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2666,Z6836,Z2666,Z2666⟩,⟨Z3527,(R Z7425 u31 31),Z3527,Z3527⟩⟩,⟨⟨Z970,(R Z5057 u26 26),Z970,Z970⟩,⟨(R u53 Z1879 53),(R (R Z5804 u107 107) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z6989,Z2806,Z2806⟩,⟨Z3786,(R Z7622 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4234,(R (R Z7786 u31 31) u64 64),(R u68 Z161 68)⟩,⟨Z1157,(R Z5206 u26 26),Z1157,Z1157⟩,⟨(R u57 Z2100 57),(R (R Z6232 u11 11) u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3073 u64 64),(R Z7196 u11 11),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4360 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1401 32),(R Z5372 u26 26),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u15 Z2421 15),(R Z6670 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u112 Z3293 112),(R Z7280 u11 11),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4608 u107 107) u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2701,(R (R Z6884 u11 11) u74 74),Z2701,Z2701⟩,⟨Z3594,(R Z7455 u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5080 u26 26),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,(R (R Z5853 u114 114) u120 120),Z1928,Z1928⟩,⟨(R u117 Z2848 117),Z7028,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3831,(R (R Z7659 u31 31) u64 64),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R Z7688 u31 31),(R u1 Z12 1)⟩,⟨(R u117 Z1064 117),Z5114,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R Z7084 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4267 u26 26),Z7834,(R u65 Z206 65)⟩,⟨Z1186,(R (R Z5299 u114 114) u120 120),Z1186,Z1186⟩,⟨(R Z2215 u11 11),Z6350,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3103,(R Z7230 u11 11),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4408 u120 120),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1474,(R Z5411 u26 26),Z1474,Z1474⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6753 u11 11),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3359,Z7333,Z3359,Z3359⟩⟩,⟨⟨Z864,(R (R Z4678 u114 114) u120 120),Z864,Z864⟩,⟨(R Z1813 u107 107),(R Z5702 u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2739 117),(R (R Z6916 u11 11) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3691,(R Z7503 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4130 u91 91),Z7718,(R u65 Z31 65)⟩,⟨Z1108,(R Z5163 u107 107),Z1108,Z1108⟩,⟨Z2012,(R Z6098 u64 64),Z2012,Z2012⟩,⟨Z2946,(R (R Z7140 u31 31) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z264,(R Z4294 u26 26),Z264,Z264⟩,⟨Z1235,(R (R (R Z5323 u26 26) u91 91) u120 120),Z1235,Z1235⟩,⟨Z2304,Z6487,Z2304,Z2304⟩,⟨(R Z3182 u64 64),(R Z7246 u11 11),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4498 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,(R (R (R Z5477 u91 91) u107 107) u120 120),Z1509,Z1509⟩,⟨Z2636,(R Z6805 u64 64),Z2636,Z2636⟩,⟨Z3460,Z7383,Z3460,Z3460⟩⟩,⟨⟨Z935,(R Z4711 u120 120),Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z5747 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z6970 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3739,Z7576,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4180,Z7752,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,(R Z5189 u120 120),Z1127,Z1127⟩,⟨(R Z2051 u48 48),(R (R Z6166 u64 64) u74 74),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z3011 57),(R (R Z7184 u11 11) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z334,(R Z4314 u91 91),Z334,Z334⟩,⟨Z1336,(R Z5355 u26 26),Z1336,Z1336⟩,⟨(R (R Z2372 u14 14) u48 48),Z6558,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3244,(R (R Z7263 u11 11) u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z681 78),Z4542,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5533 u107 107),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2671,(R Z6847 u64 64),Z2671,Z2671⟩,⟨Z3539,(R Z7435 u31 31),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z980 4),Z5062,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),(R (R Z5813 u107 107) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),(R Z7000 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3792,(R Z7632 u64 64),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4242,Z7801,(R u68 Z165 68)⟩,⟨Z1162,(R Z5219 u91 91),Z1162,Z1162⟩,⟨(R u121 Z2126 121),Z6250,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3078 u64 64),(R Z7200 u11 11),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4366 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1413 32),(R (R Z5387 u26 26) u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2441,(R Z6710 u64 64),Z2441,Z2441⟩,⟨Z3317,(R Z7285 u11 11),Z3317,Z3317⟩⟩,⟨⟨(R (R u15 (R Z731 u11 11) 15) u31 31),(R Z4615 u107 107),(R (R u15 (R Z731 u11 11) 15) u31 31),(R (R u15 (R Z731 u11 11) 15) u31 31)⟩,⟨(R u65 Z1700 65),(R Z5577 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u114 114),(R (R Z6900 u64 64) u74 74),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3614,(R Z7464 u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5085 u26 26),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R (R Z5858 u114 114) u120 120),Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R Z7035 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3840,(R Z7666 u64 64),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7696 u64 64),(R u1 Z18 1)⟩,⟨Z1076,Z5133,Z1076,Z1076⟩,⟨Z1982,Z6022,Z1982,Z1982⟩,⟨(R u121 Z2932 121),(R Z7112 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4277 u26 26) u107 107),(R (R Z7839 u64 64) u110 110),(R u65 Z213 65)⟩,⟨(R u32 Z1197 32),Z5305,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6422,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7234 u11 11) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z4414,(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1481,(R Z5415 u26 26),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6759 u11 11),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R Z7344 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z891,(R Z4684 u114 114),Z891,Z891⟩,⟨(R Z1817 u107 107),(R (R Z5721 u107 107) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2743 117),Z6926,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3718,(R Z7530 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,Z4158,(R Z7722 u64 64),Z35⟩,⟨Z1115,(R Z5168 u120 120),Z1115,Z1115⟩,⟨Z2024,(R Z6110 u74 74),Z2024,Z2024⟩,⟨(R u121 Z2973 121),(R Z7164 u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z277,(R Z4301 u26 26),Z277,Z277⟩,⟨(R u57 Z1253 57),(R Z5328 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2319,Z6510,Z2319,Z2319⟩,⟨(R Z3205 u110 110),(R Z7251 u11 11),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z599,Z4508,Z599,Z599⟩,⟨Z1533,(R (R (R Z5495 u91 91) u114 114) u120 120),Z1533,Z1533⟩,⟨Z2649,Z6823,Z2649,Z2649⟩,⟨Z3488,(R Z7396 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z942,(R Z4718 u120 120),Z942,Z942⟩,⟨(R u68 Z1857 68),Z5751,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R Z6978 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3749,Z7586,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4194 u91 91),(R Z7758 u64 64),(R u4 Z145 4)⟩,⟨Z1135,(R Z5194 u26 26),Z1135,Z1135⟩,⟨(R u112 Z2058 112),(R Z6186 u11 11),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3015 57),(R Z7188 u11 11),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4334 u91 91) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1340 u74 74),(R Z5361 u26 26),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2413,Z6630,Z2413,Z2413⟩,⟨Z3256,(R Z7272 u11 11),Z3256,Z3256⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4550,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u32 Z1618 32),Z5540,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2677,Z6864,Z2677,Z2677⟩,⟨Z3574,Z7441,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z987 4),Z5070,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R (R Z5824 u114 114) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),Z7014,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3806,(R Z7642 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4250,(R Z7817 u64 64),(R u68 Z169 68)⟩,⟨Z1167,(R Z5254 u120 120),Z1167,Z1167⟩,⟨(R (R u106 Z2183 106) u110 110),Z6286,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3088,(R Z7212 u11 11),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z379 68),(R Z4386 u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5393 u26 26) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2487 112),Z6725,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3327,(R (R (R Z7289 u11 11) u64 64) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4626 u114 114),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1738 u42 42),(R Z5581 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2722 53),(R Z6904 u11 11),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,Z7474,Z3635,Z3635⟩⟩,⟨⟨(R u53 Z1030 53),(R Z5094 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1951,(R Z5863 u120 120),Z1951,Z1951⟩,⟨(R Z2884 u64 64),(R (R Z7041 u11 11) u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3859,Z7673,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7703 u31 31),(R u65 Z23 65)⟩,⟨Z1093,(R Z5139 u107 107),Z1093,Z1093⟩,⟨Z1996,Z6042,Z1996,Z1996⟩,⟨(R u121 Z2937 121),(R Z7120 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z225,(R Z4281 u26 26),(R Z7843 u110 110),Z225⟩,⟨Z1209,Z5310,Z1209,Z1209⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6442,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7238 u11 11),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4420,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1495,(R (R Z5425 u91 91) u114 114),Z1495,Z1495⟩,⟨Z2581,Z6781,Z2581,Z2581⟩,⟨Z3385,Z7351,Z3385,Z3385⟩⟩,⟨⟨Z911,(R Z4695 u120 120),Z911,Z911⟩,⟨(R u4 Z1827 4),(R Z5728 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6940,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3724,(R Z7556 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4168 u114 114),Z7730,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,(R (R Z5179 u114 114) u120 120),Z1119,Z1119⟩,⟨Z2028,(R Z6126 u74 74),Z2028,Z2028⟩,⟨(R u121 Z2979 121),(R (R Z7172 u64 64) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4305 u26 26),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),(R (R Z5334 u26 26) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6528,Z2336,Z2336⟩,⟨Z3211,(R Z7255 u11 11),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z615 15),(R Z4520 u107 107),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u78 Z1543 78),(R (R Z5503 u91 91) u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2661,(R Z6828 u64 64),Z2661,Z2661⟩,⟨Z3498,(R Z7414 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z966,Z4726,Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z5794 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R Z6983 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3776,(R Z7599 u31 31),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4220 u107 107),Z7766,(R u4 Z154 4)⟩,⟨Z1152,(R Z5200 u26 26),Z1152,Z1152⟩,⟨(R u112 Z2071 112),(R Z6222 u11 11),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3050 u91 91) u107 107),(R Z7192 u11 11),(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4346 u91 91) u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1367 u11 11) u31 31),(R Z5368 u26 26),(R (R Z1367 u11 11) u31 31),(R (R Z1367 u11 11) u31 31)⟩,⟨(R u15 Z2417 15),(R Z6650 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3260,(R Z7276 u11 11),Z3260,Z3260⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4592 u107 107),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5556 u107 107),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2683,(R (R Z6880 u64 64) u110 110),Z2683,Z2683⟩,⟨Z3585,Z7450,Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5074 u26 26),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z5834 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),(R Z7021 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3827,(R Z7651 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4255 u26 26) u91 91),Z7821,(R u68 Z173 68)⟩,⟨Z1176,Z5266,Z1176,Z1176⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6306,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z3095,(R (R Z7218 u11 11) u31 31),Z3095,Z3095⟩⟩,⟨⟨(R Z410 u11 11),(R Z4400 u114 114),(R Z410 u11 11),(R Z410 u11 11)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5403 u26 26) u114 114),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 Z2497 112),(R Z6736 u74 74),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3337,Z7296,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),(R Z4636 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5655,Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R (R Z6908 u11 11) u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3651,(R Z7478 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5101 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z5869 u120 120),Z1963,Z1963⟩,⟨(R u57 Z2917 57),(R (R Z7050 u11 11) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3864,(R Z7677 u64 64),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,Z7685,(R u1 Z9 1)⟩,⟨(R u117 Z1058 117),(R Z5111 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u110 110),(R Z5962 u11 11),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7076 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4260 u26 26),(R Z7827 u110 110),(R u1 Z181 1)⟩,⟨Z1181,(R Z5288 u120 120),Z1181,Z1181⟩,⟨Z2210,(R Z6334 u110 110),Z2210,Z2210⟩,⟨Z3100,(R (R Z7226 u11 11) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z431 65),(R Z4405 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u31 31),(R (R Z5408 u26 26) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6749 u11 11),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3353,(R Z7323 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5685,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R (R Z6913 u11 11) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3684,(R Z7487 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4125 u26 26),Z7712,(R u65 Z28 65)⟩,⟨Z1104,(R (R Z5159 u107 107) u114 114),Z1104,Z1104⟩,⟨Z2007,Z6074,Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z7129 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4290 u26 26) u114 114),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5319 u26 26) u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R Z3179 u64 64),(R Z7243 u11 11),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4484,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,(R (R Z5455 u91 91) u107 107),Z1500,Z1500⟩,⟨Z2623,(R Z6789 u110 110),Z2623,Z2623⟩,⟨Z3417,(R Z7367 u31 31),Z3417,Z3417⟩⟩,⟨⟨Z917,Z4708,Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5743 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R Z6958 u64 64),Z2753,Z2753⟩,⟨Z3735,Z7568,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4177,(R (R Z7740 u31 31) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,Z5184,Z1124,Z1124⟩,⟨Z2040,(R (R Z6154 u74 74) u110 110),Z2040,Z2040⟩,⟨(R u57 Z3002 57),(R Z7180 u11 11),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z330,(R Z4310 u26 26),Z330,Z330⟩,⟨Z1319,(R Z5339 u26 26),Z1319,Z1319⟩,⟨Z2347,Z6542,Z2347,Z2347⟩,⟨(R Z3237 u31 31),(R (R Z7260 u11 11) u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u78 Z635 78),Z4536,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1594,Z5521,Z1594,Z1594⟩,⟨Z2667,Z6837,Z2667,Z2667⟩,⟨Z3531,Z7428,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z973 4),(R Z5058 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R (R Z5807 u107 107) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),Z6990,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3787,(R Z7627 u110 110),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4236,(R (R Z7791 u31 31) u110 110),(R u68 Z162 68)⟩,⟨Z1158,(R (R Z5213 u91 91) u107 107),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6234,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3074 u64 64),(R Z7197 u11 11),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4362 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1403,(R (R Z5382 u26 26) u107 107),Z1403,Z1403⟩,⟨(R u112 Z2429 112),(R Z6672 u64 64),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 Z3296 112),(R Z7281 u11 11),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R (R u15 (R Z728 u11 11) 15) u31 31),(R Z4610 u107 107),(R (R u15 (R Z728 u11 11) 15) u31 31),(R (R u15 (R Z728 u11 11) 15) u31 31)⟩,⟨(R u65 Z1689 65),(R Z5572 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6889 u74 74),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3595,(R Z7458 u31 31),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5082 u26 26) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,(R Z5854 u114 114),Z1931,Z1931⟩,⟨Z2872,(R Z7030 u64 64),Z2872,Z2872⟩,⟨Z3833,Z7661,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,Z7691,(R u1 Z13 1)⟩,⟨(R u117 Z1065 117),Z5127,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1978,Z5986,Z1978,Z1978⟩,⟨(R u57 Z2929 57),(R Z7087 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4268 u26 26),Z7835,(R u65 Z207 65)⟩,⟨(R u32 Z1191 32),(R Z5300 u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2242,Z6394,Z2242,Z2242⟩,⟨Z3104,(R Z7231 u11 11),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4410,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1475,(R (R Z5412 u26 26) u120 120),Z1475,Z1475⟩,⟨Z2507,(R (R Z6755 u11 11) u31 31),Z2507,Z2507⟩,⟨Z3372,(R Z7334 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4679 u114 114) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1814,Z5705,Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z6920,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3692,(R Z7511 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4134,(R Z7719 u110 110),(R u65 Z32 65)⟩,⟨Z1110,(R Z5164 u107 107),Z1110,Z1110⟩,⟨Z2016,(R Z6100 u64 64),Z2016,Z2016⟩,⟨(R u57 Z2947 57),(R Z7158 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4296 u26 26),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1248 57),(R (R Z5324 u26 26) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R Z6490 u64 64),Z2308,Z2308⟩,⟨Z3183,(R (R Z7247 u11 11) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z590 68),(R Z4499 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1515 32),(R (R Z5478 u91 91) u107 107),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2639,Z6816,Z2639,Z2639⟩,⟨Z3462,(R Z7387 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z938,(R Z4712 u120 120),Z938,Z938⟩,⟨(R u68 Z1851 68),(R Z5748 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z6971,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3741,(R Z7577 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4184,(R Z7753 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,Z5190,Z1128,Z1128⟩,⟨(R Z2052 u48 48),(R Z6170 u11 11),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3012 57),(R Z7185 u11 11),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4316 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1337 u74 74),(R (R Z5357 u26 26) u114 114),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6562,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3245,(R (R (R Z7264 u11 11) u31 31) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z686 78),Z4544,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5536 u114 114),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2672,(R Z6848 u31 31),Z2672,Z2672⟩,⟨Z3540,Z7437,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z982 4),(R Z5064 u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z5814 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7002 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3799,(R Z7634 u31 31),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4244,(R Z7807 u64 64),(R u68 Z166 68)⟩,⟨Z1163,(R Z5220 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2128 121),Z6254,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3083,(R (R Z7201 u11 11) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z373 68),Z4376,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1418 u26 26),(R (R Z5388 u26 26) u107 107),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6713 u74 74),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3320,(R (R Z7286 u11 11) u64 64),Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4616 u107 107),Z758,Z758⟩,⟨Z1706,Z5578,Z1706,Z1706⟩,⟨(R Z2717 u120 120),(R Z6901 u11 11),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3615,Z7466,Z3615,Z3615⟩⟩,⟨⟨Z1018,(R Z5086 u26 26),Z1018,Z1018⟩,⟨Z1939,(R (R Z5859 u114 114) u120 120),Z1939,Z1939⟩,⟨(R Z2881 u64 64),(R Z7036 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3841,Z7667,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7699 u31 31),(R u65 Z20 65)⟩,⟨Z1087,(R Z5134 u120 120),Z1087,Z1087⟩,⟨Z1984,(R Z6030 u74 74),Z1984,Z1984⟩,⟨(R u121 Z2933 121),(R Z7115 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4278 u26 26) u107 107),Z7840,(R u65 Z214 65)⟩,⟨Z1198,(R Z5307 u120 120),Z1198,Z1198⟩,⟨(R (R Z2268 u42 42) u48 48),Z6426,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7235 u11 11),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z4415,(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1484,(R Z5416 u26 26),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6761 u11 11),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩,⟨⟨Z892,(R Z4686 u114 114),Z892,Z892⟩,⟨Z1818,(R Z5722 u107 107),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6934,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,(R Z7537 u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4160,Z7724,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,Z5169,Z1116,Z1116⟩,⟨Z2025,(R Z6114 u74 74),Z2025,Z2025⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7166 u64 64) u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z281,(R Z4302 u26 26),Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5329 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2320,Z6512,Z2320,Z2320⟩,⟨(R Z3207 u110 110),(R Z7252 u11 11),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u15 Z611 15),Z4510,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u78 Z1534 78),(R (R Z5498 u91 91) u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2658,(R Z6825 u110 110),Z2658,Z2658⟩,⟨Z3489,(R Z7397 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z950,(R Z4720 u120 120),Z950,Z950⟩,⟨(R u68 Z1859 68),Z5752,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z6979,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3756,(R Z7587 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4196 u91 91),(R Z7762 u64 64),(R u4 Z146 4)⟩,⟨Z1141,(R Z5196 u26 26),Z1141,Z1141⟩,⟨(R u112 Z2061 112),(R (R Z6197 u11 11) u31 31),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3026 121),(R Z7189 u11 11),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4336 u91 91) u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1363 u31 31),(R Z5362 u26 26),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u15 Z2414 15),Z6634,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3257,(R Z7273 u11 11),Z3257,Z3257⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4552,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u32 Z1620 32),(R Z5551 u107 107),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2678,Z6869,Z2678,Z2678⟩,⟨Z3575,Z7442,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z989 4),Z5071,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),(R Z5828 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2821 53),(R Z7015 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3809,Z7644,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4252,Z7818,(R u68 Z170 68)⟩,⟨Z1169,Z5256,Z1169,Z1169⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z6294,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z3089,(R Z7213 u11 11),Z3089,Z3089⟩⟩,⟨⟨Z384,(R Z4388 u107 107),Z384,Z384⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5394 u26 26),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u112 Z2488 112),Z6726,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3331,(R Z7290 u11 11),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4632,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u106 Z1743 106),(R Z5582 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2724 53),(R Z6905 u11 11),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R Z7475 u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5096 u91 91) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z5864 u120 120),Z1954,Z1954⟩,⟨(R Z2885 u64 64),(R (R Z7042 u11 11) u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3860,(R Z7674 u110 110),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3958 u120 120),(R (R Z7704 u31 31) u64 64),(R u65 Z24 65)⟩,⟨Z1097,(R Z5142 u114 114),Z1097,Z1097⟩,⟨Z1998,Z6046,Z1998,Z1998⟩,⟨(R u121 Z2938 121),(R Z7122 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z228,(R Z4282 u26 26),(R Z7847 u64 64),Z228⟩,⟨Z1211,(R (R Z5313 u26 26) u91 91),Z1211,Z1211⟩,⟨(R u106 Z2282 106),Z6450,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7239 u11 11) u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4470,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R Z5426 u91 91),Z1496,Z1496⟩,⟨Z2582,Z6782,Z2582,Z2582⟩,⟨Z3408,(R Z7352 u64 64),Z3408,Z3408⟩⟩,⟨⟨(R Z913 u114 114),(R Z4696 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1828 4),Z5729,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6941,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3726,(R (R Z7563 u64 64) u110 110),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4173 u120 120),(R Z7731 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1120,(R Z5180 u114 114),Z1120,Z1120⟩,⟨Z2029,(R Z6130 u74 74),Z2029,Z2029⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7173 u11 11),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z304,(R Z4306 u26 26),Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z5335 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u110 110),(R Z6529 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3232 u64 64),(R (R Z7256 u11 11) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4522,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1544,(R (R Z5504 u91 91) u120 120),Z1544,Z1544⟩,⟨Z2662,(R Z6830 u31 31),Z2662,Z2662⟩,⟨Z3501,Z7421,Z3501,Z3501⟩⟩,⟨⟨(R Z967 u91 91),Z4728,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5795 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),Z6985,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3778,(R Z7603 u31 31),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4222,(R Z7767 u64 64),(R u4 Z157 4)⟩,⟨(R Z1153 u31 31),(R Z5203 u26 26),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2079 u120 120),(R Z6224 u11 11),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3052,(R (R Z7193 u11 11) u31 31),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z352 4),(R Z4352 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,(R (R Z5369 u26 26) u120 120),Z1394,Z1394⟩,⟨Z2418,Z6654,Z2418,Z2418⟩,⟨Z3261,(R (R Z7277 u11 11) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4598 u107 107) u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5557 u107 107),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2684,Z6881,Z2684,Z2684⟩,⟨Z3589,Z7451,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5076 u26 26),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1919,Z5835,Z1919,Z1919⟩,⟨(R u117 Z2845 117),Z7022,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3828,(R Z7652 u31 31),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4256 u26 26) u91 91),(R Z7822 u64 64),(R u68 Z174 68)⟩,⟨Z1177,Z5267,Z1177,Z1177⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6310,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z3096,(R Z7220 u11 11),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z424 65),Z4401,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1446 u96 96),(R (R (R Z5404 u26 26) u114 114) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2498 112),(R Z6737 u74 74),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3339,(R Z7298 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z4638,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R Z5659 u120 120),Z1770,Z1770⟩,⟨(R u53 Z2729 53),(R Z6909 u11 11),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3671,Z7481,Z3671,Z3671⟩⟩,⟨⟨(R u53 Z1041 53),Z5104,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R Z5870 u120 120),Z1966,Z1966⟩,⟨(R u57 Z2918 57),(R (R Z7051 u11 11) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3866,(R Z7681 u64 64),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R Z7686 u64 64),(R u1 Z10 1)⟩,⟨(R u117 Z1059 117),Z5112,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1975 u110 110),Z5970,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2926 57),(R Z7077 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4265 u26 26),(R Z7831 u64 64),(R u1 Z182 1)⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨(R Z2212 u11 11),Z6342,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3101,(R Z7227 u11 11),Z3101,Z3101⟩⟩,⟨⟨(R Z436 u74 74),(R Z4406 u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1471 u31 31),(R Z5409 u26 26),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6750 u11 11),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3355,(R Z7331 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),Z4646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R (R Z5694 u114 114) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2737 117),(R Z6914 u11 11),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3686,(R Z7488 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4126 u26 26),Z7715,(R u65 Z29 65)⟩,⟨Z1105,(R (R Z5161 u107 107) u120 120),Z1105,Z1105⟩,⟨Z2008,Z6078,Z2008,Z2008⟩,⟨(R u121 Z2944 121),(R Z7135 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4291 u26 26) u114 114),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5321 u26 26) u91 91) u114 114),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2299,Z6481,Z2299,Z2299⟩,⟨(R Z3180 u64 64),(R (R Z7244 u11 11) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4490 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1502 32),(R Z5456 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2634,(R Z6792 u64 64),Z2634,Z2634⟩,⟨Z3418,(R (R Z7369 u31 31) u64 64),Z3418,Z3418⟩⟩,⟨⟨Z921,(R Z4709 u120 120),Z921,Z921⟩,⟨(R u4 Z1837 4),Z5745,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z6959,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3737,Z7571,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4178,(R Z7744 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R Z5187 u120 120),Z1125,Z1125⟩,⟨Z2042,(R Z6158 u74 74),Z2042,Z2042⟩,⟨(R u57 Z3003 57),(R Z7181 u11 11),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4311 u26 26),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1325,(R Z5352 u26 26),Z1325,Z1325⟩,⟨Z2356,Z6546,Z2356,Z2356⟩,⟨Z3242,(R (R (R Z7261 u11 11) u31 31) u110 110),Z3242,Z3242⟩⟩,⟨⟨(R Z651 u79 79),(R Z4538 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5527,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2668,(R Z6838 u64 64),Z2668,Z2668⟩,⟨Z3536,Z7431,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z976 4),Z5059,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R (R Z5811 u107 107) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),(R Z6991 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3789,(R (R Z7629 u64 64) u110 110),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4238 u120 120),(R (R Z7795 u31 31) u64 64),(R u68 Z163 68)⟩,⟨Z1160,(R Z5217 u91 91),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6242,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3075 u64 64),(R (R Z7198 u11 11) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4363 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1404,(R (R (R Z5384 u26 26) u107 107) u114 114),Z1404,Z1404⟩,⟨(R u112 Z2430 112),(R Z6690 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 Z3302 112),(R (R Z7282 u11 11) u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4612 u107 107),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u65 Z1692 65),(R (R Z5573 u114 114) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z6893 u74 74),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3596,(R (R Z7460 u31 31) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5083 u26 26),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1933,(R Z5855 u114 114),Z1933,Z1933⟩,⟨Z2875,(R Z7031 u110 110),Z2875,Z2875⟩,⟨Z3835,(R Z7663 u110 110),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,Z7694,(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R Z5129 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1979,Z6002,Z1979,Z1979⟩,⟨(R u121 Z2930 121),(R Z7093 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4270 u26 26),(R Z7836 u64 64),(R u65 Z208 65)⟩,⟨(R u32 Z1193 32),(R Z5303 u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2250,Z6402,Z2250,Z2250⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7232 u11 11),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4412,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1476,(R (R Z5413 u26 26) u120 120),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6757 u11 11),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z7340,Z3373,Z3373⟩⟩,⟨⟨Z887,(R (R Z4680 u114 114) u120 120),Z887,Z887⟩,⟨(R Z1815 u107 107),(R Z5717 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2741 117),Z6921,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3696,Z7516,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4136,Z7720,(R u65 Z33 65)⟩,⟨Z1113,(R Z5166 u114 114),Z1113,Z1113⟩,⟨Z2021,(R (R Z6102 u11 11) u74 74),Z2021,Z2021⟩,⟨(R u57 Z2948 57),(R Z7160 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4298 u26 26) u120 120),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1250 57),(R (R Z5325 u26 26) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2316,Z6494,Z2316,Z2316⟩,⟨Z3195,(R (R Z7248 u11 11) u31 31),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z592 68),(R Z4500 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1531,(R (R Z5479 u91 91) u107 107),Z1531,Z1531⟩,⟨Z2645,Z6819,Z2645,Z2645⟩,⟨Z3465,(R Z7391 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z940,(R Z4714 u120 120),Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z5749 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z6973 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3743,(R Z7579 u31 31),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4190 u26 26),Z7756,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z5191,Z1129,Z1129⟩,⟨Z2053,(R Z6174 u11 11),Z2053,Z2053⟩,⟨(R u57 Z3013 57),(R Z7186 u11 11),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4326 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1338 u74 74),(R (R Z5359 u26 26) u120 120),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2401,(R Z6578 u31 31),Z2401,Z2401⟩,⟨Z3246,(R Z7269 u11 11),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z692 78),Z4546,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5537,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2673,(R Z6862 u64 64),Z2673,Z2673⟩,⟨Z3543,Z7438,Z3543,Z3543⟩⟩,⟨⟨(R u4 Z984 4),Z5065,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z5815 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),(R Z7006 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3801,Z7640,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4246,(R (R Z7814 u64 64) u110 110),(R u68 Z167 68)⟩,⟨Z1164,Z5230,Z1164,Z1164⟩,⟨(R u106 Z2164 106),Z6266,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3086,(R Z7209 u11 11),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z377 68),Z4378,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1435,(R (R Z5389 u26 26) u107 107),Z1435,Z1435⟩,⟨(R u112 Z2485 112),(R Z6714 u11 11),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3321,(R (R Z7287 u11 11) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4618 u107 107),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R (R Z2718 u114 114) u120 120),(R Z6902 u11 11),(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3619,(R Z7467 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z1023,(R Z5087 u26 26),Z1023,Z1023⟩,⟨Z1942,(R Z5860 u114 114),Z1942,Z1942⟩,⟨Z2882,(R (R Z7037 u11 11) u74 74),Z2882,Z2882⟩,⟨Z3854,Z7671,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R (R Z7701 u31 31) u110 110),(R u65 Z21 65)⟩,⟨Z1088,Z5135,Z1088,Z1088⟩,⟨Z1986,(R Z6034 u11 11),Z1986,Z1986⟩,⟨(R u121 Z2934 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4279 u26 26) u107 107),(R Z7841 u64 64),(R u65 Z218 65)⟩,⟨(R u32 Z1200 32),(R Z5308 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6430,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7236 u11 11),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z4416,Z546,Z546⟩,⟨Z1485,(R Z5417 u26 26),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6762 u11 11),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z7349 u110 110),Z3382,Z3382⟩⟩,⟨⟨Z895,(R Z4690 u114 114),Z895,Z895⟩,⟨(R u4 Z1822 4),(R Z5723 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6935,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3721,(R (R Z7538 u31 31) u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4166 u114 114),(R Z7727 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1117,Z5171,Z1117,Z1117⟩,⟨Z2026,(R Z6118 u74 74),Z2026,Z2026⟩,⟨(R u121 Z2976 121),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4303 u26 26),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1270 121),(R (R Z5331 u26 26) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2321,(R Z6517 u110 110),Z2321,Z2321⟩,⟨(R Z3208 u110 110),(R (R Z7253 u11 11) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 Z612 15),Z4512,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1535,(R (R Z5499 u91 91) u120 120),Z1535,Z1535⟩,⟨Z2659,Z6826,Z2659,Z2659⟩,⟨Z3493,Z7409,Z3493,Z3493⟩⟩,⟨⟨Z956,Z4722,Z956,Z956⟩,⟨(R u68 Z1860 68),(R (R Z5792 u107 107) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z6980,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3763,(R Z7596 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4198,(R Z7763 u110 110),(R u4 Z147 4)⟩,⟨(R Z1150 u31 31),(R Z5197 u26 26),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u112 Z2065 112),(R Z6206 u11 11),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3027 121),(R Z7190 u11 11),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4338 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1364 u11 11) u31 31),(R Z5365 u26 26),(R (R Z1364 u11 11) u31 31),(R (R Z1364 u11 11) u31 31)⟩,⟨Z2415,Z6642,Z2415,Z2415⟩,⟨Z3258,(R (R Z7274 u11 11) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4590 u107 107),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1623 32),(R Z5554 u107 107),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2679,(R Z6873 u64 64),Z2679,Z2679⟩,⟨Z3577,(R Z7443 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z990 4),Z5072,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R Z5832 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R Z7018 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3823,(R Z7648 u110 110),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4253 u26 26) u91 91),(R Z7819 u110 110),(R u68 Z171 68)⟩,⟨Z1172,(R Z5259 u107 107),Z1172,Z1172⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6298,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z3091,(R (R Z7214 u11 11) u64 64),Z3091,Z3091⟩⟩,⟨⟨Z387,Z4392,Z387,Z387⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5395 u26 26),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 Z2489 112),Z6729,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3333,(R (R Z7291 u11 11) u64 64),Z3333,Z3333⟩⟩,⟨⟨Z811,(R Z4633 u120 120),Z811,Z811⟩,⟨(R u106 Z1749 106),(R Z5583 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2725 53),(R Z6906 u11 11),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3639,Z7476,Z3639,Z3639⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z5098 u91 91) u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1957,(R Z5865 u120 120),Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R (R (R Z7044 u11 11) u31 31) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3861,Z7675,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3962,Z7706,(R u65 Z25 65)⟩,⟨Z1098,Z5143,Z1098,Z1098⟩,⟨Z2001,Z6050,Z2001,Z2001⟩,⟨(R u121 Z2940 121),(R Z7125 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4283 u26 26),(R (R Z7850 u64 64) u110 110),(R Z249 u14 14)⟩,⟨(R Z1229 u96 96),(R (R Z5315 u26 26) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2284 106),Z6453,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3158,(R Z7240 u11 11),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z563 4),Z4472,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1497,(R (R Z5427 u91 91) u120 120),Z1497,Z1497⟩,⟨Z2583,Z6785,Z2583,Z2583⟩,⟨Z3412,Z7360,Z3412,Z3412⟩⟩,⟨⟨(R Z914 u114 114),Z4698,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1831 4),Z5731,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z6943,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3729,(R Z7565 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4174 u120 120),(R Z7732 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1121,(R Z5181 u114 114),Z1121,Z1121⟩,⟨Z2030,(R (R Z6134 u31 31) u74 74),Z2030,Z2030⟩,⟨Z2999,(R Z7176 u11 11),Z2999,Z2999⟩⟩,⟨⟨Z323,(R Z4307 u26 26),Z323,Z323⟩,⟨(R Z1282 u91 91),(R (R Z5336 u26 26) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2344 u110 110),(R Z6530 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7257 u11 11) u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4524,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1545 78),(R (R Z5505 u91 91) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2663,Z6831,Z2663,Z2663⟩,⟨Z3505,Z7423,Z3505,Z3505⟩⟩,⟨⟨(R Z968 u91 91),Z4730,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,(R (R Z5802 u107 107) u114 114),Z1871,Z1871⟩,⟨(R u117 Z2789 117),Z6986,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3780,(R Z7617 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4224,(R Z7768 u64 64),(R u4 Z158 4)⟩,⟨(R Z1154 u31 31),(R (R Z5204 u26 26) u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,(R Z6226 u11 11),Z2083,Z2083⟩,⟨Z3068,(R Z7194 u11 11),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4354 u91 91) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1399 32),(R Z5370 u26 26),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u15 Z2419 15),Z6662,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3263,(R Z7278 u11 11),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z709 15),(R Z4604 u107 107),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5561,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2691,(R Z6882 u64 64),Z2691,Z2691⟩,⟨Z3591,(R Z7452 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5077 u26 26),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5836,Z1924,Z1924⟩,⟨(R u117 Z2846 117),(R Z7023 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3829,(R Z7653 u31 31),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z175,(R Z4257 u26 26),Z7824,Z175⟩,⟨Z1178,(R (R Z5281 u107 107) u120 120),Z1178,Z1178⟩,⟨Z2191,Z6322,Z2191,Z2191⟩,⟨Z3097,(R Z7222 u11 11),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5405 u26 26) u114 114),Z1447,Z1447⟩,⟨(R u112 Z2499 112),(R (R Z6739 u31 31) u74 74),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3341,Z7301,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4640,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5676 u107 107) u120 120),Z1771,Z1771⟩,⟨(R u53 Z2731 53),(R Z6910 u11 11),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3672,(R Z7482 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1044,Z5107,Z1044,Z1044⟩,⟨Z1969,(R Z5871 u120 120),Z1969,Z1969⟩,⟨(R u57 Z2919 57),(R (R (R Z7052 u11 11) u64 64) u74 74),(R u57 Z2919 57),(R u57 Z2919 57)⟩,⟨Z3868,(R Z7682 u110 110),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35105 ok35105)
