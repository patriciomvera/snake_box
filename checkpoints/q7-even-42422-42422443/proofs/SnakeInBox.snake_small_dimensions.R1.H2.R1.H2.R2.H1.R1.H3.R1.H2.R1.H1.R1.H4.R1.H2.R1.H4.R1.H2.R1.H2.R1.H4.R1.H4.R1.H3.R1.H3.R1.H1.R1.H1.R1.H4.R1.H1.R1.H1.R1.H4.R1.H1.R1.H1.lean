import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32649 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178841) (lf 103365099634724) (lf 155653)) (node (lf 127005338427555) (lf 16912449564) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 9298239990318203011150) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 846759203250028564) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646761) (lf 112155286536199) (lf 936853188446388280) (lf 1646761)) (node (lf 6936768500368374268044) (lf 8486466131094915432478) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 140752723771472) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 140747421237268) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 927840488210939956) (lf 1153042464039993412) (lf 1812111379)) (node (lf 12148170899) (lf 7896017207143898185774) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 7674584201973245181964) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609204256988) (lf 828750296124751898) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 18143888187405) (lf 1135033558861054054) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198964) (lf 1144013269855305780) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 1153003977508569102) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 1153012774809681952) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335431) (lf 3424615) (lf 990896382766972966) (lf 1335431)) (node (lf 7046897705) (lf 139646433427484) (lf 7046897705) (lf 7046897705)) (node (lf 1695947) (lf 138553901154406) (lf 1695947) (lf 1695947)) (node (lf 7584211047) (lf 6789122476433113088020) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 927828393717252126) (lf 990893079400251448) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 7600842279266732589100) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540220432) (lf 6051198665889813790732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 846764700942467094) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 1080966172666970119) (lf 1044949469739335760) (lf 810731505810817156)) (node (lf 134702591025317) (lf 8855364992568851546158) (lf 134702591025317) (lf 134702591025317)) (node (lf 191323345494044) (lf 828739303558807564) (lf 191323345494044) (lf 191323345494044)) (node (lf 1153061708850118846) (lf 828759092217905178) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 52228882915343) (lf 810742494416699420) (lf 52228882915343) (lf 52228882915343)) (node (lf 175925618933792) (lf 131953878499386) (lf 175925618933792) (lf 175925618933792)) (node (lf 66527500755045) (lf 7674566188674247294990) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391789) (lf 104466222415904) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1351813) (lf 3539313) (lf 104466222546992) (lf 1351813)) (node (lf 3959775243) (lf 9297942726354516951070) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 1144031961552978006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 855780696156143636) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198713999) (lf 837764092583575559) (lf 140750777450566) (lf 113811198713999)) (node (lf 1450033) (lf 837764096744439852) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 855766401967898636) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1153018271696814102) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 1135020364855738446) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 8855464071760653877294) (lf 1515577) (lf 1515577)) (node (lf 17248788641) (lf 8117459182130410602508) (lf 17248788641) (lf 17248788641)) (node (lf 3211529) (lf 120958896275482) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 918833285130780700) (lf 2214830105) (lf 2214830105)) (node (lf 918844288368394372) (lf 125358016593996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461640) (lf 846777894545326094) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522871) (lf 891800693458386976) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598041) (lf 3441021) (lf 1153030368069730352) (lf 598041)) (node (lf 11068532859376786243596) (lf 9371864810638310735902) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854107422429315212) (lf 124804636852246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856689) (lf 103364025892884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 837765192095219719) (lf 140751448555600) (lf 3288604689)) (node (lf 132503030833321) (lf 11543707692) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 972854491231764492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 140750240268310) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563877013) (lf 16912523388) (lf 14563877013) (lf 14563877013)) (node (lf 1414197357163462698) (lf 8855274923874838855732) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1859747) (lf 846758103335731214) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 140751984590874) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414891845003001860) (lf 112158239719452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 1144026463994839116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 882783598598979598) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 6789149506826970382372) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3342681) (lf 7674728330355460833316) (lf 286727)) (node (lf 1035923583082487942) (lf 117655797940252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 126458199326806) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 1153003977911222292) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812045835) (lf 1105948) (lf 140750240546872) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 9371909846634584522782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656582) (lf 639588114645499916) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 811091) (lf 828744798566563862) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 1080962875541815348) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 29140480991253) (lf 102266258800686) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 6789194529629104635916) (lf 14564384969) (lf 14564384969)) (node (lf 1139544861982818492) (lf 936836688792256538) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10478164982626875818004) (lf 810734797835190300) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140200551866543) (lf 8412634134196832010298) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 103363622682638) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 8117360113933724549152) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1153030367398641702) (lf 1597579)) (node (lf 15637749927) (lf 94568603549726) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 139654083887216) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 8117288049742616723476) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835723) (lf 1035914784774340638) (lf 107764891746372) (lf 112711552835723)) (node (lf 97318524477583) (lf 783720901215895596) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595533) (lf 7231790286609372577804) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131109) (lf 7674566193072293806102) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563219) (lf 13691297868) (lf 1044953867785846872) (lf 2080563219)) (node (lf 6936804533563976614036) (lf 117659421818926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353229) (lf 990895281510514700) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 96763331870746) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 105014166282391) (lf 963864884028997660) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 8412679170193105797178) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 1153009475066789902) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440943) (lf 103364831199264) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3539315) (lf 990895283926433840) (lf 319495)) (node (lf 11611234443) (lf 8855247890182446678046) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 9298240003512342544486) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 1153018271562596372) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 11543814188) (lf 118759873036376) (lf 7600770206283894702214)) (node (lf 3288719377) (lf 8855355984270085161004) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 7969669056758351577100) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 8117396137233185439766) (lf 1040503) (lf 1040503))) (node (node (lf 2214797333) (lf 15301910628) (lf 2214797333) (lf 2214797333)) (node (lf 991289) (lf 1035923579860729902) (lf 991289) (lf 991289)) (node (lf 17248690337) (lf 1153035863212032012) (lf 17248690337) (lf 17248690337)) (node (lf 3326217) (lf 120959030493210) (lf 3326217) (lf 3326217))) (node (node (lf 10805829777) (lf 927843783054671900) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 7969822180245194080270) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473723) (lf 8117504229121800667168) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3359103) (lf 1153035865627951152) (lf 1253511)) (node (lf 103915460059301) (lf 8486430102297896402974) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523139599) (lf 124807187529760) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419314385) (lf 990896381559013396) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805715087) (lf 11678031918) (lf 17181425758) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 8855401020266358947884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 140746883809292) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 8560181045397803286550) (lf 1040507) (lf 1040507))) (node (node (lf 32437673631771) (lf 17046683655) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559987) (lf 117659824472116) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280612) (lf 666610816484802574) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 127550328913946) (lf 3326229) (lf 3326229))) (node (node (lf 125906229436579) (lf 963883575726948380) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 131955220676686) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 8117504219226196017166) (lf 1958091) (lf 1958091)) (node (lf 3457357) (lf 855780697229885476) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 8560081975002093977638) (lf 548875)) (node (lf 3288670247) (lf 1144039658134208540) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 139652339056726) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 103364025335828) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 131948911755271) (lf 7674737348549831868472) (lf 11476770955)) (node (lf 26941189349391) (lf 1035914783767707678) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071970524325265550) (lf 855762003921321996) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 891795194289274902) (lf 2023669) (lf 2023669))) (node (node (lf 945853788350218387) (lf 918836587491065914) (lf 140750776680518) (lf 945853788350218387)) (node (lf 103916265447603) (lf 9297996778346138517550) (lf 103916265447603) (lf 103916265447603)) (node (lf 14765670602) (lf 8117360102938608271372) (lf 14765670602) (lf 14765670602)) (node (lf 1720444884832141406) (lf 1044923081459761178) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 18144022454295) (lf 10603446300) (lf 18144022454295) (lf 18144022454295)) (node (lf 139650796044462) (lf 7896134307331279798330) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 78071634018318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 846777895753285664) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 1153049059096592422) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 9297933719155262193694) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 9298185951520720978006) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 6493992585651732906004) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 1134993976442454046) (lf 120959031279708) (lf 918828891447050372)) (node (lf 105015105904783) (lf 98967589650476) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 666609716973174796) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 1153009475603660822) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171548823) (lf 1080976068271767559) (lf 1153049062720471132) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 138550143057966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364353055) (lf 990896381022142476) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304291885296) (lf 936849882931986458) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 104464343359638) (lf 927837185984806940) (lf 104464343359638) (lf 104464343359638)) (node (lf 14161600707) (lf 9298185936127558189114) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 7305658328797149446158) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 990896382364319776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3424633) (lf 990896383438061616) (lf 1368199)) (node (lf 12550758563) (lf 7896044219945569435678) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 124803965206540) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992432) (lf 7969822183543728963604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 1035922481221517356) (lf 140752253845596) (lf 1187857)) (node (lf 7583703085) (lf 7896134299634698403884) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721043) (lf 1153003977374351372) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783975) (lf 104466222333974) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 16107044869) (lf 5972959257) (lf 5972959257)) (node (lf 8120639513) (lf 1135002771931463726) (lf 8120639513) (lf 8120639513)) (node (lf 140752254009504) (lf 990868890144440332) (lf 140752254009504) (lf 140752254009504)) (node (lf 3260685) (lf 990900775847247898) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1080966172666970140) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 963882478497087564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007725) (lf 103363623239694) (lf 1007725) (lf 1007725)) (node (lf 3408193) (lf 972865486751203360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253509) (lf 3473791) (lf 140749300285488) (lf 1253509)) (node (lf 130304007577765) (lf 9371873817837565493278) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 140748629434406) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464107210014928) (lf 8117504222524730900500) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456909) (lf 1035923580733145134) (lf 891820484667686980) (lf 11879456909)) (node (lf 1466419) (lf 1035922480349102124) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 7674566187574735667212) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 972859989193064470) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10404224882845128286226) (lf 1144031961552699397) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104466222637226) (lf 12080578612) (lf 104466222637226) (lf 104466222637226)) (node (lf 134705812644005) (lf 6789077437138304417806) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 8117306070738196004896) (lf 3277079) (lf 3277079))) (node (node (lf 6641602578041397330052) (lf 113257751363612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 8486466157483194499150) (lf 5973286981) (lf 5973286981)) (node (lf 1071986468854513834) (lf 1153040261392826382) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3178833) (lf 1153018272636338212) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8560118003799113007142) (lf 1335429)) (node (lf 3825541157) (lf 1144040757645852700) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 138553766936676) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 81370168901652) (lf 16980484269) (lf 16980484269))) (node (node (lf 909820592747806859) (lf 138547391594524) (lf 8117504242315940200504) (lf 909820592747806859)) (node (lf 11142328842871013457958) (lf 9372026940224896368670) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843418185) (lf 1152999579327774732) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 1044917583901573142) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 12483354682) (lf 1153040265822011472) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 918829989548884014) (lf 103915996995733) (lf 103915996995733)) (node (lf 1720522) (lf 855785093665849356) (lf 1720522) (lf 1720522)) (node (lf 141304358953151) (lf 792724797103849498) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 52229017165847) (lf 1080950779503951900) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825606689) (lf 9371873833230728282170) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394278) (lf 6789122473134578204686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227943) (lf 8117396142730743578656) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3408241) (lf 8117396151526836600880) (lf 303109)) (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 9371981935014948159574) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 6494001592850987663380) (lf 16175194319) (lf 16175194319))) (node (node (lf 81604190059559036492267526) (lf 783720902088310828) (lf 107764756758596) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 7600896322462261133356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579089) (lf 6124994649384040972300) (lf 132505178579089) (lf 132505178579089)) (node (lf 138554908639412) (lf 1153012774138593302) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 963853893275631750) (lf 13825515598) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1396180759429398566) (lf 963865985822670894) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 17248788697) (lf 7969876222341210996748) (lf 17248788697) (lf 17248788697)) (node (lf 3514795) (lf 1044936275599491098) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1080959575597105180) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 7896134317226884448332) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404873) (lf 846773496498749454) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 7969876233336327274528) (lf 3359031) (lf 3359031)))) (node (node (node (lf 139269) (lf 3219847) (lf 7674728336952530599984) (lf 139269)) (node (lf 11068262641749675245580) (lf 112160789856286) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 140752723230734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419363505) (lf 104466222317588) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 936857586895552582) (lf 5435957263)) (node (lf 97318524526761) (lf 117659287601196) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 103363488464908) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 103364160110614) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 983045) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 7600896326860307644468) (lf 101716906541208) (lf 101716906541208)) (node (lf 843875) (lf 666610811921399822) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 114355518177306) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 927853678659469340) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1026932873280389196) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 104463134867470) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 1153042461624074272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 102263507337223) (lf 990895284463304760) (lf 1384593)) (node (lf 103915460010125) (lf 131951999451166) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 124807187726392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464106941382832) (lf 972858889681436692) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14027202705) (lf 1135002772535476270) (lf 8560226106682844512324) (lf 14027202705)) (node (lf 417827) (lf 9372026947921477763116) (lf 417827) (lf 417827)) (node (lf 1108004270018969750) (lf 8560009903114404757516) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224719037) (lf 1044917583902130198) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129505521691) (lf 125353252028516) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021045) (lf 8486466143189543338036) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 7305586271203111387150) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 7674593220167616217120) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 15301640220) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 9371909873022863589454) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 1153049057485979662) (lf 7584194637) (lf 7584194637)) (node (lf 3342673) (lf 8117396144929766834212) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 140750106165284) (lf 548869)) (node (lf 783718705347707014) (lf 17046683676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 1135020364117508174) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 7305586274501646270484) (lf 8389501005) (lf 8389501005))) (node (node (lf 7379454317793767374980) (lf 229381) (lf 990896383974932536) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 8855401012569777553438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 140753059471464) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 1153049057888632852) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 12080685108) (lf 140750642462788) (lf 1812127763)) (node (lf 12550824099) (lf 8855247898978539700270) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205854838808) (lf 8117306059743079727116) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153060609204256956) (lf 103364830691354) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129505521685) (lf 1135039056419192944) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150198956) (lf 7600977394952135344186) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273252903) (lf 720654007852548110) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 6789194540624220913696) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3457383) (lf 104464745480230) (lf 1597575)) (node (lf 11342766245) (lf 1144052852273938460) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 139653412798566) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 846764700808249364) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 10604290078) (lf 1153042463234687032) (lf 81000833945388945089052676)) (node (lf 105015240155307) (lf 95669054717996) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226540187664) (lf 6493920523659648335884) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1108019663920054450) (lf 855771900197208086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 98966046916740) (lf 102263507845178) (lf 140751447769168) (lf 98966046916740)) (node (lf 134702591025301) (lf 927837188803641390) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810637) (lf 1153022669072302092) (lf 1810637) (lf 1810637)) (node (lf 140754603131070) (lf 103365904564250) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 52228882882575) (lf 837764092583575580) (lf 52228882882575) (lf 52228882882575)) (node (lf 175925618933792) (lf 12483231802) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273498697) (lf 8117288046444081840142) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457325) (lf 936852087324147744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3359091) (lf 882808892869345328) (lf 1613957)) (node (lf 11745468587) (lf 6862999530218191224862) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 9372081014206750490710) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 7674638249566820237332) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955787) (lf 918828890909671468) (lf 114361826525264) (lf 113810124955787)) (node (lf 3288719405) (lf 9297996777246626889772) (lf 3288719405) (lf 3288719405)) (node (lf 1522263958621798418) (lf 7231799293808627335180) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 991351) (lf 846777895082197014) (lf 991351) (lf 991351))) (node (node (lf 2214797335) (lf 14362001413) (lf 2214797335) (lf 2214797335)) (node (lf 466997) (lf 1026916380605972526) (lf 466997) (lf 466997)) (node (lf 17248755921) (lf 1153030365653811212) (lf 17248755921) (lf 17248755921)) (node (lf 3227913) (lf 12617236506) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 12080021532) (lf 2214830097) (lf 2214830097)) (node (lf 8412634141899923931268) (lf 126457528238156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461608) (lf 855785093800067086) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 8560181050895361425440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 8117504237917893689392) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 113260301500446) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 124805307432986) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419347153) (lf 1044938477575929876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5436088337) (lf 918829990421299246) (lf 140751985426520) (lf 5436088337)) (node (lf 132503030833297) (lf 138550008840236) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 990868890009681932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543862660726840) (lf 882787996645490710) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416458905) (lf 16912449543) (lf 12416458905) (lf 12416458905)) (node (lf 1414197357163462682) (lf 112162266251316) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1876069) (lf 855765302590472206) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 120952588042266) (lf 3227925) (lf 3227925))) (node (node (lf 99517145063587) (lf 1135019264605519900) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 9372081008709192351820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 1153029266276384782) (lf 1958125) (lf 1958125)) (node (lf 3227975) (lf 7674593222366639472676) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3342685) (lf 140748494979108) (lf 548871)) (node (lf 1035923583015338118) (lf 1135024762163740700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 131955757547606) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 720657306387431444) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812062219) (lf 125353251864604) (lf 7674728341350577111096) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 8486529181489698734110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936862535504150670) (lf 5903597691702104670220) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 811059) (lf 103364159553558) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 98964972961844) (lf 1153035867104346182) (lf 14161191059)) (node (lf 31339638464533) (lf 7896044228741662457902) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 846773496364531724) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 972865486348091418) (lf 2089087) (lf 2089087))) (node (node (lf 10478164982626875817996) (lf 837756396002066460) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200551866527) (lf 918836586618650682) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 104463134310414) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326241) (lf 792721501656055840) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3359083) (lf 936839988267057190) (lf 1335443)) (node (lf 11879653541) (lf 7895981169550786134046) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 16912449656) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 720657310548230164) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552868493) (lf 1080950780913909790) (lf 108864403374150) (lf 112711552868493)) (node (lf 131403519221927) (lf 9297942734051098345516) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 7674512144379207122956) (lf 14027448521) (lf 14027448521)) (node (lf 8121131061) (lf 8117288050842128351254) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 13690830855) (lf 140751984640088) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 125356003328046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418639) (lf 103363489021964) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067261) (lf 140749299908634) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014166282383) (lf 1080958476085461020) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624713411) (lf 963872582892437562) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 846766899428884494) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 1044938478381236256) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3252619) (lf 103365904941104) (lf 581639)) (node (lf 11745452195) (lf 810734802398773278) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 1135033558257041510) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722499121) (lf 846777894947979284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 11543085063) (lf 140751985410136) (lf 7600842263877932630150)) (node (lf 7583703087) (lf 918828890037256236) (lf 7583703087) (lf 7583703087)) (node (lf 1728707) (lf 8117243009348296425484) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 828744801116946454) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 15301640199) (lf 3825410069) (lf 3825410069)) (node (lf 8120639529) (lf 9298194936729743179822) (lf 8120639529) (lf 8120639529)) (node (lf 140752254075088) (lf 8117540246923703418892) (lf 140752254075088) (lf 140752254075088)) (node (lf 3178765) (lf 12751454234) (lf 3178765) (lf 3178765))) (node (node (lf 88521290481808) (lf 12482723868) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630151028807) (lf 139651667968076) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080992018976014504) (lf 8117396132835138928654) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522875) (lf 936836689732173856) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3383707) (lf 1153040263674527792) (lf 1384583)) (node (lf 103915460059277) (lf 8855364983772758523934) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 936838889090973732) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419314353) (lf 104463537520660) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456911) (lf 11678048302) (lf 140753059168360) (lf 11879456911)) (node (lf 1080961229026328720) (lf 963864886311043116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 6493974566855176880140) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 1153030366324899862) (lf 1007675) (lf 1007675))) (node (node (lf 32437539397651) (lf 1026938371710943318) (lf 32437539397651) (lf 32437539397651)) (node (lf 105016045559979) (lf 125356405981236) (lf 105016045559979) (lf 105016045559979)) (node (lf 130307766132933) (lf 1153002877996924942) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 17180639258) (lf 3162391) (lf 3162391))) (node (node (lf 125905692598437) (lf 1026933971449659420) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 13825409102) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 936826794127523854) (lf 1958059) (lf 1958059)) (node (lf 3490125) (lf 7674638258362913259556) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1153018272770555942) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1080990361923141660) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 126459138850916) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 936830091722440724) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 8053293061) (lf 891813887597920312) (lf 13624254603)) (node (lf 26941189316623) (lf 9298194927933650157598) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 7674485122781442850828) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 936831191234068502) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 918836583665713159) (lf 1153049061244076102) (lf 1220629)) (node (lf 101716973740197) (lf 7600977388355065577518) (lf 101716973740197) (lf 101716973740197)) (node (lf 1802450) (lf 792710506539778060) (lf 1802450) (lf 1802450)) (node (lf 1720444884832075870) (lf 140748226035738) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 18144022454287) (lf 963857187447488540) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650796044446) (lf 8412643141396086767674) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407143297191) (lf 1044913185855062030) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260709) (lf 855785095008026656) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3539307) (lf 855785096081768496) (lf 1089541)) (node (lf 15637815465) (lf 6641611579735509680158) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 8855473100950141190230) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 6789140490831622602772) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401540) (lf 1134993976576671774) (lf 12752224350) (lf 918828891648401540)) (node (lf 105015105872015) (lf 8855247897879028072492) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 8559955859918876213260) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980549861) (lf 738672808569372694) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532435) (lf 112159112495180) (lf 140753058463838) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 139649654702126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1576312102153994270) (lf 104463000649740) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195139) (lf 972878680487821338) (lf 3195139) (lf 3195139))) (node (node (lf 104464343359630) (lf 11677319196) (lf 104464343359630) (lf 104464343359630)) (node (lf 14161633475) (lf 9372026955618059157562) (lf 14161633475) (lf 14161633475)) (node (lf 108807456308923179341512744) (lf 7674593210272011567118) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 104464342827040) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3449251) (lf 104465416568880) (lf 1630343)) (node (lf 12550758539) (lf 8412553054010376405022) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1022405085738827788) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510795824) (lf 8117396136133673811988) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 1080958477495304236) (lf 17181409374) (lf 1140973581)) (node (lf 7583703081) (lf 8855364991469339918380) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587207) (lf 720652908340920332) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 891816090379272214) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 16107217008) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 1144009971320422446) (lf 101716906541208) (lf 101716906541208)) (node (lf 140751985574048) (lf 1153042460281896972) (lf 140751985574048) (lf 140751985574048)) (node (lf 3326221) (lf 108857959956506) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 102262634922012) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9298122895628379537484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 1044938477173276686) (lf 893003) (lf 893003)) (node (lf 3440961) (lf 1153040262600785952) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1384581) (lf 3506559) (lf 1153049059767681072) (lf 1384581)) (node (lf 103915728511117) (lf 117658348077086) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 124807187660848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107210014896) (lf 936830092662407188) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940557) (lf 1080959577006932014) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 434227) (lf 9298194935630231552044) (lf 434227) (lf 434227)) (node (lf 1108004270019068102) (lf 7969714092754625363980) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065756252) (lf 1153040261929697302) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10404224882845128286218) (lf 1144031961552699399) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 103366643826858) (lf 138550545711156) (lf 103366643826858) (lf 103366643826858)) (node (lf 128108474179749) (lf 846759202847375374) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 6494001599448057430048) (lf 3293463) (lf 3293463))) (node (node (lf 8412490009117514285188) (lf 1135020364117164060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 8855401038958056620110) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 990869989656068110) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 846777896021721124) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1153022670817132582) (lf 1597573)) (node (lf 7046766629) (lf 1135039055815114780) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 139653278580836) (lf 1679563) (lf 1679563)) (node (lf 15906480301) (lf 1044916484389945364) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 783713205641134110) (lf 936849883871707192) (lf 1155085)) (node (lf 11142328842871013457934) (lf 1134993975838441502) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396716465226540220488) (lf 5534689831825006821388) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023603) (lf 140747554897942) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931263069331460) (lf 1026922976333217797) (lf 990906273539784784) (lf 10182836931263069331460)) (node (lf 103916265447589) (lf 113261375242286) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 7231952416195958210572) (lf 1810525) (lf 1810525)) (node (lf 141304358887615) (lf 104464745021466) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52229017165839) (lf 86869471903772) (lf 52229017165839) (lf 52229017165839)) (node (lf 21475295280) (lf 117660227125306) (lf 21475295280) (lf 21475295280)) (node (lf 9076870067985174806694) (lf 846764700405596174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260711) (lf 828750298675085344) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3441009) (lf 828759094768107568) (lf 565253)) (node (lf 3959791659) (lf 7895990176750040891422) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947140) (lf 9298239994716249522262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 855775198597922836) (lf 16175194287) (lf 16175194287))) (node (node (lf 81605370651179753903570950) (lf 810742499852582956) (lf 140750643232836) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 102266124582956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 6493929530858903093260) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 6789194535126662774806) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 13825531982) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1396180759429398550) (lf 9298122879135705120814) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 14832836769) (lf 8560172032700990390284) (lf 14832836769) (lf 14832836769)) (node (lf 3547567) (lf 140749836845082) (lf 3547567) (lf 3547567))) (node (node (lf 2214846493) (lf 95665565057052) (lf 2214846493) (lf 2214846493)) (node (lf 11953940559313576148996) (lf 8486430127586663841868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 7674638246268285353998) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408183) (lf 882793494203629600) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204817) (lf 3375485) (lf 8117450194722365145136) (lf 204817)) (node (lf 11068532859376786292772) (lf 7896125284738862252062) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 140747018821646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 936852086518841364) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 810743599364210734) (lf 108864402604102) (lf 2214731789)) (node (lf 132503030849709) (lf 125355869110316) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 882782497342177292) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 140750106050582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 1089656) (lf 14563877015) (lf 14563877015)) (node (lf 12416516248) (lf 102266661453876) (lf 12416516248) (lf 12416516248)) (node (lf 1876195) (lf 5903624714399380570126) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 140751447654426) (lf 3260687) (lf 3260687))) (node (node (lf 55528894341157) (lf 13690830876) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 8855473095452583051340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 140750240202766) (lf 909355) (lf 909355)) (node (lf 3227973) (lf 1044923081460269088) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 95666437472284) (lf 103366441812024) (lf 1646737)) (node (lf 130304812884133) (lf 10604183582) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 104465953480760) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818463007429755056) (lf 990873288190951444) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674638256168252850316) (lf 1144009971790233646) (lf 1153035866970128452) (lf 7674638256168252850316)) (node (lf 3959840787) (lf 1135001672419835948) (lf 3959840787) (lf 3959840787)) (node (lf 1108003719927611542) (lf 1153009474932572172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224653501) (lf 140747555454998) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15944730714125) (lf 125352379449351) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 963869284357554228) (lf 139100906021037) (lf 139100906021037)) (node (lf 8707908163813707907236) (lf 8117243010447808053262) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244315) (lf 8117315077937450762272) (lf 3244315) (lf 3244315))) (node (node (lf 6912598055) (lf 15435874332) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 1035941172046774350) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 675621309711040532) (lf 7584194605) (lf 7584194605)) (node (lf 3162451) (lf 8560118002699601379364) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 936853187104210980) (lf 90119)) (node (lf 8486285992611741450374) (lf 1035945568885194780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 1144027563506466894) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 8117243013746342936596) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 1089564) (lf 104465953439800) (lf 1138699)) (node (lf 8707655931444491223180) (lf 963857189729648670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 5460875833932270125068) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 720658405899059222) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 12080021511) (lf 1153049061109858372) (lf 5570256915)) (node (lf 12550824083) (lf 7527109347266800336942) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495359512) (lf 855775198061051916) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609204125884) (lf 104464342319130) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51129505521677) (lf 1144046255204073479) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551150149804) (lf 112162668904506) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798918) (lf 792711602964217870) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 846773497706709024) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3539303) (lf 140750240399398) (lf 1204363)) (node (lf 11879653543) (lf 6420241643651337650206) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 16107110512) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 7674566191972782178324) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 10604306462) (lf 140749837156408) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 7895990184446622285868) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 6789068428839538032652) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007157) (lf 7231844335302459260950) (lf 2007157) (lf 2007157))) (node (node (lf 98966248267908) (lf 1135009369605242938) (lf 1153049061915164752) (lf 98966248267908)) (node (lf 103915996881045) (lf 9298086850338686091310) (lf 103915996881045) (lf 103915996881045)) (node (lf 2072797) (lf 104466222252044) (lf 2072797) (lf 2072797)) (node (lf 140754603065534) (lf 936845484885409818) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10551960966121102983190) (lf 918828887084204060) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 720654012013346830) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522861) (lf 972880884343177248) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3391859) (lf 891816092124102704) (lf 122887)) (node (lf 11611234467) (lf 7527082316872943042590) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 9298194966416557129828) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 8117360107336654782484) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198828687) (lf 918828887084204039) (lf 140751448539216) (lf 113811198828687)) (node (lf 62125695688749) (lf 9371783753541599313964) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761491) (lf 7305586270103599759372) (lf 1761491) (lf 1761491)) (node (lf 8523800679) (lf 855785094336938006) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 14362386518) (lf 3825410071) (lf 3825410071)) (node (lf 8120639541) (lf 9371972905825460846638) (lf 8120639541) (lf 8120639541)) (node (lf 14564335777) (lf 8117504218126684389388) (lf 14564335777) (lf 14564335777)) (node (lf 3260681) (lf 127555966140442) (lf 3260681) (lf 3260681))) (node (node (lf 10625473221738958618640) (lf 98964099989532) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1026930679425286276) (lf 131955086458956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 7305739393590442262542) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 1153030366995988512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1106053) (lf 3506557) (lf 936845485825196080) (lf 1106053)) (node (lf 103915728511147) (lf 7896134291938117009438) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 101161713991706) (lf 1695823) (lf 1695823)) (node (lf 141303419347121) (lf 140750106034196) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5436219409) (lf 927837189676056622) (lf 120959030509660) (lf 5436219409)) (node (lf 797232803100295312) (lf 139649520484396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748167) (lf 76972122390540) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496542763149099064) (lf 1153029266813255702) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563942553) (lf 17046683653) (lf 14563942553) (lf 14563942553)) (node (lf 1414197357163397146) (lf 113261777895476) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 57731139018789) (lf 7674512145478718750734) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 1044956066809085978) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499043) (lf 1144026463994478620) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 117661569302606) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 8117459183229922230286) (lf 1941707) (lf 1941707)) (node (lf 3260743) (lf 6789194542823244169252) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 6789194543922755797030) (lf 155659)) (node (lf 1384489) (lf 1144031961552699420) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 14362280022) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 792714901499101204) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885804043) (lf 126450682527751) (lf 8117450199120411656248) (lf 2885804043)) (node (lf 1433647) (lf 1026907584512950302) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656526) (lf 6493893502061884063756) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 679987) (lf 104463671181334) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1135006071070359604) (lf 972886377472131142) (lf 12013723795)) (node (lf 11363716797751741530148) (lf 8412553062806469427246) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311374549144) (lf 7231916387398939181068) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 990879885126008858) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164982626875768844) (lf 918821190502694940) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200551768223) (lf 9298077849736501100602) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407277777063) (lf 882783596853805070) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178789) (lf 8560081971703559094304) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3391851) (lf 1153035864956862502) (lf 1597587)) (node (lf 12416524453) (lf 8855211861385427648542) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 17046683768) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 8560009907512451268628) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 86869471903749) (lf 114361961513040) (lf 774698310208405636)) (node (lf 105015240155279) (lf 9371729710346070769708) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948559) (lf 7969660049559096819724) (lf 16174948559) (lf 16174948559)) (node (lf 8389566565) (lf 720658410059857942) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517438318590189256710) (lf 1026932874152804428) (lf 1153049062452035672) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 131953073193006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641437727) (lf 140750105968652) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249067249) (lf 103366441500698) (lf 17249067249) (lf 17249067249))) (node (node (lf 105014031999119) (lf 94566053412892) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161584323) (lf 9298122885732774887482) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227529) (lf 7674584203072756809742) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244337) (lf 140750106132512) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3375481) (lf 1044938479454978096) (lf 1171591)) (node (lf 12550791339) (lf 7600896314765679738910) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 9372081023002843512934) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 855785094202720276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842271574581174406) (lf 1026915281966759980) (lf 120958896291932) (lf 7600842271574581174406)) (node (lf 3288703017) (lf 9298077842039919706156) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 675616916227932172) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 8560117995003019984918) (lf 974951) (lf 974951))) (node (node (lf 5972893717) (lf 15435874309) (lf 5972893717) (lf 5972893717)) (node (lf 8120639513) (lf 9298239972726016966702) (lf 8120639513) (lf 8120639513)) (node (lf 120960776274080) (lf 972854491634925580) (lf 120960776274080) (lf 120960776274080)) (node (lf 3195149) (lf 17181425690) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 963872580610506780) (lf 1335331) (lf 1335331)) (node (lf 47834057990211) (lf 8486466156383682871372) (lf 47834057990211) (lf 47834057990211)) (node (lf 909421) (lf 828740403070435342) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 8560226086891635212320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3408255) (lf 990888681353740336) (lf 1646727)) (node (lf 103915728511141) (lf 927828392710619166) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 936839988602601510) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789224625) (lf 140750240251924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 963865986829303854) (lf 7674737355146901635140) (lf 14026940559)) (node (lf 1080961229026295952) (lf 9298122878036193493036) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415255) (lf 6789122472035066576908) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 936831192174034966) (lf 2072701) (lf 2072701))) (node (node (lf 85231410240267290920763402) (lf 1080981565829988359) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 126455917625396) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 130307766132901) (lf 675618011176157198) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211543) (lf 140753058463770) (lf 3211543) (lf 3211543))) (node (node (lf 125906229469349) (lf 1035941170838618140) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 138552290541646) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 1153035863346249742) (lf 1859787) (lf 1859787)) (node (lf 3457359) (lf 8117360116132747804708) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 7231952430489609371686) (lf 1138821)) (node (lf 7046766631) (lf 126451891093532) (lf 7046766631) (lf 7046766631)) (node (lf 5167996995) (lf 131956697071716) (lf 5167996995) (lf 5167996995)) (node (lf 15906676909) (lf 972858889278275604) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 8926461980) (lf 1153030368606601272) (lf 11476787339)) (node (lf 61026184060967) (lf 9371981904228622581790) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 8117206980551277395980) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 990874387567820822) (lf 2007219) (lf 2007219))) (node (node (lf 83417800140907063963435012) (lf 927843783054671877) (lf 972891875030270032) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1802442) (lf 1153018271025725452) (lf 1802442) (lf 1802442)) (node (lf 14093884496544902529118) (lf 990882084149297178) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52229017165851) (lf 1026907583170199580) (lf 52229017165851) (lf 52229017165851)) (node (lf 1144019321196232862) (lf 927843785873408058) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805189808295) (lf 140747018027022) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309861) (lf 7674674284960909033504) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3285391) (lf 7231952435987167510576) (lf 106501)) (node (lf 15637881001) (lf 7527055295275178770462) (lf 15637881001) (lf 15637881001)) (node (lf 59929625501773) (lf 1035945570093285462) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194343) (lf 7231862348601457147924) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 1144001175697211422) (lf 127556101046376) (lf 1171471)) (node (lf 131404458745999) (lf 810742498980167724) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 1153002877862707212) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 7305658333195195957270) (lf 16980549813) (lf 16980549813))) (node (node (lf 711652314142883974) (lf 112158239719431) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825623079) (lf 8486466139891008454702) (lf 3825623079) (lf 3825623079)) (node (lf 1576329145188204574) (lf 140750240186380) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3227907) (lf 990893079265738778) (lf 3227907) (lf 3227907))) (node (node (lf 855771900802154638) (lf 963865983540641820) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 1135009369001230394) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 1153012773601722382) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424565) (lf 140750240350240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204807) (lf 3473785) (lf 1044939578966605872) (lf 204807)) (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 936826794463068174) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363561) (lf 828743701605318676) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214731791) (lf 1080958476085460999) (lf 140753059151976) (lf 2214731791)) (node (lf 7583703057) (lf 927836089292013612) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 792710503452590092) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 972880883672088598) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 16107044871) (lf 10268893333) (lf 10268893333)) (node (lf 12416614568) (lf 9372080992216517935150) (lf 12416614568) (lf 12416614568)) (node (lf 1153042465383121056) (lf 140746884366348) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3162383) (lf 140750776483866) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 1135009369000722460) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 8486529206778466173004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 140750105985038) (lf 892971) (lf 892971)) (node (lf 3473729) (lf 990879885260718112) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646725) (lf 3539327) (lf 104466222612536) (lf 1646725)) (node (lf 130304812916909) (lf 125354929586206) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 96763667791920) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8892402629997261095088) (lf 1153035863748902932) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879587985) (lf 1080959575597105159) (lf 7969930296323065118788) (lf 11879587985)) (node (lf 3959857203) (lf 9371981911925203976236) (lf 3959857203) (lf 3959857203)) (node (lf 972895731106496662) (lf 8117288045344570212364) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065690716) (lf 990874387702579222) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 18143888236565) (lf 1080989263820882020) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 139650057355316) (lf 104466155454634) (lf 104466155454634)) (node (lf 130307497435301) (lf 855766402102116366) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326231) (lf 6789149504627947126816) (lf 3326231) (lf 3326231))) (node (node (lf 8412526037914533249156) (lf 1144027563506122780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 963883578008715342) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 1044913185855619086) (lf 7584194661) (lf 7584194661)) (node (lf 3244369) (lf 855785095276462116) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 104466222465062) (lf 1138823)) (node (lf 3825606697) (lf 1144046255204073500) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 131956831289446) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 140747420680212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42333143965709) (lf 810734797835190277) (lf 1153035866164822072) (lf 42333143965709)) (node (lf 11142328842871013425166) (lf 1144001175227400222) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12396576851988690042896) (lf 666609712409772044) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 1026922978548154426) (lf 8560280156475442823248) (lf 99516071190675)) (node (lf 103916265447573) (lf 7896134300734210031662) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718491165) (lf 7674674273965792755724) (lf 68725718491165) (lf 68725718491165)) (node (lf 140204310388927) (lf 990883183660941338) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 17044242358287) (lf 1134993975837704220) (lf 17044242358287) (lf 17044242358287)) (node (lf 21475295264) (lf 125356808634426) (lf 21475295264) (lf 21475295264)) (node (lf 1908841) (lf 855771899660337166) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 8560118000500578123808) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3457393) (lf 8560118009296671146032) (lf 1155205)) (node (lf 3959808043) (lf 8855220868584682405918) (lf 3959808043) (lf 3959808043)) (node (lf 100344827885064449117683724) (lf 9372026971011221946454) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 1153012774004375572) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723237347941498886) (lf 837764092583575557) (lf 972886383780364358) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 7896044227642150830124) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 6789077436038792790028) (lf 16174948497) (lf 16174948497)) (node (lf 8523817079) (lf 7674638250666331865110) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191810515078) (lf 963883579015348302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1396180759429300246) (lf 9371909855430677545006) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 17248788689) (lf 1153029266142167052) (lf 17248788689) (lf 17248788689)) (node (lf 3383707) (lf 114361826410522) (lf 3383707) (lf 3383707))) (node (node (lf 2214846489) (lf 1135002771930857500) (lf 2214846489) (lf 2214846489)) (node (lf 125907840311491) (lf 927853681478058060) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 792711606051405838) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 8560172043696106668064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335889) (lf 3391869) (lf 1153029268558086192) (lf 335889)) (node (lf 11068532859376786292748) (lf 918821193455861790) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 124804502077460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347177) (lf 972880883537870868) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288473613) (lf 837765192095219717) (lf 990906279982235728) (lf 3288473613)) (node (lf 132503030849705) (lf 126455380754476) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641470487) (lf 891789696731136012) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872496543863466164280) (lf 990896381693231126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780629) (lf 983047) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 7896044232040197341236) (lf 101716906541208) (lf 101716906541208)) (node (lf 1892579) (lf 6493920524759159963662) (lf 1892579) (lf 1892579)) (node (lf 3293455) (lf 990910671452045338) (lf 3293455) (lf 3293455))) (node (node (lf 88253503491431971867082756) (lf 963882476215304220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1035940072535146572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 7305793436785970806798) (lf 811051) (lf 811051)) (node (lf 3260741) (lf 140748226543648) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384601) (lf 112155286536197) (lf 1044938479991849016) (lf 1384601)) (node (lf 130303739076749) (lf 138549069316126) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 101161714303032) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 8560280123490093989908) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 837768495663366196) (lf 972885277960503364) (lf 1204243)) (node (lf 12550840499) (lf 1144008871808794668) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 6789140486433576091660) (lf 1777753) (lf 1777753)) (node (lf 141304224522429) (lf 1153049058022850582) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237069845) (lf 1135032459349426276) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905971885) (lf 9371909858729212428340) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003056068993060733092) (lf 675618015739559950) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277083) (lf 747685505382268960) (lf 3277083) (lf 3277083))) (node (node (lf 88859811084653856798556166) (lf 16107044892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 9298194954321929224270) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 5903633724897170210836) (lf 8389501029) (lf 8389501029)) (node (lf 3424599) (lf 1153022670682914852) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3293529) (lf 104464611262500) (lf 155655)) (node (lf 1035920284480454790) (lf 1080981565829988380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 9372081009808703979598) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 675621314274443284) (lf 7315497005) (lf 7315497005))) (node (node (lf 1006739467) (lf 229383) (lf 1044939579503476792) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 9298122870339612098590) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 5534662810227242549260) (lf 131405532684431) (lf 131405532684431)) (node (lf 974899) (lf 792716001010728982) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 8117504250012521594950) (lf 10134659219)) (node (lf 1482805) (lf 7600896323561772761134) (lf 1482805) (lf 1482805)) (node (lf 1549304248486395928) (lf 8117315066942334484492) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1153060608667254972) (lf 882793492458504218) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51129237020685) (lf 138547391594616) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911243935) (lf 7896125300132025040954) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798886) (lf 828740400520052750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 7674638256163890004000) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3260777) (lf 8560181054193896308774) (lf 1335435)) (node (lf 12416524455) (lf 6641602572536254922782) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 138554572243056) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 7969714097152671875092) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098436) (lf 963857190736281630) (lf 1153049060304551992) (lf 81000834017453136398098436)) (node (lf 105015240155303) (lf 8855220876281263800364) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 846758103201513484) (lf 14027448525) (lf 14027448525)) (node (lf 8389599349) (lf 7305631311597431685142) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 13690830853) (lf 990910671586295896) (lf 1237015)) (node (lf 134702322458773) (lf 9371873826633658515502) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353229) (lf 972880883000999948) (lf 16980353229) (lf 16980353229)) (node (lf 140204243271870) (lf 990888681219162138) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521357582479) (lf 11543085084) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 139650460008506) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 8560009904213916385294) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408175) (lf 990895282852692000) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3424627) (lf 936852088397889584) (lf 188423)) (node (lf 12550774955) (lf 98966650126366) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1135032458745413732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 792714904586289172) (lf 16040714415) (lf 16040714415))) (node (node (lf 6420178585566483398790) (lf 11543085061) (lf 990910677894529112) (lf 6420178585566483398790)) (node (lf 3288719401) (lf 112161729380396) (lf 3288719401) (lf 3288719401)) (node (lf 14430134467) (lf 7674521151578461880332) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7674674279463350894614) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 14362001415) (lf 5972893719) (lf 5972893719)) (node (lf 466969) (lf 8855473078959908634670) (lf 466969) (lf 466969)) (node (lf 17248755873) (lf 936825694615896076) (lf 17248755873) (lf 17248755873)) (node (lf 3293449) (lf 17181409306) (lf 3293449) (lf 3293449))) (node (node (lf 10805829785) (lf 918836583665713180) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878448541828) (lf 13691191372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 7674674275065304383502) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440955) (lf 7969930276531855818784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3539325) (lf 8560226095687728234544) (lf 1187975)) (node (lf 97318390292621) (lf 8412643126002923978782) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784587) (lf 101163324604442) (lf 52232238784587) (lf 52232238784587)) (node (lf 132507057660081) (lf 936853186030469140) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956877) (lf 11677319173) (lf 140752253861980) (lf 9731956877)) (node (lf 1080961229026328744) (lf 8486466138791496826924) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441748119) (lf 1044912086343434252) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 891795195900248086) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 17046741118) (lf 14564139161) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 927840487338524724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280644) (lf 8117234003248553295886) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 140752253059098) (lf 3293461) (lf 3293461))) (node (node (lf 125905692565667) (lf 13825064988) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 126457662455886) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 1153030365788028942) (lf 1941675) (lf 1941675)) (node (lf 3342663) (lf 846773497975144484) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 792724800190939174) (lf 286731)) (node (lf 2751782949) (lf 125352379449372) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 138552827412566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177901) (lf 828743699054936084) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 131950321729564) (lf 1153029269094957112) (lf 9597722763)) (node (lf 26941189349415) (lf 8855473070163815612446) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416623758) (lf 6789041407241773760524) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111830139851395718072385586) (lf 882787994900316182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 918836583665713157) (lf 990900775981645894) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 837765196256067630) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832787659) (lf 7674638245168773726220) (lf 14832787659) (lf 14832787659)) (node (lf 1720444884832141422) (lf 87967238717466) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1302559) (lf 927828389891653660) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 113262180548666) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805324288167) (lf 990869989521309710) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195173) (lf 1153018272367902752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3441003) (lf 140748629196838) (lf 1597603)) (node (lf 15637749925) (lf 774706005379743774) (lf 15637749925) (lf 15637749925)) (node (lf 51132458688525) (lf 139654889193596) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 1153009475469443092) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 86870479274014) (lf 118760008024152) (lf 918813498284261508)) (node (lf 131403519221903) (lf 6862999537914772619308) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 8117234002149041668108) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 8560009908611962896406) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879251) (lf 1026932871938015239) (lf 140752253075548) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 11677925422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418591) (lf 936853185493598220) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249050865) (lf 104465953128474) (lf 17249050865) (lf 17249050865))) (node (node (lf 87971601760398) (lf 918829986595848220) (lf 87971601760398) (lf 87971601760398)) (node (lf 13624729795) (lf 1026922977675739194) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 1153011674090078222) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260721) (lf 936853186835775520) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3408249) (lf 140750106263600) (lf 1237127)) (node (lf 11745452171) (lf 102265185058846) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 1022398488668962828) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992464) (lf 7674674278363839266836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842271574514024582) (lf 1026915279751708679) (lf 1044956072446328924) (lf 7600842271574514024582)) (node (lf 3288702993) (lf 113261241024556) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 8559964867118130970636) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 1153022669743390742) (lf 974935) (lf 974935))) (node (node (lf 3825475609) (lf 15436128358) (lf 3825475609) (lf 3825475609)) (node (lf 8120639541) (lf 9372026949020989390894) (lf 8120639541) (lf 8120639541)) (node (lf 140752254075040) (lf 1153040261258608652) (lf 140752254075040) (lf 140752254075040)) (node (lf 3244301) (lf 140750642249754) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1026922976333217820) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 8855401037858544992332) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 1153022669206519822) (lf 893027) (lf 893027)) (node (lf 3375425) (lf 1153035864554209312) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187973) (lf 3441023) (lf 1153042462697816112) (lf 1187973)) (node (lf 97318390243469) (lf 9298086841542593069086) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 140748629237798) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419117745) (lf 8117459186528457113620) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715085) (lf 1026916381478387758) (lf 8117459212916736180292) (lf 10805715085)) (node (lf 1080961228892078224) (lf 8855473077860397006892) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118211661586583) (lf 846764700271378444) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 1153035863883120662) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10404098780955983101962) (lf 1080981567373705302) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466222637234) (lf 131953475846196) (lf 104466222637234) (lf 104466222637234)) (node (lf 134705812644037) (lf 5903633721598635327502) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227927) (lf 7674584212968361459744) (lf 3227927) (lf 3227927))) (node (node (lf 125906229502117) (lf 1080977167783411740) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 139651802185806) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 972855591146553358) (lf 1663147) (lf 1663147)) (node (lf 3490127) (lf 8560081973902582349860) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 828753597209968678) (lf 1204357)) (node (lf 3288670245) (lf 1135033558256893980) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 15301804132) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 990873288056193044) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 8053293063) (lf 7969930289725995352120) (lf 13624270987)) (node (lf 61026184060943) (lf 9298239963929923944478) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434513) (lf 639588119208902668) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023651) (lf 82469680529430) (lf 2023651) (lf 2023651))) (node (node (lf 10182728842672787832836) (lf 12483338298) (lf 8560262142076933308496) (lf 10182728842672787832836)) (node (lf 103915996995749) (lf 8855355985369596788782) (lf 103915996995749) (lf 103915996995749)) (node (lf 14765670602) (lf 846777894411108364) (lf 14765670602) (lf 14765670602)) (node (lf 141304358953199) (lf 90166262005786) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 18144022421519) (lf 1035914782559158300) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650795946142) (lf 9298086856935755857978) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394310) (lf 6493974567954688507918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 7969822190140798730272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3375473) (lf 7674674293757002055728) (lf 172037)) (node (lf 1400875) (lf 7600842271570151194654) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 9298194958719975735382) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114734831) (lf 8117306064141126238228) (lf 17114734831) (lf 17114734831))) (node (node (lf 43433863667727) (lf 1144001175831429150) (lf 17181425852) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 7527109346167288709164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 5903633720499123699724) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 747680007824130070) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 1135019265209892940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825524759) (lf 8855401021365870575662) (lf 3825524759) (lf 3825524759)) (node (lf 14832836817) (lf 7674728317161321299980) (lf 14832836817) (lf 14832836817)) (node (lf 3416479) (lf 101161378447386) (lf 3416479) (lf 3416479))) (node (node (lf 104464276177038) (lf 1035923578652311580) (lf 104464276177038) (lf 104464276177038)) (node (lf 55530505183301) (lf 113263388508236) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789404901) (lf 6789194530728616263694) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522869) (lf 7674728328156437577760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598023) (lf 3187075) (lf 140750240481328) (lf 598023)) (node (lf 26941055082509) (lf 837756400163045406) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 140747018625038) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419363537) (lf 1153022669609173012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473615) (lf 94566926450732) (lf 107764890976324) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 9371873825534146887724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 828739301008424972) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654554501334) (lf 990895282181603350) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10805780631) (lf 16107233392) (lf 10805780631) (lf 10805780631)) (node (lf 12416614552) (lf 7527109350565335220276) (lf 12416614552) (lf 12416614552)) (node (lf 827491) (lf 1153049057351761932) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 990906273405468698) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 1144016568389681180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8855464088253328293964) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 882809990099271694) (lf 909411) (lf 909411)) (node (lf 3522881) (lf 8560280130087163756576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253521) (lf 95666437472263) (lf 936852088934760504) (lf 1253521)) (node (lf 130304007577741) (lf 126454441230366) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 140752723509296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107209818288) (lf 8117540251321749930004) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 95666438078510) (lf 936856480941473860) (lf 14027071633)) (node (lf 483379) (lf 9298239971626505338924) (lf 483379) (lf 483379)) (node (lf 1108004270019068054) (lf 720652912501719052) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 1153042460952985622) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18143888236557) (lf 1080989262411497479) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399665325) (lf 8412679166894570913844) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 7231799294908138962958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 855775199403229216) (lf 3162395) (lf 3162395))) (node (node (lf 8412526040113757855876) (lf 14362001436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 9298122896727891165262) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 140747018584078) (lf 8389533805) (lf 8389533805)) (node (lf 3260753) (lf 7231952429390097743908) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 140750106181670) (lf 1204359)) (node (lf 7046832169) (lf 138546787581980) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 15436021862) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 6493974571253223391252) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 837756401169678366) (lf 1153040264211398712) (lf 42334217805837)) (node (lf 11142328842320922066958) (lf 6862972516317008347180) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 101553901283135817486237712) (lf 5903624713299868942348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 6789122477532624715798) (lf 1859763) (lf 1859763))) (node (node (lf 83572884127876) (lf 1080966174076698682) (lf 1153042464845299792) (lf 83572884127876)) (node (lf 101716973625493) (lf 8486430111093989425198) (lf 101716973625493) (lf 101716973625493)) (node (lf 191321264979996) (lf 8117396131735627300876) (lf 191321264979996) (lf 191321264979996)) (node (lf 140754603131118) (lf 140748628738074) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 52228882915351) (lf 1144001175226662940) (lf 52228882915351) (lf 52228882915351)) (node (lf 21475229728) (lf 126456320278586) (lf 21475229728) (lf 21475229728)) (node (lf 62129454243941) (lf 7231844330904412749838) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375405) (lf 1153022670414479392) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1153022671488221232) (lf 1220741)) (node (lf 3959775267) (lf 783713204634501150) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939109294114947084) (lf 1135024762164019286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 846773496901402644) (lf 16040911055) (lf 16040911055))) (node (node (lf 96217938927759) (lf 837764097616855084) (lf 108864268386374) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 8855274919476792344620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855378520966094717072) (lf 846759202713157644) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147495) (lf 792716004097916950) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 113257751363591) (lf 1253401) (lf 1253401)) (node (lf 1396180759026647062) (lf 8486529190285791756334) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 14832771233) (lf 7674737324360576057356) (lf 14832771233) (lf 14832771233)) (node (lf 3178761) (lf 118759872987162) (lf 3178761) (lf 3178761))) (node (node (lf 2214846481) (lf 837768490630152220) (lf 2214846481) (lf 2214846481)) (node (lf 125907840344261) (lf 117661435084876) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 1153018271159943182) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473719) (lf 7674737335355692335136) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598033) (lf 3416479) (lf 7674737344151785357360) (lf 598033)) (node (lf 11068532857727317475340) (lf 9298077834343338311710) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856721) (lf 990895282047385620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 114361960742992) (lf 5435957261)) (node (lf 132503030849681) (lf 131952938975276) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641372183) (lf 936825693675929612) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466033208) (lf 104463671738390) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393365) (lf 16912449541) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 8412553066105004310580) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 6789068429939049660430) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 118753564753946) (lf 3178773) (lf 3178773))) (node (node (lf 88255274378863047984037892) (lf 1080976068271767580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1135019264605880396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 7674728318260832927758) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 1153049058693939232) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646745) (lf 112159112134684) (lf 140750106329144) (lf 1646745)) (node (lf 130304812884109) (lf 139648580960286) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 140749837197368) (lf 131405666967751) (lf 131405666967751)) (node (lf 958563) (lf 1153042460818767892) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 918833288956182580) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 12148170915) (lf 98967723868206) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882121) (lf 7231862344203410636812) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104127525053) (lf 792721498568917018) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237069837) (lf 126452763656294) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916332548268) (lf 1135006070466347060) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074083391570215076) (lf 8559964868217642598414) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490077) (lf 8560036935707285307424) (lf 3490077) (lf 3490077))) (node (node (lf 127005338443943) (lf 983068) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 9371981930616901648462) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 6789077440436839301140) (lf 7315693645) (lf 7315693645)) (node (lf 3473751) (lf 104466222448676) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p32649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8617983430aae18b436681fb1fc20ce42ce87c10b0e1f6441252a7847a44f2379c6e70de5454611e9150a54b09942f852a39c5e33ec0bd8f12a38718e425686768de318d433946878de2470c34347ed907e1fb2950d2a119de05ec78152a182ea060466c529f90ce1cec1cd520b8dce482c378529d89ca1a8a94dd257252d4a6601e804105b6090c142528d85864a3294bc2f306860ce23d4c7ab0f910a7631686cd03f61ea414e52958c7212b43385015807a010433985eb050932a601f803d008632cc2b28ca89fc301040218fe12032159480a52938c6a1662948d0a71ffa1594847528fa2f61f3a946c2390531206641f8818a51718a42c2474390961d0c031478b8ff207143e6878a8947128c933d26700c54a2640b885310c14a1e0ac8082a50b20043b5c8570ed549be0b1926e908b217c422868ea4ef071493b876e8ec321643b0528380c602849398740a50303fc09651b582b604d23a6d1b50e9949fe1ef8490a4fb12f4041527b867621bc3dec8530f79211e42988470d1d49e63c1875590ae1d5293bc84b0f0d49d63f9927390b21d32938c16524df03d4041526d81ee020a3c7c06303be1e3c3a0526ba2a61eea934c5070e8b018c3a28804a4cf1d0c42587f48f23212c3c85265a2860e6a931c2db0c760aea930c4c507620f6a92fc21703b9497632184210e4e496e34c8510a49f145428985e9249d1bd630286f48e431b4431e8720a2af1bac8ab52478d9e491a92cc5250a211f2e3ec87caa4af1efc411c83f104521a611d913c8e1f17942f184890a8613d2343c8690f860d86374870f0d0e0d8292ad17b10b5494e3758360a4a31464927c6990e4d44f6375913ca3bb17ec8ee51d18ab24742926c6c50c521c32925c6e922ad49262f6869d0a2d491e095833ea48b0f3c2c2524385860e7a920c41708b148fe2038082a47b1e0c3bbc8570eed48ee3a28062a27717bc1288253227548e61c48724a46f16442e3473d8e7a1e7a91ac60d0ce148ce0bb825c906320c42f052318c6e1c7a917c60f08424842916c52522ce1c12915c6d30e3d48a637386c70e2147f63508303060a21768fe85188e6f1cdc42e5227892a194a912c24d0be1488e12683890c8a1c9c34d8374a41f031424647fda41e1ff2910c24d071219141b6869b0e4d45e6213917904a60dca389c62f0e25487e31b8724a43b217442f87d0a43718e48d4521986ea485e3508512a42b0e2c39342eb84660b92173c2eb00f20b9a27cc6e70de913d627c869909e9484e31891eb8dd247aa908c6390be1483e429886ea41b108c20f80308ddf1ba4377920ba3a6482637486c50c521c3a2c4c5590b11481e2ae863f07b21b542cd5205882e478a901c229044615e2900c55d0ac20812415c73d105617828ffc6f70bc2216c435882aa3fb109c2128030a3f7107420c8030a3f30dec30c8282a3ef0a9c17651f585a219428f9c82110dd47c6363852b0e191fa641f87e8a3df17ec24a91ed8826027c21f51eb8d921c3a8f4c65123cf217442f8838a3cb21cc41b51e38c3646a28f0c4930919477e31191d8a3bb0b4432951db8ab61acc3088578a3b31ba438751d7818a09341c382baa3ab156c30a91a8a3a7470c43451cd8dd208e48e647a98b0e1ea4410c85310410d5e1ab85e0a3a30f3c2c451cf81e20bb28e6c2c30e2a470414c4367847a0d9a8e5c81d0e7a216c8e4c5f7238f1b9c378470d8dd21c328e2c4930c9d470e435885a8f5720fc3d551c18f5620fc43851bf819e03340128077026d46f61018641040d1d1641a8744a3770ea41ee458d80a2163415582048667010411181d103e90ca61948695066546e60288225054e080a8dbc761236b21643c24173898a144a0b8c173001a05c2084c10b02121a8a8d9c2fd06d946c601f815f0105467e2c88401233d46be2ae85930be146b60e881f2a357014c1d7841707b546a612385f0a34f18fc20b85f0a33f01448cf51a5871e19141c951a38486186c8d0c41b0be1467e103802f07bd46760b181caa337014c2008082a3333f7c3268fcea32f0c6c1a9519581de072a056c03d015920b62f08587105a217c40f478f90b21e3a8c9c22300a207441035191854e1f86028822504111f1642b87e08f031f1442f8780a31f18443598702a31b1ba43648714a317102c0415189a30a1bdc8c3c85b0e7a1f0c42183610bba1a3a8c2c5cf0baa1a3c1b0884710a61f1a8c1c107024546063238490a2ff13148a6851922fb10941ee517b90d61f0a8bcc6a10a3145de1288253227344e428c5175a152349421990ac84bf181c12f51738dd218c411e871322aa0d928b8c343073945be17e8330a2db06c415681ae8aef156c2bb516b8bce1c228b4c76f10961d628b3c6930a2d459611d8364a2c721d43ebc39f0e771cec3eb41a5825606928b0c6f50baa0d828afc4c522bb1084288515b884214628acc6af0c0a1bc28abc6c90e214556436915390be1f1212fc09f04bd454617a8360a29f101c2e447f18eaa215c3f8514d8842452e262851886af217c416435586ae01f41aa51498d4e180c378436785ee0d9a8a3c6ab069e1b7a8a2c2c30c620e6c38791438f9e21ce43588688e731ce44395141813e062a89fc4c50a2144f617b8360a277145c89cc4cb099a00c289bc3af07c544d603b807d05dd170e11e823b155117062e080810b85) (ReplayFast.packedGroup 6 0x4d5e0f78578a6ab07ec14c4ac98c0a2b229a9d1f325654d4636a8598a69f1b340fd92b324af495c19c534d85fa0dba8bfc63322fd4d2e2ce8598a693204436f53478d4e30929a2c7430eb14d0e2f78286a6830bdc1b1533f82b604ea99ec61303e54cee1138208a67316742bc533785860e6a99ac16306b54cce0b48362a6630bf4196532f8da61c9a389c5310e254cb613d85f0a657055c09a532983de4c9e30a857ea64b0de438453238c8e17c21b6c24706d94c8617e86a2a4cf09341cb449fa4ce127a98fc86d0e6e1bda98ec5fd0d5a1bda98dc095019d4c6612391b2a62f0244056531589e614dc24453138d7a1c42971c41b25c54c461ec8488a61f0eb41e0530d8da218f438f47fd8c0a471a270c7fd09c14c2e3ec87f4a613425426d8ecea60f02dc6ed5305a3a6471a981c3a907b54c068e392ffa4aa0d8a93fc52924fd4bf631e86d107fe4bee2068596a5f308a410152f7813e33da97ac3b90fbe018a979c6110d661c02978c8510db64bbe409884c877f184c1df8576a5db093415f52eb8e6e213a8c4c41323114ba60ac8134895f12bc2a952e78d52168436e52e5846a172215ec2bb057a092c10352dd849a0db296dc10902414b0e9619070a2cb459489952bb8e661d5a945c76b0e694a062928700a4ff185c380526f8bca1c0292fc645245549663228724a48b180c37b51ff884249628e6c0ed019946fe321922aa32f17a438f51898dce08f48ff518581d603328bfc2391051122e2f4848aa2cb429436c912aa2c30ea41ef51518c861c7a8a2c04b25b921ae373918890bf1b9c8b04859809a4b6a42bc01d24fd17462e8918490a71ba48a2429d8ab20a72428c6cb2489212e31891cc9093014c8bf47158ab21c52421c183257520fe3759150907b011c94048358ab24a2a419c23124dd20c63759164905f00e492f46f58dce1bd2413c04f237d2076116919686cb1bac1b245678aae159a08ac037022916162ac858483bf00e40ef41e1807207820eec03903b90ee601d83b8877700ec1dd40a5806a0292050c0350141028e01a80a2814f00d4053412d808e04b208cc037023102e602280b8817b011405e40bb808a02ea0fec04903f9046e01b811a822f00dc08b43d380960f4a1eac04b07a90f4602583d08e231ba438845878ab2161a3d0c85f0f41205642f88148e9321ac3a4481390d620723dcc86b0f711f7641a87dc8f3720d43cd4793906a1e4a3a8c8350ea11fde41a88268f5f20d43d7475b906a1d6a3f2c8350fed1f8e41a87e48027212c00947db90961f6a3ccc84b0f311dbe425876e8ec7212c3b147d990961f8a3e0c7d90f811ede3ec87b68f4b1f643d247eb90261faa3bfc8130efd20a641f8830902f20fc41e481190a621423dac8530f69202e42988168f9b1f3440547df8f9a1f7a404c7cd10511fee3e688088ff31f343fc47e78f9a1f9a3d8c8110f611e76408879c8f2b20443ca473390b21cca3bcc8590ef1130e42b84c28f2f215c3cb468f90921a3a3a4c8430d1d178641985e08e8f20bc2f044c38ff6130a031c74900c51d063a380628e7f1d0403147358e7e018a009c73500251cce39980128e271ba438943638dd60d8a37bc6e70ded452637391488ad3155c2b4517d80a645f223dc05308f54b3e02692cea36b013c8da52938aba4a4a783c4a91e0d4ae630692b8a4c3014c93052638486498a91cc64524711636112858ca37b01448de52038ab6480a8ddc053237547e612391f8a3af191c8eb51f18c5e47c28d6c2232359467e114919e84070144101420580a20812103c051040d082e028820a87bf014c1ef43e380a60f8a1eec05307b90f6e02983da87c3014c1f0513780a644da104c051041107ce02081f2816300f405840af807a02ba0ebc56103ad048e01f8122823f00fc08f40cb809a032a067c04d019d166e2ae859aa30700fc8c14137809e04da09cc04f027104f6027813c8277013c09d40cd809a0332063c04d018d032602680c8816700f40594121807e048209ac04f0269049601f81248af3156c2bc457d8ab615f22ccc55d0b31165e2ae859683e301040f841f7808207da0fac04103e90f0e02183c28783010c1e043c780860f1a1e2c0430789456637391588af7156c2bd457f8ab615fa968c04d25a14a663079298a403014490052e38a46144296ec0e525b94b8607080e51f294b7e09583491d9d4b761f484a2a5b7031c04a92d9812e17c296bc063022a1d843a052d59e3e3e040c98db4a5a73bf489684d922652bde0958efc8fdf1fbc16582d115551fbe5a682c315ed131e26384c900611ce67d6907f0732413a38ac6290b0d11de374862f08ee1c5439c87eea5a303b423e92ce88f711ec8be52cf812e0322966c04d00a20ae2965d2cb0a5614c454352cb94de4b262978bf6a58f18040ed825aa58b014c27a52c3a14a0e647ee52c18356154a95fcf2b02ee345295ece5702ea3cea5a5c6310c522d2a93fc029084649fa95dc1750302338a783c639082e12326adcd83191605ec6ad4d9f9b3e3a940ce8f069b473c34755819d1b454ae631c84a90ced4ace2ac862d0d9a4aca95bc6ad047a1f0a95ac59d0ce54ace0fd85868f8718c4343c6e70d0d1cf639e87c2a5631ab42fe91c68f4720fc3d14c6382f6318a957c3cf20514ab677f8e1f02f633aa955c639095a123a954d1430739)) (q (ReplayFast.packedGroup 6 0x53be0258de718b253d427794ef0096379c62c94f5009236d42ca86a30762519c27781b929e204e46e7807f073253dc1ed85531b7e0804256939689df13bc27886a2a9eb01246da94f503aa53dc9e58dcea9ef0e646df91b91bb553d611282271b7e0e646e754f38f0a1d8408a54f182b2514c09c8301021e1a8aa77c0491b6a012c6f391611bc6464c8cf8daf0afa37e42b2894aa9db089c10354eb820e055409c54e983a207c2a73c0f1015907d60fa8333045e166297cc59b25f2165aa72c57f045e15daa71c61b051151ee354947aa00334ac80082572095538607880f908b9196e333865b0be1537e027804d036d536e8fe94daa9bb106c2918514a9b70dd48bbc5ef22ed4d269258349269221baa3ad4751099527e396949ea9b31d6c3be467b8c160de49bd46798cf6178c33c54d78c1a12d433848518ab22142a6ac157026d534e39b942ca9a31ff48f391f4a99f1bdc97586da8b5b086c2d652f18c4a15642d292f0a99b056409d48139026216aa65c863102e193aa64c1f9252d531e98291d8a98b51e442d54c387b21b5427954c1a29617bc1ba54bfa60a1c32a5ec737238d52ee2d586daa973185c2938708a34f15748d354b78f9621d48ec54b58836452aa59c421091152c611582e4a95f1d3c05054ad8db652ae9778584a95347642ed9252a94f1b74a52c8111075528e168825aa3eb17ec8fa54a1838e142c2a9549f8c6e48aaa4ec42f04b9526e415879e90374ef48ec47eb909e1b72257c1c9095d159e2b3843b0fd6206aa4cc72f24fd4a063979280a92f188c9fa5495879e47c429588710fda11caa49c34910d25246947839aa91f0b441cd548d846a0d6aa36c6230d7a16aca3691d8a483129c920548b884a0f0aa44c12b1d6151dea3b8870a90f17dc27c851b0a3a2c54a42c41b0a29520e0dd916323b152062fb84f8a8ff07bc30a8282a7c74f8c437547d8b5615a440a86dca8f716ac2b34815902a213a9c3c819270d51e643991d8a8ef205c328547590e61c32a39d1e50e1951c626286a2a6af18549ab546f8a36457aa36d1e50c9d131e0bf819d280504be0158025025e131aa35c10928b151a609c9467821e04343515465811e039c05680af27f2031ca31c4170c8e4dcaa30c641056d517e07f811888c7178c2f4845c88b7118c2f2845aa8bb115c22485f08f17038c3c5849ca8b70c0c12883728fbf0f9c1d381170fbe0ee2a2cc15d023d515e30a8578a8ab0014051545382b2089c1ac5451806a037c39a544f8ad6112c1e1544d8bce17bc22f544b8c12171aa24c6b70afd123e3f387748917122c2474ee78096011c773478f8c7a1c9a3c6c7410f620b5a2d6c0490072073c3c781fd0f2e1e3439a85ad03bd511e7cf94471d614e5e03e9396a88f0cdc7c0544588020f82a21c645071a1c92a20c5e30bd2117a9b9c61b26e51f7e3ef8768a87f058c40e53fb82024feaa1ed17b28771f3c1ce54398c9a44ca3c7c0390b4e167c3c7543782ce0d6aa1ac4c509e51f5e3eb8840a867041c08f51e98bee47a2a18c08105d950be8b8921d285b17dca15c6af238d50a62f285ef0505509e30c86b50e11509622284510be1508e10c8039008e051491d54218836117aa0fc029015d507607f8116a837045c9d3883ca83308bc0158109064e15c40fa54178446080aa0ac5730b95003608a800d0141504e2758138a82316442e4540f8ae60f12a06c10102f6045aa05c75b101d50261ee94078daa13daa02c7950ecd500e04380bb014650069398756a7ff0ea41e053fd820605bc096876f0ef54fee04480a10e9705bc3bb874aa7f3023c07380c886c321cc8bd8360a7ef1f443e7915310e60d829fac6eb27e620a43e4887106c14fce342868b27e347649f7d15524a547a68f486f6a7db0bcc1a1830ca7d7065c0a193db02061d643b7812ca47f010c91f53e9872203141c953e7a4aa21a29f2c6c30db94f8e40886dca7c31ac43548b70a7bf17348ec5289a512159a9eec0d701aa3e1a9edc08b01754f6607180d91b2d128601b803b007238d224dc49b00be12829ebc63909194f560af8330a7a703ac1568858a7a301fc040835aa78301e49e053cf898a13da9e6c6bf0d4e1b7442a884f10461cdc2c285cd238d4f2e0ac835aa79330b49e3c6ab16e9131e26384f6a78b1b1490491f310694f0e34d86a109ed4f0603b835aa77f08f414d516187f645829dec81110dd4eee0e781dca7730ab407582e4a4cf0bf41b9926706dd4ede0b08124a76b091c1b853b38d2a0dca0c6c09f03194ec6209917ea75f0c141b953ad81de02ca9d5c15702754ea607480cca74f1d843b653a58c621c329d1c19d1b394e863da830e8e071ad41bc82fd0e06179c1b9539f843648ea9cec6a70de54e6e3a88764a7330bd41b1539780ee0bb29cac12b0d9e4e3a9c9c0df094a49d405253918c0613e29c7c343271b0bcc19d538b8bd60dd29b6c6bd26d94e2603b811ea70f07642b453858c7e1b541ec8596a70710342e5538183b61ac42b4537f85e6211a9bec63123194dee35a8702a6f31afc42353778baa1bda9bac243050d4dce12185f09593180c56453718c8a0e24393536f86921b7a906d20d0be14db637b936ba3a61c429b4c6d50d454d9e2539365882e4c4631f9310a6c7184c9b0c6b70aed4d7e0478030a6bb1abc5b7535b83de0ca29acc1550269) (ReplayFast.packedGroup 6 0x4deab0fd40b0b2d58761a48852ac3717342ea93f0ac33090c97c5617816e18cc298870d10e21eac3f6829f0bbe11e2b0ac4ed027154ee0af953aac270fd40728734ac2303cc059560f88121432ad4c4072b5154eea9d957aac1b00ac09c560b808e051c3a1536183e24d840f95609839e077ab03c63905d9581607580cb2a8e4b6205ec0110179580e2c883dcac0304040a6817d022d57fe237849cabfb08840a98742ab77183c33a47db82a656ea1dcc03b0fb61d0c00583b88fe31fc424e44918bd617bc24855fb856217c2afcc0ed0195462e119918a88ff162c23f83dcab6b03ccada55f785fe00c2afac44b0aea0f0aaf9c02f03e5505e0e89416a4db055c936526b85ee0cfc9359252abe3183420b8f072bdf0a94af6c0eb10b110ee209843aabd70b443fe95e9a3ce194aaf3c2cb0ca15796322871f0d2e17c2af1c15d03955786313829aabbf1a4c3844daf8c2236baaeed1b30d6a45aaaedc86d22a64d02aead5d508b157660f381d6abaf1a9ca5f55d58c3602b422d55d38c6a165aae8c1db1fcd573e0b787770ebd57361f783a708d6561aa0ec1412839572e91d8805900a1412ae4c6090af118fe1ed863f07bd571e1d39590ab8b11acac855c380fa01e40e555c1a84a02baadfc03b07de48eaadec3ff0105131e21b84c6ab771b6428355b987fa12041ed55b788521272adac44d015d56ce0c781caab6348ecad7c7890389549e0799526851706740b742818502179c14555ad8f0a0712ad5c30706a956a62b985c6ab4f164410354f3a9e60712ad2c17b2b25568e20383c4ab4310041ef559f88a602baacec1672b371034286559981de02baacbc0ef0159502e1d483fb078114d606c846f0176502c29a559581be10cc05155938112028aac8c3e907a149de0a1819124ee04b2ac7c2350105500e069843308de500aac6c08701a602eaac5c3ff07b5551607f9544ab13023c07380aeab0f137c1e85585a7f20e1ca8b5169845e466a45bd1692ad522d645b88b50105560e3218724ab03137caa4557f846a0d72abec017003e020aabdc109023d55e61f4846b09390036939800caaef10e4051557588a60f02ab9c04b074e4bd2191c121062a0c8c351463f8c7e1662ab8c091012617c2ab7c573078553a6237819b0175503e203940e8447088ca74556d833a0a4c05c556b833a4f6aa99c0372a6555a601b814d07ea54caab3c1a728c953ee30794faaacb039c0565563807a03bc041556188fa120c2f8555f8c861c9aaaec38d0405556e35391c6aab308ec1b055578d920d0c93291d8a84f0df4a134485875a0f1a157c485090e17c2152c2a5055e17c2aaac10102fa1f7aaa9c4db0259504612b80a484c301f403f941084b309642ea8260a82b101ca0a539f8072051c02383f9273d5546080817d12f705344bd8116aa9f00a4065554d82c2047aaa5c027018d078610781cf03c155260a080ff033e05f4a0d5547812a0a940655545830646de0e291b7022d462e07c918aaa870aa41029541804e032aa9fc03b07e248eaa9ec08b017154ee19194f6aa731a748ad53eb81aa4faaa9bc5a5182554d62cf8bdcaa6748ec3b28116aa63039c04780c6aa5f010401e8288aa5b036ca95c089014131ce63c839918e550ce0aa9432aa530e34393456f874e15baa93c44f015d4f561aa93d506b554969de92088237046c39f55238e861cfc3a7800d8ec2003208dc76102355486075951f855a0bb2a8ec01d00ce02baa8dc23106b55466a80811eaa2f023c06555158a4a1c22a89c77102591d3606d80890e99544603c807706b9543e03f808106b951b62fa946caa1b055c0d481caaa1705740925509982e167c60f5507825a4a14281456f89ae15baa82c0d32475540e0bb80db011206443a6c0a10e9a0712a80c025015d53fe0a1812ca9fb02bc0128120a9f70b8c33b529b8d9a4acc0fd929aa9f3100c1e154f782be0492a7ac9fd282727ec2cf89f886c721b48a98362a6af081c15b530b8f2e1cd2947c2db072148de2f6869d0a3137c63e487ab26a9378e39492309b5f1acc3844c5990d24a3c1cf49058c461af48ec47dd8d6e4d5a02bc04700ae36023a2c7450a0515be1fa846b07a24c2c24e43bb866653a4193c6150aed0c860ad941280af31640258de7064213ac6f887dd00ae378c4a586b70ade53e46fc4057864e35ac0258de7064213ac6f884cf009236d402b89050776158c1998daf0616514c6e74057899e001c02a8057060e04644bdc7690ff6140a193c7dd0096379c19084eb1be231640248db523060c9c19186b71b5e373c4a58de312f637e4114923692f71b642b2897a92970ea41e247dd8096379c19084eb1be2133c0248db507ae10041fd91931bf2378c6d785650777002c02a80570a060eec3ee8804864301246da804b1bce467c6fc94f51be20c8403f808112ba1b641ad8dce864353d46f8804b1bce01246da919f1bf20c8409c815929ed0c8662c802d29f21adc1e28de312ba252c36c85651b9e0c846d754f9809236d4a2994f79b9e1b644ae54f58096379c0ad94ef87fe143262cc0491b6a012c6f38c5929de056c27583ff027200b4a33859507bd53c6210848ca9df53bc6d48157009236d40258de718b253d42ca946729e153d60248db50096379c62c94f5005a00ac086820709de02041ef54f582ae53c609a81a91bb5))) (q (q (ReplayFast.packedGroup 6 0x5cd63129726ae67191c21085f0ae630e647d5572f8c8e1222b96cd1d0862346ab95c07f00fa172ab94c7a304b95c9e24a864eae4b454cb8a8844ae4705d479a410b8216144ab90c38d0f1d5c7e17b834929215c763658846a6971eac40b82990ca207e49a55491847a0b2ca489252ae3716743ee547b85fe51eab8cc63d0da21662b8bc6432d995c562ee913cae2710141e05711a92244f2b87cfdb1b4e068c757547b848a51eab86c5e50bde0a22b66c4172d995c2e1d696f2a6e7090c9b996b2ae1306ecb83c2d118b14dce30d82430ab64ca40f79372ad67156c30a93292d665bcab82c2d129255c0e0dd943d26810806125820103ad5c06020803d05015bfe31e8598adfb07e42cc56fb891a1044414442b8856194ab78d4492de215e2b7cc34907395bde1d696f0adeb502ca2444b189620f12b79d3290fba5bc620383c0addf129c20b845ea13342642198d1ea34318348d0537f8d864dfab76c19b1f255bae36a9292add354448ce56e7813e181c12e56e586920e6ab71c07d00ee0b92b70ce5f1a5206047d356df9f163bfc0cf8e9cadbb181c4144d9b9b363a840d18fa8adb710dc25256d9830e3e9ab6bca97059629026e8cdd11db2066c6b94dd18332065c6e8562dac5a3e6c74f81a31b31532636194c8ac5b58b4765819b1ae15b567808f9b033e3a7ab69c24705fa0ddc1b9531986ee4c62913c625244d5b461a492ef83f64bbab67c5a50ca12dfe1a4834316fd5b36253848cad97467403c9334ad8745dcb6156c98a26145435096c78bde0dcab62c5ab189549461ba85eb0bde4942722c6990a3111567228f2702f63442223c44708aa17c2b61d1fd06e55b067988d1d02ee3e52b5fcf351f3205dc68f56bda72e5a52b5dc525284d51f62fa947cad7355c405756b78eaa584ab5ac417241d5ace1d585f0ad4303c4059569f8bc617a422c43c787560f1a8b5d16b06e52be657c969f03065a82b58c6270ca15abe0f480309a17342c7c256ad87560f02b55c3872365342e68581771e455aa603187f909395a9e2bc857d07f60ea430983c0ad4b01ecb51c07f03955a86b4f817d1dfd5a7e70681791c3d2d3e2ce81d90af12be67c48e4502ea3c9a556cb4f155a2be2b4ece531e6a05ec68f4b8186920d0c5c0569b8102143297dc50d29de4beab4cc69b0d421c9c2f48518a95752ac36e56978926116a89ad1352d2b03d40e54b4f85a20b0c5a756938102081ab48d40b0aee1004b465219a43217bc28a4aad85962ab2b47c3c12d1b53942e48576a5df1afc31085a50b0e4bbc36e568b9022595ab44c5fb04b95a1ea529656ad0b0d6c197568381d60bbab40c57f29ca07c2b3fc8230b1159f635e86c7181959ee2979228a41f191c9075679849a0e1c1ba5677882e1834783956508bd4e1e2d586a90bea51dc48282c110e24e1c14156758c1e19dab39c23d05ee07ecb38c339053259be3d587beacdb167432851b3849a46cab35c2cb28ed59a60838136accf1ab4b3394a52cc5599e2d595d6accb1b24439917b23b2176c89e56638b56595a919c601246559860bb839e90bb1a84180885c868f21d439d886f0f7a0d1c1ce81430675597e35e86a70fa21f3c39b887327be471a919c2c32466490aaebc6272bad59762898515099a596e2138030acb3132c2128510acaf1b0cb1256558836478ab29c04100e600fc038835b065151ee0f281d6903317d42d58819102e51ec218864eaca316ac9f1d3e31209593e11a85caa8ef188c2fa89050b5651dab26c62305a2555ab25c60b0c322b7ab24c2c304724b1ab23c34320e9591611e92b124aa44f2b21c5a1256559068e3885b22f61b2489e85db298d58fe31d824305b6183c15b8333050558f6121860f0be158ee20083daac731ac42d593e4a437183c210921aa94f17fc3008ac6a45b17fc2fa8bc48e0f149438385e524594e06a538650902b180435885ab27ca20549c05637a7ca1e969de8904858b08e41629159258e1e94433527d897649f2affd42b24aa20fa999c2f5266554de2d59536a7cb0d149f2531f8bee4c7a8dbc149236d55160a19544aae70f9cab9432382be0c8a9a4c6bd26914bc636592f0a96f1b24a5b55fd87ea57faaf5c3f92bf9579e2fb95eaabaf17dcaf35277820649da29ac08b0a6955b635e95d6898f03642635495811655b23a6c1770e9904be038812ea6b3041c9ac53f38c5e52522ebc5d727e558d631191ea8fb70fe43ed526d809e49b2a08c0dd282153a606c94e8aaa7051caa955038286540aaa1c0eb2a854b9e35f92e6ac2b056cb0a55a9845e56a2b01c4012c05513e205944e88ff100423f55f5880657d2aeec3792bb956160739584a82b08bca0a556f880e55baad3c2292b4d55d62029574ac671b4c9b853bb841e4eeaa3dc5f528f554b60bb952c90a318ac42853dd81b24f729ecc0e527b12b262fb8ac88e2b1b1438a483d828220f241ac6c510690d9e3758366aacb023cab2554781d6551a02bc04500ad252e1fd894aaa2f039ca8b478f8da21e3a994c6b726514c0e1fd930288f70ff423d51bb87f646ea8d6c041235958c632380c5057d52dea5b913cac5f0b2cb11562d832e06646e6562b85964a7ca16531fa63e47aaafbc3012bed58a698291eaac4f0604725562586921b729b9d373088e0a12b11d491107d4dd616d9374ac4306ec1ce537b86fa) (ReplayFast.packedGroup 6 0x14ac6a848079002201c355835516de270c48283492cca21b43e79153073a4d040bc8525049e42840b98b650a562da212fc8690f921e8c11d94b70c46187c40088070d561aa417b86c30bba1ef49f888c716de08ec36182f7165a30544fe834929261844b818339058229e40fc96b5018a2f1415c825f09220764b7a48c7847652dc317862317d2200630588070d4a4a02339c60b0e5e470a261c72f0ce5000e28187451002000c2614807900e231a3cec79d0f2a07f497381de918f1b0c17b97b10bba20443de93f1118e232c1be915715be2a8c1a4936f2cae0cec19c97430b3a13540fc8add302a2b628abc6c305ee5ec426085dd102208ec43494b70f96188c314862f10ea30745f4915726de134427e94c31815232e3618aff16de0d249b7965706760ce4ba1859d09aa07e45b6981516d1231ec12864905ee1b0c2ee88110f7a4fc495a837d134e231c46583492cca4dbcb2b833b06721f3c1fc8215028e0e6cb40839ca56b182c1aa8ab10e5e4ad2c12d827304960a6305872f0e01609612a9824900f1b0c17b97b10bba20443de87b527e20d149f2830f061a1b7c19d8339042a03fc0a083f909aa073c281897b100e20043ce876b03fa04b431497ecb04f1ad43059280a56b1c2c1af83492cca422442683912cae18ec16d92b4b04b0d7c1bf443b892610ea937c5130a2a1a4c9375823895a1542592c6311649608617b97bab03f345c7c881771e59607612182b8b03709c40b3854eb03317942f48672b02f562415c58158daa19042cc42718a9e583c2a8426384c609c42f85813884e02ba592c62f16490f5e2dc86d50c6a0f5c2cb547f846e0b04a3f581190ba453a9c6c34527195f3ebe7922ab01f1824b57c6b72d5d603634c871eb01705a4980514f8aba453ac04c52722cf459c38058078c6a1b542db8596a743007c9d05805884239148a858038c1e19cab7fc59d03f25bfab7ec63d0da25bf2c00c7b506195f562fb86f6a74301a40905369a74221828a7c4c526d107be99496f30fba07bc8a7802900f208ccbea57ff847652dabfec1fb0f8e1ef419c561f8c161accb0f567fa8ce04f23ffd67f0ffd5fee92297f9a3a647c29bbd1530e6e4ddc92957f78c464c7abfac23d2fcd5b76375823b08265b72bf9d71b25655fc61148208a98347f4a6057efa2aa24129f8c631047a4fc2bf6c16906c64762bf5c0b5057d5fa699785e9227d5f9e319841310555f962f582868aef18242bb57e38c1e0a12bf0c4c10a254f7e9ef86f6acb75964b2d8510a95321cc8bd94a8afbf18bc298870c8b1318a42c447c3847618143e15543844a550abeec0e901915f6e11282e8afb318f42f857d7837206c2beac0af050112161e384850a315f4e89f85e924555f4686590d50db241fabe7c5e922955de633b84132ef15f3636986a2af975e9c8d2922aaf9355643cf57c7869e1af442956afaf065aba18bc3170d454d5611c82c326a95b1eb63914aaf8b18c4bd757c3898a5ddebbb914a9cbb05d472e57c1ac2253c2bdfc62f08264fd2b34c6052c814cde90e933682ab0554b3453e7a7ce1ff2bdec7372489587e31a85b72c3e15dabd8c6e92f615eeeb0d9640ae0705a4b8157258dd65c9228bc63123b1092e924824b0a2d5ee64398904af6f188c2fb94c6af6b0d3c1ce57b38c76468a2eec7c70bb95ec62eb868f108e1f2c2eec86f2951175e2ee85d6a44b18ec91257af8c0a531a052c08701a60292b1ec63b2c795eb611282e4abe357c495c57ab8c5e531abd4c64524495e9e3698722a86301eca1857a58c8a468abd1cfd91cfe06046a957a1869e58aabcfc1bb06921bccbced21d07395dcebb98374af370e2c92857998e765e5e1a49620acef12a4b3b57958b6e19d2bc9c6d32429092e26584cd049617c2bc8c4a9082e1172bc7c1d90d664ce2945d28b02595e361c6955ea3670de48d952dd87124b72bc5c63d0b2d5ac616596b0af131b4ca94578585965e12bc3c34f2c5d5e163138652af07010c020857ead5f5abcb7851b3871246caa94c6452a514dbe361936ea9e705d4a7954218a465082b94c6050ffa0b0c11c972910c55e06256920ea6f315649bc577f8c760e5abbec23905865b9abbdd57101615de6249843ea30f0d24b2b839b0b3a0b0433a44b188be12c423045d18dce0bdc36785d1230e471abbbc85d2eeb17b43515773848e0e1242ec2ff10b95dc6afb86a2aedf05a49a0576d9f521504866437186ea0dc417e8384aed70fdc3a1576982f633d2bb3c64709195ad625396b4aecb104c4145763833a37ca8c4c6030c664622bb0c46b0b094d169ed814f26895d7e1a1830e8f371e6c3c4566184760b4441896612d115d7602880530b355d6e2f78284aeb30b2c3138367277e064c1cf56cf8c425b3ababc1d903ad5d560408204aea71adc99042018c42169435f858683d307a41004b5996b21f745c957518da650d2a47c7fd243a523aba7d2eb28595d362fb930ba6165d0aba5c6150af55d261598598a617213c39b955a85f30cec19e82f900924c2c0fe57478c2615daba2c101022953ce080814929e55d0e2d286bf0db95d06309857aae7f0b2c1cd534587ee4d12b8ec5592e395cf603b9500ae770424091424f88421452125c24f049600c2b9cc49508755cde210920e81f705d41ce40bf817e03eab40c1c30f190ef601783bd2d01)) (q (ReplayFast.packedGroup 6 0x189c5935509aa6e5422c2fcc27185616ac60c585d90c6616e40b95d68a23146c34986910a2217a43934c478b4a167c62358598c861222c2bc52f0d8e1c32c2ac3ff07bd614e1658796b0a30d3c9549312b09f03d4177539ba7365072c26d1e72f09612e31182d1290561261a7839aab1f102cac75847869e1aac36e53e588424f92c22c2d10f2d4606918869925c512ae062920f230212ac1ef58438d7a1c32c20c6c9307960fe8e98516b07b180ca63583b90e6145ac0bc85b10e6484a93fc72b24fd6006b2f93df230d5686246841f2b415f863f68478ac0f021c05c55ed81d657b4b0380cc969f1aac3da881127da2d3c8ab579d833e3b22bc7c30506e95de63b28118ae4b183425a8674a7935e7495853238cb255c291ad80110c125a625486392469259612693228ee716748ed46e18c76090c16d9817050d03ee07d830e83870d24b8182f70d8660e4c1b87bb0fa2213c19f833b06720e741cd9657028608440e183f930760006a5d80010e891a3e0018a0312ca30bcbbc8b75279214943b9872f18525e3c0018965185e25a460d86b32f0e186412a834905ee1b0cb92868f0f8e45ec3da87bd10221b843e7830d252e455c280839d038616b2347c6eb2e2a5f843475725800605cc60849698006259461782f70d86598c4279725098214942894965800625a44b2834905ee1b0c353983730721eec3e8884f06760ce41ce839b2cae050c10881c307f21d14c1dc4d50ba15de635a800314065aec572978f292621a4305872f05820b0c3e4870124fe470c59987e90a362f2c5f7863b013e181cbbc582f8c1a60ba422c0ff2a651ede2ce91568d1f1aac34788450f6e213c1868b4f0db960e6353936f109e60de8a98737227a17548e358358716536ab6cc1812db10ef630983bca7af12b49eb55fd81b257f229ac1a10a69525606b9494825f01a409756818c125a02ba9c55b2ea516263628588af231834bc851978e56465ac19c0790b955e3e0018c292e0a2b92370c7b510220c34bc786e0affb0bdcbfe92a6a32f1494c18870122ce1a448cb58318bc6179492dd25b0e3d4dce31d82db26e55e2e368978ab013106c30b9808b05f12d433b582d880a143222fc49308bd60ae38f91a50e454bfe03f92feb04f505cb53582583a6082ac0ac6b524fd5ec615397acaf031844bc1564b8b6e15eaa8ac5a529954c46262842122be530c29b9310a8ff02c4213914aa7cb03148c052ff80ee12fa940c5f72601489e98e88132c851dce36182f70ee65f84b924c79a2a6200611e92528f2f17e4913477386921f44427839d26de06e49404347a5fe1bca001c3470006097e21085250a29000e1a380030d864764317890504be1c1c3978be8868f200400186c323b218bc28b8905069228046138b3117da5c0c210978114f904161fc874480070d1c292886d22a621a4001834704be36bc08286a915b504161a3825f020a1c246d7886f10da454c434800310221e5a082c86d22a621a400183470d4a1ad4082877315611e5e56d96632c95041643787bd05ee1b0c1a48339067621b48a9886900060d1c19f88750e7620443da86a50d6a595c9b78ab107f208540a3810480070d1c12f861900061a94a8a477390de20443de86c305ee0d143b94105a7320e6c1ce97b1061e04140709532868f2004436915310d22b8c3cb80030d523062001c86f10221ef417b86c306920ce443a873b073a0e6c0708211067621b48a9934102060d1c2eb833f0dd6595c9b7884707f21354001479786921e5c12f88750e7621b48a9913d28fe0e6a3cbc8750e7621b48a9886f10221ef4438882304be1c2c36182f706be0d54434834906760ce40fc93f1227a4d0483f907518f20e6c1a3839d046e08fc081873107220b040c880e10c761e5c3a682b9038a345c0bc958928ba41e23b9d3e506760ce410a8772af2b0ea41e15765981e04ac53e56f58c46193a8d1c55d0c82468ab40c6352f294f7e427884d0e6e21cc9ef5507976e457c5df520d8c724832a5dc1472a0d0cfe0248047067d1dce43788110dbe21b48a987b526664fc418697b1061e1e7426a877310794dee3019764a56b1bac318823d10511c1635a8704a50313f42a751578d564f925fec6a929752b769f88b2c92c70e440d94423884612324afc61926f51e760e7879c91970d7c1c048c786920cea2eed1d9241218bc5fe42b7848618ec16d82b68b5318ec15c425f84be1b0c17b93f10bba586c3de8801166216a46138623120a52dc438886d10ea177c11d87e922a61cec9a08a0106920d1c1ce9703067606e43a6817914fa049ca6e81af1792031421f8807892a2fb22d4c25f0d860bdc9f888011662257c4b185dd10421ef4385835f0c9218ec1a4966506760ce43e781f907360e741608211028603844038ae305ae1e3412187ad05720adc3cc93e917da18bca5b823f03fa0f2c2d48834900f0d24b3287cf07360b041ce82f70d8617743de833903f20cec12f93f110022cc431d823b10d252dc3e5862f10ea2fb498984ad033229f490780c50bde0ae2400c6c30d4e60823d7c5a510a11e5e10887830f121dac3cb87af03fa0b5c2d288352aa61b8a12fc25f10020bdc36185dd0f7a201c1be8adf134e188c48283492cca5fb4436834706761f3c5149153024e0e749a081b90e9a05e4292824f02e62b3c0d78ad92aca) (q (ReplayFast.packedGroup 6 0x4742bb8c1c30bda109cbb85775aeea1462595c1c3098a1b4cbbb44cb899613342f28b2a90d7109cb57468b8d9a5ff2344c0eb05d91a16344867f0d0a1a2c43556418aba156c2e3563b8d5a59029f7c87323d51a1e343963b0d064fbab1dd1d90cfa1a1a2ccc59b0b320ebcb1d4df19be24a9a128c30304a20dd2a3cc631248661ec3e7867d28f1623e76d81971ba9474631591d0a6731bec99c8650a75f4ebc091582790e6477ab81c1c3008200fc1975685838601cc020803f00e25a129a0c1c3065654ec1984b2b884e106cb574a2585a22892475c6d10c7a5e2cc13859880271d8c009805502291ad6430885b10ce1ef48bd873b268114462d08850867b1b0c17b8349311d070e59586b50bfa23ac19e85110d22070cc3f8ba12e06556a0e1c6910a220cf435a8b2b0bfa556c43087bd10b645ec433873b2e06624c0e185570d264b8cc3f8bc52f722cb2c49d52930fe29e49a0c6c305ee0d249a0988f918e5c9e0c8839cae07218440885112e4e2caa0e1d7030d6a0cf428886a50d22623cc4991510e5a070c4fe5893b0fe2fa2c47cb2b0d6a17f4288955b10c22044b93c6a52cc55c0e35a88eb067a144459586a50d261a445c7915d30fe146c5d097270de51ad635a970316620cf42888b2b0d6e1a9434886c330fe309cc2f83490bea0b2c3139380ae071ad4348833d11d654a42888ba514fa0d24b43d703140152b636083cf0c5652b2475c6b511d61a4419e968730fe309a475d687067a144459586a50d224dc4c3f895712a660d41a488eb266e623cb6989a6b11f4ac4431886710461cecb21979714ee29e4c44c72d261923ae4d988eb11d260d4958979914715a1e34886b5067a4dc42888b2b0b5617d435298892d0e2cc2c44c51116561a94b9392b0b0f71ff490e9242ad0f5a1cb5856c7a6322b1a19ec33d0d6a30bcb63851116561a949589875ad1621828a0d14115c94c563129314afeb18d497c53758c1e4dd2bdcc6eb2fe95eae20d987aad8f2cac28885a1067a308cc3a96c72f560cf428886a50d2a280c28e86f310c6219c3d1873b2f722b94b69833d0a221a3c5d357b9aefa2ccc3479797174e59e453f57ada0ba15947f857ab867a1ad4617576581d60aa4bd656c7867a2f2c59596c70bfa18f428886a50d221c7c3968bc52ab65c9ec478860adf31cecb7c56c78d6a2f22907c73b2c411e9635e87a4a38b000c5cf4bfda38a483a3d2c7a517f952b62d094acaa4b5494b2b53b1af72216a98ac5ab2e4d0cf6c4a833d16564c542fe85110d7a1a94c498b2b262a17f428886bd0d4a5eaa19ed895262a4ec459585fd0a221af4352833d2f56298a19ed895262a144419e853130da279a9e2d79713f94ec6c4a93150d2a59e459585fd0a221af435298892f562e3a98ac5110d6a1a549d8931514fa59e4bb25315a762144419e8b2b0d6a1a4c348852f0a62303c5f6915d08424c443238c210b424f141e49314a763144435e86b51662145c4388b2b30ea2f242ff833d0dd2155c34a989517da4ec4209852b256a303c5d283772d8d6256349915ab1272c6cc45c631298d529ea5385430a8a3f72a53d1230a8e3f2a9d8c55717922cc4a538ae327622fb2c41c6bd31150cf6c41833c90970d2499b433d8a22000c19e86bd16561ad435286950d222e941a493132ca221bc61388112cae4b9c2ce8c21252607e4b3c8b312da6212c571589180062e5a403c8071791623e4089662ac2f089c9e545978c6a5bac2cb81f92c2d622e9b592b089e71a4c34884f2a7af10849eb576580062e9219ed883311621bc3de88110d6a144435e8b2b0d4a1a4c348966326920d24b2b8c2709fa4b9c2ce8c21252607e419e812709ee5d92c46c6230c622cb2c41cb2b3106622e9898510ac2f0f24b0b588980061442c42c23906ad62064ff851d178d1ffe9048b9e8a2362045d189ff310a1ffc2888b2b0bfa1a9434a851d2562216c439988914f659e49098b2eb1131c4cb3d86ef17d63034c43d311183d6216c3a8bc6b107306443642bb85820aeac40c7ff165617f435296410a2330b4288869130ff1cb4918587d8d261a4427d587b8a4611623ffc6b51855138e3ff84e28a23144461286230d922cac35a8c2b0bfa1a94a6358798b3e2a42c3bc85b309b21ccb1a4511b0ea1ad46158c2d0a221a4c53d915b178e309459585fd0d4a1a445f5984d165e4dc45d182f7260205a44ff584d892a27fc28e9821b09a49128c4c51d23115d8607c84be8a2330b459586b70d6a1a943489529185630945978627059659145d1838b0a221e3ca8491e8adff5d843274c198e6e4ac2595cb2b0d6e305a609c6c930412cae60c86b70d4a1a44c3b8b2b0d860d24c3c8c1b30f62e7417b98372ffa1eec4278c1306725bfcb2b587b8d6e1a9460c987716560d2499b8adb30f2306c3499319071629d44fc97970fa21cdc8a492e317814cde99b87fcb0f31adcc3b8b2b18321b0c35280030c622e74bd796d315b5468631d91a0b0ef1adc60c869530ee306c0018b9d2cf227e4c368a74b0ef1adc348864506921c9c9b8838d173a29d4b8189f8b0eb1a4c9715873ae6e14f48ae5799af32219ac38c3ef0945162602580490b1161be90e9620b0db06ecc35c34930d3597c1ce58678d7e17dc2d294ceb0cb17dc10088130ded306635b86b51831618e2a08d54b0c30e2c39155378c4a) (ReplayFast.packedGroup 6 0x18248d68eb304fa333477383fd0cce197cbca8ebf1df23b8c12b8565119d15ae0228d7d1dce15ac776870d81da63ca2b5c56b1df20f64448456b8e1a1a2413e8ccd31f20a7c0228d7d00923adc114856b0ada3b8c7598433118a095c75f80eb05d12246344827d199a2354498809f11211c36344827d199a012475b8ee7235a24847598ef907b225dc49885650e1a5e54771468984fa333414f80491d6e3b9c30d860f0c2a248477c868907fa1c3477683d912611a2614f86150c1e186c0228d7d1dce5e5477186891dda03b4c7846899dce012475b829f0c1e18544908ef90c3609f466683d9086624c213ed8f9053e01146be80491d6e3b9ca8b84811dda23d430d827d0c1e185475989211df20f643448976924308a420085910b8923d602295651af91c361fe83fb1dda10cc77146898aca164e771848787f65e5214fc0451afa012475b98f7008a35f414f80ed1dda039c66680eb1d7e01e40248eb71dce080c104941703a6164c2c88eb3050a3be433a825707b2235214fc0451afa012475b8ee718c263e4baa82af03a60a7c10143d98d12193475f429f9dce012475b98250b223be40228d7d31f25d541ec859518c20abc11b848710b2120477682251d7e19d432688f512da1b3c14f8985242a49ac490429f808a0124318829f23821c32c12cee700923adcc7c80451afa5d546309825055d5d560658029004e025404b91af2eaa0f72c7cc0451afa012475b98f785663b7ac7ac3052cf11a2632480491d6e01146be82a9044a1a22c79c3fd31e3120425f554f81da0ff4240954f07b9550e15482af2a86164cb025505806a0114a8258ef81b256fac76d3b731d7070cabd58e98006287ac73c267262d4d7e40b96b1136543c69af90f708da43c29afc47108de43b22b0c2730709157e01e85610abe4d7ac72c4d90206067ca5d58e380b6017c09687710fc60f42c70c3e92475637e1f6923ab1bb05dc93b473f8e7e49ccc6dc1772b2563660c898d4b1af136c3a258d5820652ea8d8c2352361634e3a880a0b1a303dc0e54845828221129fec4df27f9320e07795e2990317f4356920a98e7320c6398c80a8035004050535f809a4d7ac67cb9f17560f3c5ca444f889e5842900c185028607122ffc225055248022b3c5ff0acd6336074919cb197037c39f58c981c6071296bc0ff25ad631e13982e6b18b458c90458c38b42167c61258c1809a014415f58bf8ca2479c8e458bd8356072a5a9c68f16a562ee34f9678b17303a4af1536982f205d49b44b99973262de3478c04958b2b143478afcace71b343169672b16b2884c59c68f13ad62c623291bab15f2e9cc56c68f185962ae18e94f698bf317c62ec18102ee3172631c34f2c45317e6318c5eb15301cc03782e4b14f055c0e558a5a53e4ac263bc6210c4a2ffa639c64d18ed31a66398c68b14708ac0f958a185e60ce267dd8a11e2605fc67d58a182f20614674589fb13e38bc0c28cb4b13f060cc4f500ba01641c412b8d54b13f061c67d589d8c0a556abb9c7a10f4d0dbebb9836eb1370b0c16888f2b07760ec4265369a6d21bdac4cc6030d4e1694a659244a2373f64887c1771ecd37ce88d8df308da443ac46c06900da1432c42cded08e2442ac33c6a730cd610e891911108da37da5ebc6d3098a2f5abaecd491eb605ec73a565d8c5e610aa3cc63d0da25d729e2c3ff081212229d8c5f72762556a9aed6592cb91f5e16587d72f0945a6302988497d301048b44bdb87fe0c84275802d07b52f3e364929695a7181428b82c3047251e4438886d0f461cdc12e818509f107be5e78ba103de2f6c6148c2715a61494b644b218c620b0caab4ad386f6149461286bd2432093c1b498972cf22b4c2958ae92c3a2cda569c6bd15a658745904bdb984e14940b941ef97422f3c614988d03de4f125ebc04f00a613ea0f7c531296a626cc4e913f0a3607bc5f48bc526224d74301989883df44fc28d82fd229e52d4612934713fa627c5ed86ef0bfa2b245eb837703dd627ebcc9244b13b14c42108be8b13727f43528531296a2fa45e293110c061474c4cc6ef18394f169e28a78aeaf07e4bab588d979e4f14c465897b12e14bc2958a6ab12f2a0c2988bf2b11b30a4605852f14f15e6e1a79620a78b2f3c6148ba1278a537c4a994daa78b2e849e2885b10e60e1cbcd86c7311a4762bcdd79b23b2145c3179896af371af461253c5af3614ac60593c502e55e6ebcd8be8b12f2cdc8a68b20af37093c9e2c51b0de613e49ae86052da62b7a920c61b24812f3ebcd8bcf07162e825e7cba1179e29e48cb824f29ba146c6138c25268e4f14c4ac603178952f6a5e87d0a78b1bdc433873b27892f3e5e79197184d2f3e53c979b17d20e245e786d3229605cc2f484270e3e033c61283490a82255c4fe8953165a2cac0dd80b706aa36625e7cbe90a5a53745e78c252292219c39d9797140d5e6ebcd87e7312a29e42968c0aaf7b5ef440f589597d23916aaf84211c895e6e5d09699ad325e6ac49c4d709b63beac3dc0af0166183cab857eb828e4ff2adec0532b7959be0fd91d1103e454c95347098c321c22997d2472cde0a7a3f3d14b0bd24cba39ec1f92fd50f4e41f873d2c9102f603187430fce1d6405e83d2affb18c434353b38c320dec12393b30e115dde0c98dd8a1b30f3c24a90d89be318b46f851d18d96))))) (q (q (q (ReplayFast.packedGroup 6 0x2314b11485391b2261cb80860f058254bcb298247121a318c492437d80ca0df446c89870c1e230c032803d00821af43e18925048e0ddc142890d0a2e0b041a792648f871af4461863100ca00fc01e8041008608f49f8836127ee145c34182f105ea2134436890d22a64ca4b81836512fa22641a0816907360e7436e82c902ee53cc4c2437d86fa1f0c397837b1186214c160887b1193248c47e86bd069e499428b487b918621de31885d890a7182c80a859d10a6240c46182f5122e4fc2429c8c300ca248c34488fd0d7a1aa41a7983b0db91f0e46b88c307b262a4032893106fa22ec358860b0d7a130e1a7851710de204436e92e70b3a234431a84c286fb230c318837d06f222fc2ecc23d296d16ce1ec806f00e60df4176970088bb010402197408503186c2fb803d0082010c140970d0582118422e851b092657a4bea406587b223a42d987c300ca0b2c2ec47c38d4a1ab448089488bb316cc03285f70c4600f4021921310e25fdc40b851b2d2e194a2eac3d900de00f402080730c36091c17682848b6717540328623125216cc98f45d58d4e256a220c737239101964a985d50c060f640328cf312b623a435e988a80cb253c2ea842907b2019422085d919fa22e22ecc94f0baa10a403284410c0618c42ec88cd123a08e434345d9b02e4ac2032c065002e005400d980e88830bf4b8183410baa0f64019885310ee22e4477887b0f864ac4433873b10c61fa428e809f0d5a180cbd798a5073a176431782cf059a070421f98710881214e17e97030682175446488cd1116214c04f867d2e51232617e97030682629416188c8929f00fc020894f038625dc1bb916e92ef253c02193290baa180c1ec897711be247431886ad2c5125de02193290baa180c1ec8b212c7623ba4a7ccf3118618c4c2085d491870f6447447c387b21af447b45d58f8617544a988c307b201040218c610bfa23a44a4857b12ee16744a78d19a6a64822630c9030d5e245c9828c60922f1af44ad45d58f86254c020804311865124464965306ee245c2ea85cd0bfa52dc48e491787b223a44a492b7122d2c8611e97fc8f871f0c5904cfd91de237c35696688f87070c494890112921ab41ec88e905861f0cc52891706820bf4b814b2187b223a4590890299e71a9c357890a995318244bb4c6187b200f4021851723b2238c317979111c926162ce8ca9194125de02080432c9524ce0fd8bce9187183430788c29263236422588cc925f0b4493296349203010402186130afd23fe932918c910b188c32847b390e61eca422c04320b61bf48214661808e21122d9c51d11090f6633083d912b61a9c47f85b30006245c490890322b2076c1a282f324692026304857a8b6719841ec895b11fe1a9c3fe88670e76218440887bd0c0a1af4146803312020d24b2b936f2dca482c1ce83f902a2087c16785b305f220240238062920319841ec93b112b523fe4ad83d90cc2232494c93b112a50f664978933126224bc47f893312ee0f644618901126525de4bb8916926723fc4978661007a01040218987126e236412192990c360a144c182c112662434994896da8ee25f2499c66111fe236494c803d048624bc49b861b00820a144c186230582555a47fc961125e25b4498807300e223fc183835d03b60104499834f1fe524ce01f803d00820d3c7fe8e3319fa1bf47fc8187110923fe47f89319266240630b803d008624c247fc9852ca623fc30b8900930b19844c288ff06f2000c48849858c2e25dc4c289018cc21aa435e803d00860d24b2889090c765e44480862f23b221bc43a88110e7612d48c349858d52198435e81c306f20d24b289499123d25de001866092db112c4a449318836149c230492f92c2112c3308071007a010402180730d92256c4a486a90006245c490890306b20d14b288953253223240ed8cfd1fee3fcc7fe84390dfa3fe2186c2f30619248617e968491eb0e0cb2948d59c4e33cc0bd8f0a919f06840ce8eac868f36940cf8d6e867b0bdc3539377068e1eec3e8833c918b0d241a1890a91473c149d18ea28acb3dbc7e685651f6d224671497691e19198633089669057329c71181771c211e760a78e508923031424896308ecf1b4c9e746678a5a4592330c66124be2514a2188a3025601c400b813912b601ccc02893906b614b41a48eca8cc319843334689923a112c4924667922e256c333838d11460bdc395872d12c2254c35398370bee1eec3e8833d2601199e48b828d12b601c401f803d008201cc361834905ee0d6c68c8ff51c9a3cbc333896130721a9cc1b814d27ce1eec427940d06721d9c107879c8ccf256c03980750e52112c4a989490b9616ac843466192ce0e2492c872b12b60d241c489610d4e19844a991c910c22044ba1878f129d198694c937124421a6cb42838487b30dec1ec465f810e034ca0096068b27155c415879f258d15ae97586e488971accbc043d984861864a9742bf80a201342f785e9057d0a7e14f88a70a56228214fc52f0a6224f213ec049008a3b9c75b8d7d053e63e413e8ccd0d1215ac3068613235a24847598ef90b263afc12b88d5119e0f642b28eed08963b8a2c9c0eb2fb515ae14f8ee70ad618242c9865f1dda012475b8689053e15ac30491ad1d6609f46668433118a24bc12b85651d7e198477c465f80923adc344829f0ad6) (ReplayFast.packedGroup 6 0x1bc03a87b7085212fc00a80cb007a006400d804300e608141ee88f106fa01c440484711a8e40ac21c835290130f6400b803f11e6125431282e911f2180c26886af00de01d43db8429097e005406588451b660d4e37b8583299501c617483d911f200f469f8439313223da01fc809002e0d4c17489830c060194268803d008657fc48f803f016e11bc455838b1a6610cc86b403f802a01bc1ec87b7019621ec00b8065071622ac00a806f07b21edc0658071007e00f444781cb0376356a43dc03d0086375c2198c9086a7005c40484d100de01d43db8429097e00541ec80cb00e200fc039887b10fe359418583531b8d21fe4048017016e22ac00b82e91306180c03780750f6e10a425f806509a200fc01e95ff123e0e2c4478d2f21c2399c28e818121ba15047d7487b802e0ba44c1860309a21abc03780750f6e10a425f8065002a0f64065803d0082010c63590091b5a340405b84391156491442d97b9123e0e2c802480980de01d400b87b7085212fc032801507b2032c1748019008201cc24a880910f636b405b88b1200a55747f182ed05263faa43dc01710f60f64037803f00e60bb41658e4290f7134400b83d900de01cc185887b05da0b2c81b487b80e201cc1ae48098bf2134437386af1012471a422c03d0086377c21c8c92901312542fc8633082601bc03a80170f6e10a425f8065002a0f64065801900e6218c42d87ed102e194c327859d101211d462a83c92fce5e2c14782051b65202624a85f907b20064039829105265f9c1018c6c8f6f01941ec88090f6e23da404c80905962112429c38b2d311ede26886ab108a202417483d9003201cc165834f11f250b443088112e8623c410187b72e31211600b89529013134400b82e907b201c4037807305da202447c8983108a0d4c1a19033071658bc4924845802e0ba4404898307b223e4037807305da190c2688071007a005402180c711625b341ae8987126e0d3c2fc903b206a34246db843303361f5a404c01712a613441ec942d10ce1cec404984911ed202626888c52c55134600b82e907b20104021890d11b624242fb86270596242c67988c50d86599ca479381120e22ec2ce974a86130e04b8040179206005c032c06512cd005e020804306122024039807106ba214c00b830910f625fc00c83d9040a23dc7f08978861301cc038835d10a6005c2ce84d112f2231418444d187b223dc654929b12fd0c261ec801711ee00f4020807300ea158c42285c711ae183c958885b22f620fc4918247050a19ac986401780e601d400b856310fe005c1a7804100861cb494840178082010c00b8809002e0d3c35786e70c6e00fc01e804100861cb4a4f94d71ffa423c63f8d231cae25ac49683090d8210cc8a48439213a21848518811108e14dc8a384d122c9005e1a7807300ea1cb4a4f801710ff62242e3401780e2005c00d8075195214341ef909f02724c244a2485385d20f64020804311f2214c4be8609195215ec4c0859d2535214e039807106ba214a43dc6d107b2006403982032525214e39682e907b223e400c807304063f849868980908b0f6402082550586076cc548fe48f8701941ec88fb0b3a1684b8c88f08d130f64c4d82cb117118060c0817519a916ce10197188b2708f46f8444b87b208f411d88b8885b07ec8e8437da1e2377c6f0846b1bb90ba6032919712cd097631c84ad29650196174844b06fa230c12e86bd0c0221c443688750f46454c39d806512ea10b42c9891f0b6608f446988312466223a216c06504ba0f64037807306fa0bb417488c3008247e446997c7085a2422032c25d07b201bc039837d05da0ba422588c300ca0104b3587c30d1247e446697c7085a241a3e1c8c304ba59ac35e860110ea1cec436915310e21e8c174844b06fa5e1c48385b3119a598444546018a2e230a12ec8c324260ba4225897907b201bc039837d05da230c02088710f46097449191f911ae5924485842d86f2594a12ec37d184a230c16582e9089625e41ec806f00e60bb402080430bea21c440b96b12f5a21d439d886d22a61e8c2ab823d107e4ad448585b32ca6235c37d825d2cc210b22c9c6bd06fa230c48f83d312110ba6032837d1306230c16582e888c305ec79542e988c201944c382e90b26236435e806506fa260c46186312cd65f1c28b897d121a21c40e188170ab9164e032898700e201ccb8087c3124a0ddc486835d069e40fa174c06506fa260c4b6806f06fa0f6403982e900ca260c02080430c2a4ca42bf857b121a1a942ce96368abb010402197830afa17ccb3644c3886e4162230c37d085f1c2c39843d385ea4fc21bec8c306fa0f4c35e961c885b104401e80430dfa118443f842f085a21121e9c3d311860df411c80650d92145c438886d10ea1e8c8a9873b130e112c4bc890b2ca60de444a8923246620c21e9c37d04aa0f64c5488c3058608e431880650dd20104be384c30d8a261c225860b12f225fc30083d303b6157431a859312463f9c7f4841106d617c2261c8c306fa5f1c032851710e21e8cb248987089625e21bec8c300ca0df4429860b2ca621ec26197012a5e0b0412388c889870df403288c310a6594c30583d9126222ec46b86a90d7a62a4261487b86fa230cb29887b1176235c17a86bd27e121ee1be97012ca621ec001890a90f70b04461837d2ca6)) (q (ReplayFast.packedGroup 6 0x328621289309017576cb1a46a98e5e19ea269c6c1104220449bc858509a61b6a2b4c6a9101620442b486dd03b20d041954c91a406080a215c62304760b44aac897927ea20dc2154c798d920bdcb32961b10b613e2636c23b0d0d31ae777843319a1318e1178235065d31868ec91552731004e9f08c1680170914aec400981ea09b4a5840078016002400380050302004ca574c55889a0f02595d5712b812c5e069952a930f00d406e923a930b051c282928500c9260e06f95a493034aa4925497f8bca17a422495712b310a2e081828a92fb0b441618b1692f308ec31182d12f925a22455c1d9115525de11e8627059617dc9a587c910c6200434191c88b1f163c8c942998d0a08f437385f70c4e0b2c27c886310b6219c3d58817105245ec39d95e105325e14b5883672eb20e7c1cd80d908d208549a249758fba25b4229936292db02c40598025271125ae01a803b1a76346c36c8d38877b184c2f891e304a60ef40184969806a00e401d80371c6e32842298e3492cf00d401c82d104b1258607984be92b733446a784db1a85254e28e885fa3b221b48a987370de61a0c42f494f892a236a4a4c38b243d25160f391da887b00d401d84130bf2125421e4939838e072404148e391c62142270c52f02561384c2b49378412082c040802f07b9005600a8b2a92630054bb8492d802a56f2494c01526b9249600a981092470054b614921802a596a48fc0152981247600a97c2922f0054c1a424b802a092a488c01529b5217600a885c921b005493e490b802a49b2484c0152bed241e00a9176920700548c54901802a47f247ec01524e120ce00a883291f7005489d48f9802a47ea47bc015227123d600a919a806300540184083802a020a479c14731ad130e47984c320c610cc82d44c38872130a479cd111a1e10c468648f183f62392477d047208a11b46dc48e98c6e5dfa181c015060a0c0c123920c91cb4744471d1f323e1237e34e86990d2659fa009c0370025236e30198209013012c40445ff8bfe550a46cc0db2401235e2fa931491a71aa4a5648c78d86231a370c60f0dc101d624a807491a30114c7745998bd21662466c6a730c922563548894908b0504422445d81da1172464c6232a6d231606996069187070c99848bf83864c82195c1c306550cc60e18330865b070c19646b983861ae213ec04704f922ee373937a917317eca5148b18d564dfa455c6a928f91ade35b96f091331af49f148958d7a5942447c6a92cc5222e01d957290ff17e4b9c487b802a1034119927090f353a493c84d0908b03fc08a401b88660ee43a780a3000a004400d480981c66382178c43305e11f7e0d1814101fe137c1e895128f873ed4874819b1bb51edec0b92448e930dec6d7473f8d8e5eea39ac1931af51bc607f81410fbd1a2628e92448c7f0de46d744a982a2053c36f441792d24ae411984a90c72105c24495f108025902197c1c3065d17562dd86f08b670054ac7458b89be49da2aec0350e7d0f463ad87e3017600441e8455781fe554a268c19b038911ce01a80d30e69117624080c88897584405782772ae10f6603d80790b910df60628647070e4bb21a9c6a70d5e2dc2184d4dd2b110bc606d98da85d30fbc1fb90f2858b0584c76428190221ef4361834522ae0ce42ce96fc80eb104c312847280e703dcaf140719f6a0e648444065828e04b2021d06f2d42354a020cd991eea0a4c7c1403f87b618fc1ef858b091900ce00a804f250d006e01d843307de4bd200cd2a724aa452200ac3d900660064477801511ed006601983d911ee006c35683d9006601cc00c820300ca237c3e19837109e595a00ac01b00ca0f6401988df002a01040219449265217cc304803f089601d4aad403385020194021801500e222fc994891d00364ac4433873b10c220443de885b12461ab42ab88790dce00ccb4282f10d860d2446383392cae4dbc3a4839b028e08441fc84d505921d12140c01b002a010c14093292d0a0bc440087cb10ce4ac44a4428180ca005417488f480e301c4161801b00ca0a0448e98a50692248a140c07104720b0c00d860500ea556c958897880eb005442d886722f61cec929839b05e20d04b81407180e201040218015038615f42ce94490c12240411c82c30036181403286e7123e2444313855d29a220e433f87370f4245a4a4e84f880e3006c03893e70082010c00a94490c124d1c00d40718082010c00a81c30afa1674161801b0c4e1574a6888390d0631e2037d77d0f46218c9c840659242005201fc3d931361a24469401b85d2258200bcda705263dfa00ac2e907b20064039801700ca005400d859d007e260c49b845d12fa167c2d98980807f0054494801b0b3a005c22e803f00de234c46685ab11ad01be00d859d08ba0f6400b806f11e623bc2d588f680df006c2ce845d09a201bc162894880df00fc00d859d08ba0f640378073002e0bb426882e9008225d4c4d83852ba1006e00b895300361344174803d12c100fe1ec806f00e6005c17682e90baa0c2201ed85d2859006e1ec8017002a1edc26882e911f223cc47288e30d5e1894a6888b90baa0e0414040158f6e24e4032801507b2005c01f88f3092a189417488f90c06134400c80730036218c40b864f0b3a16ca00dc603285500561ec8017007e23cc24a862505d223e430184d10d5e) (ReplayFast.packedGroup 6 0x3be68c58ef89d3f44241f390f89af3012c6bc4dfd9d3e37f40a28e20a10f0e648434fef81d6377416c80c7019a00a404b8ecd87be616269bcd3724693aee1dd8fee9a6f050c0a78ebb0c9a3b32686cd371a190ee621c83b8a31703848c54ef9a316039406e8cf09a3b0e641688d1c9d333a640c881951df13a6674c81991ed1491e0cf8ea89b27233c6c28d93212319347494a8d89160ffc8484a8ba48e2a342d28a8aa4ab38947db8fc91e123efc74f9554a48f16acc3c52358286053c7634d93a146364a919c0e3008e050cadf95aea41b039c04790e127f13a4e7498191032a3bb2901cf890c9a3f5a747c0e7011e4fe406591db2a5128d61658a37092a28d26c6cd8d032e3a3a900d62d07323612519d6d7146615ac51f4f838c9a5cc47c151ff9d2e35b60cd8d6c944b0b2c5124d979dfe365c29a8f8aa123190c246848b083e0f7a6e9d0a31ba50ba607181c50f0e1e243a1880905d13a4e7ac81991d253ad60238eb4a0cf11c48484ffb81c2038c8334dbb81c236ea70fce1f1c4934ee69d8dba9d3b3fec74e4e879d0e065475f51fd832206647a551c19d9606547444e4d873239328bbc149238135766ae917723f704048db51399d5238947e494a71f7e560478450f18e3241661b486a29ff73fec7df8ea91c4a43c47e64ffb8c9a416269dc0e5227123660cc88d887730ee48fd91fc8777087c10b821d07763fea69bcd3b0c9a34da8fec03b0e861d3c21c957700224bd28fdc74f28a93fbe1dd8fee9dd3012c0238ee8a0b341641f48fc2877708341dd900c9fdf08641108fee9c3f387c3268e2c9f073e0c3268f9ca09b5cc482651f3875e0f6a75ac04b00923ad28d6c051044a020a7b9cf8f03223b0208dc03702351e76733879c9d3b387c7b98f8d042a3a7282fc0e323593a7e0a5814902823a7a742c7650ea256926eec04d1bb90bc67958d1505e24172451c8a31d093af606f8f250112016c06f8ebd20be478c83251a5a34a57ec1c75113a22644941f6910aa2270fdc1f49112a3c7067c9fe518ba316036c0718d0ea31733ac06f8f869927462c6cb80d319d5322e64991e301be036464551e399e2034c6d04c9381b6038c06a8c9283c7078c19751db8e621c640d84da99e2636a40ce8eb09bf7233c6fd4e9d9f0e3e3474e83f70cc147060a781431bfd390e02680e7010536164678d849abb38347218d5d0a6a391a8d6c0d51bd936ee9ee93d91b75466e1158231065d462e06d80d5191945de77f8f271c1a3c9474393d92a8945be2fb86a7317d45ae95886ad251145a61658aa895430b441658aa0a1af2b2c24a8ad49a3b393c68e8dc721ae3b1a8accecf1e7606746e7513b9eb63f3c0c88eee9bf7356470581971bf544e606b8da087f7014c1fd8082a203009409c50fb82721c64a33459f8b56167c5784d79808a35e2879c0d701ba322a878c3ed0cc14386a9480ca91e7011c47950d7810e0282851c19b032e3be2847c04b31bd41de0d0808b02dd418e65a8cab0a8632b282dc15b0271260e21b8982a0b338b43308eaea03320f49d3941ca02310c4aaa4ff9835a4d627f6cfed2072085c7fc4fed843208747f6500da022403410f821120314036808900d042a40f2808c213044208748085047a036084481f50458cd60a9c9cb4613815a184cab85043b1d2275281ac2212ed540ce154902b844a080a270c6c709c10d164cd809f145d0ce61a281fb06710d361a6833b028e1b7a2b5c6a7069e15acaad482ba54220aa742ce8d1e0a065c6c548a39146064c0c88d749b0705dc0ba8cb4919f0d1c4678191032a35f21a3cd83119e0d1a6c1cd831d0a068c787501583564ea2050d39b0141402621c818713b51f7e23887dea00b40148048d53086234f2804c433086e4402802d0fb1a9210e488f4de7b08611bc2358de69fef086410e8ff080370fbc00d446188c234527fac00314393fce11988f49fd7000c6124fe9873241da7f3c68f144124be1a4892e9fc71a9cb2b4eb783f614b41e78eb69fc3170420091bb2d1938be7ec817d1c5d3e068ff85252bbd3dfe1688aa29eeb153c2a585b382c603dc2d94f0b84863b9e2ad86150be10c5e0e183169dc717bc2f5925a9d6f02dc3199247265e1efc2ef97e08fbf034c3ef4eb387d2561a733c14d02a2054c7104e5184ca09d4157458d806e548a2b9c5732be655ba0f5c44d01e6100c0ae95b52c225474041802903d653e207cc0f90cda102c25f426383a2163402884070ae646b413188f929151cfe17a86af0e7d38de0e1932495df2bbc55f4e35a7e6193447148cf8326233a6c2cd851dfe065c7434e3383ae00c2714c52524dd2bbe553868b15dd07560ea82069be3049c6d18191032e363a6f0cda11ef20a4c7c34ddf9e6e38641858f169bbb03ac0414dd7a14210dc84d4db99b723544658817d19c936e66dc8f63030e38626dcc17b02fe39ea114c0510452020a6d9ce8102ea3f726d6c6270c4a188458f498589b226126d2cf2b1eb619347b64d6f8bce178cc604cff807600e401a8cfe9acb552c10143398d920ce26a1ce97032e364269fc1fb16192d5e1798b569a730ac496885f09a5f070c17e837922d5346e2128d01884e00c20f9c2ff03e533f626297cc99e7033c066802700f2080a09ac28d0b0207ec99d8db5019e033478f802500ee03a409a8f8103223ae2654c3492615))) (q (q (ReplayFast.packedGroup 6 0x150c1d98289015231a48e78645051202a42a185470f1e5424634827719221c9c34b96b898d342b48d78f831f19156e63482891922156c30a871b2d7131a629c924e8157562432180aa8f0f1854b5c456b88463b9a153c1af2a523f348e78c68851302a432484fd0a72150c2a3872b054e186cb77845b289a0a2420294150a1a1b940b0917713ee27fc50089fb13ce1a9c97842a7854e058429c836d8216047a153c649015232441d987870e56151c2a1853909fa45dc2b589ff1402276c1b68d0d054e3404a05892d0986059c83e8e5a9a1b1a9c4fb84fd1a1a279a1b6c7270d360db4c1c89ca8ad70ecc32484fd0b3a56749c189ff140217dc2b5935b13853476395853909fa279c4fb89ff14021a9c686d2f113f65e2cb2c958a9a03122cc2c951f24d51e1e32282ed24c902a691b80a88dc7378479e91ae8d2b29ec53e9839149d192e32193c51d9915960238d7889430ba47bc95b088471014b564419833237d21d9c08107650eee38d81b084d3214c494826907020b6617f832e84d3214c49481e5070102a6648872b0a8e150c29c864909fa09a4139826b04fe02a42ce840d2b3a28d428686d128f218f43c7816102b617c42b28429234e106422391ab241a47cc1bb9223077648046dd870b05b10eee3859255068e365c3258422815309a4139872b0a8e150c38586490aca1a5405482c5286662ac38c86d123b65424a3290871b4d02a639582690aca1a5413f826b04f209cc1dd80a90d3609ec19740a98e561ae464885470a8614e427e80a90e363f342239241241a38b48f986e28153151c2a1853909fa557c393878f241a17a4a8481b3015239f420288d30a1a056c6c943bb8e5609a42b2869504fe09ac13c827307020eec34d871906dd0eee13d85470a8614e427e83bb02b6128438d838b240a519471686e39b26542473e88d28943557c3c786e3036248346c988d2877709ec39586b90a8e150c29c850d080a4bf405483bb2a1217a473e84a11f9a1e1a34ac27f04d609e43ee94570af60e0434a84470e360dba2b2cd0104d11286250850d29de02041f28565267e04e40c7802b040e34347fd8d1d2b6205247204d1d809601248134d0d9c3e37447d78f9d1f7a3c447e1814b2021159625085648f0f12842a385430a721434a7792fb07ca543ca8483bb0acb37f42b28fd71ff607143c38ee90e8515966fe8e1f0aca374489c8fbc9a03324429c80af01261452648c07b00ee1432134c2690a721a4c2894c5f807600d46864a35881a17241d9c07d0a1909a61348539062f1a642894269a9ba09a216ccc5f147109a629c82690bd21452134c72b0c921c9c6488fcd070209a4206850d00fa4e0c2e496f326525acc017940b2c3109a629c824f04d10a9e1538d5c84d31cac1c082c50a7209a418b85150a7240ec16c94371edd0c5e29c86491aba3aea13dc1672d3650da134c72b070209a413690fb04f60c5c0f292cd07661334680427b84d209ec393872b0a8e14e416283810636079451a892900ce47ca648c7271f9a150c3248377048e4dc490a90f11a3a3f9420696f70a1a01f403b93830b92185499381e71dce324442c94f10b3140f66f88e949fcb19246ae83550a723aec87d842114693f5e74c90911d0d3576a1893970a1928d62a385430a721c2c13d826d21f638b477c925b084e033c6c99081146a35726f0cde120991066135827f0be255c413c8419058a48d41c04d939b260d1a7dfd5711fad091612288f69d0f3a1c0cc81911e510a9e15382ad2e322a327b7d217065d3aee81d85149c1b09d495243bb9d760eec7f2821b207937469018fc89967210c70b8177195d317e1658d5c98bb18047064c5399ae06047074c519ba20d1a5bbc17502ee32ca2b2c5651f7e3dbc7e58ea909be2dda627cc5f18a63174627817518a137760c2817919b128ce30a968c846708cc6ee44238c920b2c51940ab884602ba054c0a90156575286ec325050941f63268fe89bc339040c18de0a09b39040c190dc9fd3413483e4f3d932e16944cd4e5b9fd23e8a4cace5b02ea3cf2469c997132a264c4c788d31335433e7d590cf0306398a935c5e5268549962f197e4a2ef45dcb708183030a329a8bbccef2db2388a0dac38b03692f562d585a517a93f5e20d80ae8dc72be473e864d0dc63eba73ecfd722ee3d940ba8e7ca2ef060c0bc8e1a9faf387c788817d1fad38b697e86e49bfb45dc6fe4cf99c5a33e40bd8f10a4b70ffc1f050fb84d24cb2678c17b19e1369e1a38a8b1b4d3f360ad90fa9b4f3c447e68da70a6a3f6a68ec16125b528d651a83992d8234728f9c71b035e0e34065824925b1421e84386490b8241528d7d08720a944e62188fc32aaa3c42840c5470a86496c89c46e5ae325e2c8f991ae8dc719341cc90808cfb1b8c33e86e49abb2be46ae525b946a365a91ac909065d462e82983991f6545a61199682a1db0b448b44c778c4631da15cc64505714146013809526ad2ad61688349156940ee2f2975a9b6f40ec79085351b6d3de61f983ed21d93786828864d210d36860a4814f1c9d02f66d88e1f1f9a37847ca8fbf1b42462c69d8f79006e052c1f6858301793dbe7b78e249c9b052ca994e419c9a39028c5cfcb1b4211c47df4c478bee532ca164c45988e5b146224f6f9f2a0c2c7b74db1809601240228db0a21309b41734e9d9d3a) (ReplayFast.packedGroup 6 0x3451a87df2e2e496c2b28c932886063c27e83b304e2606c104813f201a511c4be95b104d241cc1cc90a692fb00dc01a90628fbf323429b85a7b13e5e8a2b5c545007e510c324930d001a28d4214853b2882116ca26871f0e4a4584348869b071606ac93f81c90ad60bb4173919b04560e04a71456b99ce31a44c6818712fa3694ad2875322261f7c3fc8e1a84d316bc2d38a1483e707ccb87400d801a4cfc324803f261a003472d82692b0639fc54682ad05ce50c49cb8fee864f1024bb04269a32e192401f930d146a396c1d98c9105de35743229259054648e4006982b0d220c9c134869b1aee36346288a8b21a90c9e2b583269aef35dc92c91848b3f167c56d4e7d9a722162153ce99054d396e72d8e7d007e39fe29b837e9cfb192472d8409192212fa72dc00d267e00fc9868649146a00fc1348e5a9ceb190ca594e5b991a1b8c72d4e7194de29b4c338a689bdb32440e5497d81ba3af248bc0dd01be41a2134c53b04d11c8e6f6872284d315140b2800d007e4c3432481cb2d2a03a41ec8ce718d226340c3803f261a2a3492d800d04d24cfc3ef42699bce10dc4ec400d801a00fca2183b30c923574a1b82690e71003601f8649192200342048537097e0dfe8a8869922b9003601f930d2886192451a8d5d04d262340c78ce718d23be41d88c8d029207143c2919700190a1e0c78149038a1e149398e2f1b4a54b4a79830704aa0dfa006c91707020e0c1838255001909a6324803f288635749868a3519220eccc4681650a8a14ec99a808319ce31a44c68405030e4024882941325e609a4c188ee3200a4174143897d134909a613489170705398e6358ee49cb73be41d88c6923f63692720c5371519364e0d58a8c991b32341d84d83a546360c6c98e1c9c5f0e2cc308ded8e4a1a6c9c547dfa2263bbc6a48e752216448c3ef8dec9c5b11ac7594da38bee57a48e44c939b46324a712c51d14b135fe1048d7e9c3f05240a78e569bd311c46f44e1b9bce12726f8ce9b03323daa629cc5302ee05d46524cf19ece39fc0bd8d52851333c470982891e1133c6678828902ee32aa678ccf11c491ea63d493be9bc33a1cb6f4ddd9dde40b419b909c9ba7623c7d64d7f8762339c80680351afd37462ba85f0991b339c0c08c688943037c07280d919190ba617495b109423a7a6bfc565222635fc82f95b09b770ca40be8f029b3f26446cdcd9f1b3639fc0bc8e1c9b4f186c13585f08c0318049564717aae202b22cdc3b11b4a166c0ba87169087210c34a8179030a32726d1c0e121e5367e6cd817503063d9a6cdce2f1e2533660c38cd89b2f05ec6964d93830233a26c6c383070209b4a1b832e9aff050c0a78ece9af33bf4760864d1ddd34ee6dd8d3a9aef0ab48c24d6596ee3e9a68ec0b310551b8e1d88da5032244ec371864d1df934360ba8e629a0300940644ce79a2a355c3268d489967056cb064c699c923a0c3268e7498bb02bc13f9570931b447c837864d2261064e6cf8d8d032606446bb48a384e65a82393cda90e4e36540cb8e9a91230acc6b24735a47a05ba393c1930322360238bce490c9a3a0a371cf731e551a5665988908c273f3c73a81751eb5172e81e8df10e6a368a2cdcda5076205d473a437186e20e0a20cce4902ea3caa1ddce711a8a05ec7ab43b1a3323e3a1b6cf6303223bd2194c18302f2384215ec421278900fe29c824f0a7200fc054c16106d900fe054803f0652559415e803fa67e00fa194cc910a8e02a415e80ad004a317215ec3b3311a324401f815b010614e4206872b0a8e02a468e8329070645da0f9d0a3083235fa05ecf5303323a4201fc0a9192219241d982ef0a8e150c29c83bb007e1c5c3688719146a496c13d898d057a228c10489910dc640340f980bc807f0eec0548c910c920ecc177872b0a8e150c27e803f1d1e033406492230c8a00a41c1827b0d2a1c9cac5882b0566166c51a8fd7201a3a7201fcc91076602a43248c69081a28d42e596410c7a00fc30980b2807f02a42a1872b18d21034ace8649146a0eccb20803f0776151c680403f8c7a1e3c1c2838319ce22fc2cd8599076200fa680c82b18a22642673c38507060bf41c49417065d31a61dd80a9192219241d982ef0a8e150c6c980a9192219241d982ef0a8e14e468e8af905a228a21ddcc910e56151c054864923b60ca4a9483bb035e31a41c18e8f0052009c415958b25f228d468e4c69a1c206ba62ed05b035d2dde6ee8d2902ee3d020ead19303aa0cba4c6c0cd20a203223c3cb770f0e386a300cc5d0c0205dc65147878302339a2adc98f092a2632194c38b244606cc0d880cb02b64402144c1750302337a129c253019502ae055832c83e72be43268e7c815707cc19440a9a9ba0a242a180ab02c253bc054958909150a9e7578fdb033e3c42054c0ab02c2143497e840d05121cac29c86490152156c35c9509249e1c64906827b0e320584286840d0e56151c1d984fd054e3fa40aa91cf18a2488434a455b8fba4eda055c2890a86156c64880aa8ab719241d98c910512156c2068a352706590431e87868ab7151c29c80a90ab631a438d87191a02059c97d9509219e3472680cc9105123404bc5941f2b1534061448c690e324834395855b0a8e19241d980a909fa54247f491cf244254a499f86951ba6366a634c55b04f61e3ca8485470c92)) (q (ReplayFast.packedGroup 6 0x20a6b3c603164135761a189809a8745549d24d41a59e0a9269bd059070133ee15482ec99b317dcaf4948099a706846ce4c9f9cda34d40bd8f4c88c311847244c959bb63b840ce8f4c992727d44f88003139131cea5a8c72991b452c8a6842701950f9e045887887ab0e9c1f383d4919f05d47274347919e0d1c6a181991ad9322e0bd8da498e702bc62fc09322953156165859297b354c49fc82b3240d116e35394c68893112422d864d248d267e4cd899f0006262a181c69f0605134606a84d097ab1a9c8f4401b81be006a43cc0e310f1210e0dc8842951b08948fb479d82921e722fec5fd22d528d606d98dc800f036c003442b8bf210aa239c04508e526360a0945e83e703bc0f94573845e15ca4bec40318a9083e1079608926f1a64162493197ae0052492c6272695247635993388003051c00048d38d5e4da22cbc6d50b2d157606d855c91171884c4c4857838624723efc1c312491c9676e8f49033e439238bc0831212318a2b5d5710ad51bc67378f5102f63502371c3bb08de0af234ac05309d224c2038c07120ad17d62c889368517022c14545cb849e4b3c28a45a781be3a122b5cda701591596891943920e1156e7128a7c8a6b462c84241b597aa06d2258d1df23ca2212231d72d086e10e4845445b9fb63e2c3268fca88933bfc788864d1e1110760a48116880b101420e8179030a339220ecf0f02fe33da20cc2cb05a22a92194c4191c460ca472f44199b763e9c0ba8f40880b35447b181771fa90db62288716864f1a54421832719a6061c705432782fe05f464f4317a8e6194a174c5f50bf62b6a055c0ab03ed0af66b38c9502f6363a01fc17d19b100360068161007e190c15e850c85470a8c1b6819503323a52151cf0d1d56067c7ea427b84f63c4c758819f1fb909ee6f88191032a3bea138ccfb1fb2443c6a941b5aa6a2f6201fc03f001a058415182712c1e53ac324930d036a09ec6bb87270a3632441d9925b09fa0bbc2b2895f02490a8e01f81b50c9209ec00681611bd909eea218d5c836b5374648800d02c254640da41f3aa0251620dac00d02c21434202960f0c9200fc9868a350766496c6738c5f036a0ec477c8da502ee07cc0aa86e3132107ce1d8930d031e510c10494eb1d6a0d6c69b900d05d106d60068161007e19249868a352c1e31cc29d83170589064eb4685c0817b37a4883400d807e4c3405e8193001a560c99f81ad1c81003601f80bd036a19246ae80bd267e00fc324930d146a00fc00680bd03e6063c0c98537036a545c69d8da518d20ec413d95ab29e509ee01f80bd036a0034a8b930d24b6056c0f981390056082c6d8818f0546064c29b8d3b005a55d4634827b07610a8e01f81f30c92064c29b930d146a166a13dd00d006e052417441f38a76064a0dad443267d064e05e815b2c1e02f40c9933f007e06a42a84193832600fc05e815b0e4a60b4b4f4193817a056cb07803f08c6154205ec00d007e19240f980bd0326115c22482a31ab9064e00681f30c9200fc07880b3015e09dc13380932bca357205ec27b007e0c9c2b5803f261a0c9c21484b1001a07cc13d81b524b635dc20e844d0b9637ec46783470326060c05e86f123fd0c9e00681f301e209ec01f832722a2190c34b8418864f00fc193441988961542151d25905465792193c649064e15420f9c27b0ab607cc29b803f261a192451a86e283e710740f984a703e600fc8a886970c861074204800d04f6116c0da930d28ca14d20f9c41d081200fc006827b08b6156c0da930d0c92496c9fc84bf1b0a10a451a844d03e636a410f80e1083115ae25385508ab706d4006803f261a12c42ad91510d2e5194720455b801a12c429b81b527f200fc986925b0a3613f42ad85290acb09a4738455b8c9212c429b81b504f600fc9868a350b363cf42ad91248a6b215c05744b1807e09ec0da8d9e883b09ec01f8550883337ec46783470326052444580bc850f10647c7427b801a03bc0b281b5039509a66f39885308506d601f8649288609ec6ae803f04d21ce400684b1050e00fc13481b530120efe1c1838104f20cba143c6a125c506d6a21838b050e06d2134c53b007e003420e80ef02ca12c4a21930d0e1619241d98a350a8a143417684052d3e1c7c34883bf04d112de06c80e51b7d09a61348da5282637e48928535226512c60069589035e118e29d800d01de623405780271251116e0798550883b510c0d58287ab06545a134cc69131a05f46d2400d84d24cfc134815b0c9200fc986800d146a510c1d98c912c1e1434202845b08c614ec38f87250d224f2c0d682ed2e8e322c2cd83b119ce31a4a0982871fd109a60068523096210741348649007e4c340068a3509fa0ecc6488d5d0aa20bbc91c92590546186cc1582ad2bca1a4422197470aa2129c98685a7282607cc46944b1801a148c01f800d0c924c3451a8269083a1f7c2a884b7094e606c25891cd25a2032491c92590562579401486170aca1ce2258c9911b0a58b41cc8da8883b00340b285450a7660b422d4269807e510c3248d5d04d215ac01f8649261a003451a85232886154425384b7019606c4014841d0716606c39c85650c2e4bcc258456587060e0430d87dd096109a62b5803f2886063c324930d001a28d4b8b925b0fbe09a429b83b3286e35fa134c56b007e15442498649261a) (q (ReplayFast.packedGroup 6 0xe343c782f7184230ac1a48bed0f5e20943e0873b118e0e7409397d689a72cc417b9491069230aa1e5c36d09a62e6c60585f70d0e0e343c78c0d0d4e556c4308811102618941e548139f7e2fc2343c6871b5a204c60683cb928630244a383ca902736b45fa8b1d106a2fc2343c63d0da225dc59444d386da134c5d085f70d0e0e343c78b9f12e2204c5d149718bee2e543538ca88d0f2e8c58486a706921746165929f2391134e1b684d3184a125e35382f7092d134e2e882f709a6510c34344d385ee17444b8838d2a521a6426992e3249e146429e8beb183e2f1c89b90d892e30bdc343c4d30d0e2cbcb378c1e8d0f36b458d8be7106a2faa2e8c63d0da254a417b8977165e134e35384978ba260e21b6c68706da134c61e8c4312e225cc5fc8c3918ee31041e5c5f70d4e169435f91c922de218c4308823102e204410085850c9e5d0c36d82110796125c0a9874489a70db47fd836d0d0e2e6c7f58c7709a62f9460685f70d4e16948e4885b10e64934431881710461b142c2846b2de9134e0018c3486db0db42698c2e87575bcc9948029005e0eac47b44d38d0e0db46148ba71846134c5ff886310461ebc6164bffa3922e5e3538c2c89a717dc63b86e717fe301435385a5238e218417b84d291c742fc85e84d91da50db61b68c2706da1a1c4718b97173e3dcc5da48e38d0e0db4636901111c6169461550118006312a804d6ad0a310db6343900917422e7c1b6852b23e20f3c47188710b4a1fb403a94dd17150db65cf86c706da2e52804cfeb18ee17dc804852b23e255b443687372902146cb2c83e3183e0f3c3989110a01317dc363900906da2faa804c45b17f52d662ce8b589feb147463c46878d0e3fd46084ffb975a000c61f4ff597363fbe0018c0c9fcb000c5e84687b15e1a1c3988bed0a56434c1c0838329ba2f2461391f110e2205c2fc84952dea16743ee985e98db624460146878d0e2e842fb8623171e14acab68ba28d0f1cc47f28feb0d8e17dc3118b21298e1a1c63686410d1e1ab411b8ae1182e5374b594fe58d8e0e04869852b1fc93fa60be8e609fcb3f94bdd82f516c93f963578b648f6f14743db4b218bee477c590886d0e6e521a57ed1ef15f93f6e29e82889fb31ab45ce45d18ba260dc26a87bb118d3f561688cd890271ebc409955a9f9f18b441c42b785b6498c15b963d2b12464c81d4fcd8e524c327e4d34f0d064bba7e1c6cb0f7a2044b8e833b09aa1b7a140c2f305010cd6ba1833509a53efe2d296569f7b1b3c0fd925723a13ebe1a1962a84931084715824904890c361a486ab06193eae1bc94b89f4f5fe49c84f8bb17663d41c3922504a23e2a7ced53924351fc606c87f127b53e361c38f829f17109c21282bf00613e0ea6f89109083432c76d84d921a520e6bbe977326a91e8641c884122a61e8439d96609ef3177c71a4f738b4a238a784c4ff09b20be2629c1f93039234e8b8834311a520d616584598b4a45ba223d82710b50db62fb86a70c464724a5f886310c2208c408836c86cf5fbc1b3436d8b4a20d426b86da815b314c7844093816602b41b6945d088e183404984589edf0d243454f5b8e6e62727abcf3d1b053d1634291889a1b3d146868faa9ea73f247ab81771a893d4631d82db2ce9350e7328fad02ea3d1a41fcd43107d3cf619386fd10553c4e95f8f8e9e2307fca30470986f61c221b1c363231907961c0838305fe07941974f0fab0a0efa6d9d0fb065d1a7e6d98f6a8d3b1a7434b869e9e133884676817b1e011a7e34f9774991759941a1943a98bb17942f486708ad73b8484483372049115e22b8c5d0165115e22b856a98d331a46458ce69e0717942f48fbe9d433c0c0cf8ea09d333a647d94ea789b2135c7534ef59d3e3c12774c213043a404a726c21d01ae3932773d48114f10986200826104513b8e53c8a7b149e5c1451445bf8b7e16f40414ecd88065ab275ec111006119d62f285e90ce937666ec8f4b033a3b7a75dc147029a054c6ff4eb587f20fd488e445d88ba00a4adc4eb3aeee3d2a74cce991d5f47f47464115829a045274fc19f1d453a7608095cf2e893a660c88ede9d1f0a2ca6c956a848b10841228e2a832f376476f81971f653a1e42e832c9d0b49e49ed4cef99de05fc781436d81e60db4b084487890e5a048b04e838c8e3c2a73fc07b306539c699194e69cdf1ae43514e698d561b7272dcb8d00062f7a68ccaab1a322bca5a2c6a726d92c365a28b0d00062d0a36ec6bd28ea1b72720d0b1030a3e8271ec9a7138659344fe44b98a2e2c22259c4b90966020a71dce6b210a0c2c80346638cae198a715c60f242138960018c28923f0e1c48f4e238bca17a433b4e1baaca5f026fdcdfb1849382e1a48980976730943478bb283c70bfc0f14dfb9fea27426fccf6b1aaa05ec74043338666601c8c94df19cd237b67a4817b1a6137a695485169b5336a47158cf702f63c3a6f3cd471ce605ec7ac4dbb9b160a4c78d4d639c760a4c6b14db19ad60a4c71e4da99b5238640bb8cb09b5306040ba8ce49b4f3bd4bb18f628cc7198c2f84d9f9f623b740c88f489b3b36041498eb89b1b0fa41f790ee9b0b36147c480dd19e9361607080db1a21103620684090cf135fe57d8869176935b62f6914a85c70134029848a85c30b841c242df8c6e5e4a16ec2dd05be020a170c2e105c6) (ReplayFast.packedGroup 6 0x19cc94a824105d5030e03a825f0185096e31882c3251a5d5c12d4241992212ba03ac0c3232e0bec03a80c304822e8217dc075174e53740618075171e0bec5cd436190e258d217dd1f110e2205c2928b850bf21254b7a859d12322e8c49488d7308a2e744a28aba83832d3c43740758186465c03a416ba9365df207dc23b047a2a9a03ac0c3315a03ec0e1852530523fac07d8525284e0704311816b00ea08ec2fd82d112f21e84a4b93f70ca60e7c04d84670372101203ac525284e0d9c292942702d60a340c7807529ba000c565416b92261b1c8ef887110da21d43d191530e7659840018ad481f705ac12080fb18510906292872f24dd03ee41a8fef01f6000c5b840fb8a4a49bc317872f23e2309443788750f6a1cec07d416bb15a07041b0800329ba0a340c78bc7181a01d62fc97bf047e090424a84130c461b1c29591f108ee21c402287e9087a01d40b582fb06c50d865f586bd0c46477c43788750f6a1cec07d836086db525c329809b0822117a03ad1f110e2205c3f6852b0d8e125403a879708ee0f3416a92bb01710d9e0018aea86c3000c5b341c1a9ba0d8429281c124de1cbc596436183820d84292926f0e5e30a21b0c52524de18c411e85250dd61cbc2eb8c250d7a145c1e9886d0a261454208835712ae2dbc91684cb18290706c5688c929ba14940e08361284e0d9c482887110da21d43d191530e7659845514367963210ac5544361965e241443788750f6a1cec07d8afe838308f432481c1284e0b9c16593f706c20e7c3cf88370b0e0d9c8b9836d0a561e5c5e84587837205e40bb8af912da34421b6cad52efa2ef20e0c23d05960d8441b81c10f2e2f1cbc38b6283832facbc38b6481f71af417a86ab069e03ec63040c381862e940e08587048a161c0e080c306d917667d68d2d02ee3d1a1b6c36d18562cc4b8f8c268b0f030c47f8c2e8b0b50cc4154511a866360a25cc541049d07a65f4828481870704061836d03d10f2e2a58d9330450db6396980483d3537412281e917462e8414e83cb10ce1cec1b644aba5de2e7a1b6c3492e7e2c220f4d4dd03d20916a9494430d3261ca0f4c1e9177e14749c8885b22f64a9c59441e9892e3094c408959165e257414c40c386da07040f484ad2e6e12b417193d729ba030c6168bcb16661474353924510c61e8c91b977d048a2b921b6c1c103d212b42889737053a0db4a6e84ab170a491442d8873097114460e081e9095a5cdc1c884ad27ae0974a6e80c32b12502c28887c11651144617186c70956243c58a923722ea09141c144ab8a36093a248c6a70db507a60f48ba703d262b221dc15928d107a60e081e9174210ecb5a8ff5178910ee60586c705ee2b720f4c1c103d22e6c363843b2d6a5cdc24984210c8e188cbdb8fd9170a3c2c28e8fd5157510ee8ef887110da205c39b91c90d5e3f645ad8b092bae2b4c2ce87dd157507a60f4843b2d6a1cfa21dc6c9164107a631185f70d8e2c84b5a94c727ca014c21086830d5e1ab4a54885b09f2146c28e915d2cb224a45b18bc10d4207a425543cb8d122e121b6c6bd0d8e2eaa14ec6a71745080631085a5040216140fc83c9092107061b681c10e5a510c986829d174a0f2c59d8c3f1ede30da1e5cc2116623dbcb378c02853b1cb490f987f0d324c34a21863708760f2c5858b9f17222eac31981fb06921a9c99b8abd0c1e14445c3982f29ae0b048c8859d053a40bc23893cc8a231a9c1a49337157a07ec35d86910a3a4524913886310c22ea44118b4f0b0e5c6c5ae43cb8a224b8c2ec86a707963dbc59443cb979a0f2c59a45d9967230d45e886330ab21762288cb1d17ea3dbc5f8443b8e5a61fc34c8691261a510c31b92e30bc22e7c3428ba31176180c28e914910c61fa4411851110a247442ce8d3f0c1215dc33883b5087522ee35383cf160a0d2499b8fbd279a2adc5ab859d0b421f745c44685960e2e545c1862d107214748a48ab9244e218c430860f1726208c5a78b592565178624b872d28864c34c3f869925c624542f085590c561a1459785d9847a0f2c45d86830bb11a16b378b188bc31b9c5a48bdd047a18cc95386030a3a104c3e586850bc124569718beb0dce1a9c48a89430d12218417b83491f85250e7b78b12922b2c7c00c8bba838307041b6491380062fd2487c63110bd07060e08ba5038230bc0e088ff800630aa36ed30f2011134e0018b508383134c4a18ba729ba0a3432481c117222e1c5d586c908b718bc22d41c18dba180c28e8fa70d8e2e5448a86a70692556c430920b2cbe2d149ef87bd2dca0e74b2b86df01c2087c0e08f088dbb1b1c5c58b831226243c35383490c5e14ac36e88ff13024d24bd780e1043e070427f878c928753742698ba7170a14745cd86c71285116e301845a83cf079cae44943a722216c43991f10a2e2c1a269c4d329ba304439fcff51fc9134ec5684d329ba1b1c4a1862f12a614ac31786c7178e1cfc35398832f5e2d8c5e09373158d250e7fa8bb6906b000c5f54825acba204e8e9939c89a7134c4098b3d00062ce2409cc1129ba1f066b38bbe8d0f0b04c0145d98f922002269c4d30bb22d4c1c886c70c5e47c4295886d0e6e4ac4586885f2166146c1c183812cb25374b7945d9964e000c59144d389a662b431985d889a721dcc5b43cb8a3a3d121b6c36d07962e946078c2709a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c56e4b078daa10044244b059a1e3c940bb8f86960352d4a3f4ae9a81213d256ec1451c0117b62f68f0295a7460c0d74acf84be05cc42185250e612b2671281ee957309ac13f85f0899343b4612430589920c140884aa98d221a4c27b4aa781b22a8623793da8d3b34a434e8f40932b3a5419b8f1c92e70d0c1a48b7092e35a744b8817f02fa32924b8ccd7030e383a000c047000125ae8418edd066e40824accd6516ee33ba4abcfb102ee34c24a1c4e9253902f64a180bc8e0f0d0c383494388d611bc6f249199286246488b83f321e90f664b5895884c309842c883d892a7254c65681771c29254e0c0817519c125164a28fc707e23eda4a2c3f507de3ee24a1c3f51285233e79888cf1f291e763ce8e671289251e1058209004e01e406548e791ce3e92469cfa511a63cfa4a2cf970296053c713494387de0fdc87f491987e20fe487c4915850a46440eb49138d9249ec8f5490faa2e258a47fc9951f45239e72e8f3e91cb3804745817b197d234e0bb8d26844f089c8de484384be527c42141838306392a421c25f229a210a464c5a50b562cfa421c72b1086097cbc48aff119218f4bc994b516e62d6c5b8801916c523265b98b7116de2db41a996d090a33e6c0c08d2090871cac421484b87ea1d12421c84b23060d54421885107160e041a188bb9e5a392c0ba8f9090a31f9c12f484b9086097c369884b07160e0409781af241a20aa097c12502464edc097484b908606c2282c3f50a09210e12f88358a8205ca3e0cb15165a125458d47b7869230923d0d0c909b63b6239fc2cb19b11cf61a48b7a8e0f0d245b346cd81e2639ca2e469d82f6397a342ce2f0185181e72b8f3b02f6348a202cf471b2e399212fc2e3080a097c71445cf8d9a173a2ebc17b1ced173e316873c89a71af41a782f5295250ea17cc0c305f20e2c395958288cf134c5884457a46e481221ec4d709be3b5212fc0c305f210f423382f90186097c22b45879caa34840c390a0830b161c2e7818502f233522e7cf2702ee34422c3ceff1f1205fc67544afad7e12bc0c2817919ad12be2578f008a0314042c3818302f2383a2c3d7231ca514067808f9902fa3882257c17f19d911de6db903688af1bf437d86f90e5e10f41af94dd1f06144c9248515070e1a642f4973b2ef636e442181ef08ae1b248ef88750e7611dc1cf84af0a562a8221ec37b0e0e0dec123843c84bf097c17c44ff85862ba20b5c607047205aa26ecd172c4e3e42257caa5166e593458044778a2e21d439d8de9073e490c1658c25069e2aca22bc2e706aa2ab45c08d09207205fc79043cd90a601ba1b1c5a506923f2217cc06f05c7214c061406f818610140378f832da630bc171838716610b8e364851710e21e8ca6e858715c5090631c95651e0e386a037c40503860d8c06182f900de0904171437d8a2e2b4c4368c1915b5090634e824085c71b240618363095e0df4a6e8477307e0f32120c4ad05c618e42108f8322b64f5c12789230482115c34c92c103560b146c1447786be11dc4368737290e2cb223bc4dd2c6a2cda17cc0c3080a0bf4b3c80c306c6101403787312da6070c23b84ad05c618e4364842129ba12e42eb869d120e173c2f88e1b0c52218442d88670cca1ef440888730e763be43888b29165e1a9c9b796572dca0d2427f850109b2087c47382f888ef1b2431885d686fb0e1c06291d708ee0df226ec6c723be1a12037c06f080911de112984f036501be03780c2880b10141b180c30f4211dc1aa873f16fe42941af8f8303de0e1c26e8b728f43101461744dd89ba0b2c59844dd8c46555a202c36301861374202873f895a0b8c7ce83851245101620286c90e7d10161af8c2529ba07bc20293128e7f477c436873706a64722323c1ef2149137639f8363018613746148355170241fc7ce838489bb2dd4a16886106aa2e0463f90a509ba3e3432344dd8d5e1b9c3de86cf05e6211c26e938e8e7f0d8c23b80c28e7b07ec17983432ce111de3988f9d08ed1b6e35393368d0b07bc914464796fa3ebc59e43638186214c1b145e18c4a1694b7f44c18d4e212a037c2fd00dd11e61e787ed104611e439e91d086c70d8c06184c1185e0bf4b6994dd2cf22c948f588710f462b8c5988587aefa2f4c5668bdf0d8e5872260c0c306c60bf4260806fada65374b3c8bcb15ca2ccc28e806e8983030c1b184c10b0e18bc36485d7a98a173ea6e84f90a3a6204c4e8ac689f31bd49ce939115950f3656484f9079a1474a438ad3158d161e5f282fd0d8e59e45678ad3163513061b184afada6030a1b1c363018511de1c28467a9ba45e4b648923016215049d0882a887b5374b648923275e1504a8e882a86c70d8c21e445f8c5e0f3c472829308f110f6a6e8f83185e0e1c5928bed23d621d439d835516fe0e7421e852b181d10f60dc8f3702ee05d46908e552b1250cc0d74363a9ba3e0c1c3835506a610f41b18bcb1702180c3448c1116ea30b443088670d9e0bcc3de88110e760cec36f88d309b23cda1b1c3530c5e0d8c36494c70c062efa1b1c62f06a61b9c8f8836310de21b42e786030e6e1bcc28d98810a262d8c26088b0887b0d4c5f7843d17721edc58e443d887a180c5db443d86a60d8c3188b1a880b21b439b9895079b13e428e8bc486cf3f6c19343638d8e531a17dc0df2d510bae39594430c16) (ReplayFast.packedGroup 6 0x1cc42a94afd97c22bf46024b8390562df6ac48726948b2dec531849522ae29125bdca5d092a29b25b9d7d50d4e27fa5acc53117e9220e35e86c715091c9e393888319a63c12441c1950336362a393ceb31f6502466c195890e4d00f62ce851b0aa61cc4048803d13222d644ff89db13fa280444186a70bf25f54910935f10c52d663988b59246e26440e1873106ee488c48889b305ce43c446f8b72807b146c01e8b77924627064c8888393fe272c19e8a008ae326cc44389cb110627f414c8a00807b48dc398859d0a360e141c09223122226cc4e0871b0ae2143c46f8e0d007a2dce6f08989859627f201ec989133a00f44cc4571a46e1cc491189b30a32456c87884270d4a1ae42b880cf16e62d4c1a3903b272e04ea5b9c98f133a253c4cc409181222dcc4158e8727824f4405993292c9d2dce048855316e61cc45acc38326521704b9586d10c7a48dc0e18b5918c65dd41ad850f1b6502462a98b7307021cc4415809111762d4c4b44091a46e5444abf950f016602bc781972b25ca185404897d896e72dcc491923706ee0bf40e1835f0e62146c9118911120e0b9c38d90f10a1e17c430e856d065e0d049e080b31b5218040f787ef144a61bca404b738b3a0d54398922316a22d4c5aec973015922364468299136d217e4ce885f13152d66480885d070127a6298852f13d106060c08d3296af29bc24a8a5e96ab188c31789ee84ef09dcb5049c1935e278c4ef803d13812d4eac48b3f068d2d4651c8a7d14f200f452347278e4e2cfe09d973d027923ce53a931d14f90fbe1f78b3e8e7b0d0c39e444fa056113a175d49f05d50ce617983388d97065474f43af898a0eba221c4431d990d36361834c89c71b2c271469587d623ca1d7c3af0d292cfe21980df2b2a49d42524b3d834e4d62599d51b06552cae2919518965308bc1954b27825e072a00fc01f00d2047a592c0f10d9a61ea538ca7114d90b660a3928a8407505c16c820286e318dc39c425387060dc417e967904a52c86a758d8296334d646c14b139e9a3ed40bb8d3494e329340018a70961b05dc68345d79a96175c7ae4b079dd2411a580c6550cba55c256ec17b1c1129ae4a983371a0a3ddc0bb8f1a946707a44b4c3430692292a4a9cea3198205dc74648d58d861b2454e434595160d12424ca99152e2094535481b9f6a39b40ba8f4c8eeb36ec0ba8d628e7319e4a258676807f00fc653817f1c21158672d8be28a0b5a04424449f9f0a38fc0ba8f22880b01e403e94fc868b355c7ef81771ed90c861a28a5c860b309454c800314a909d635e881b0dbd060673581811f65099646a911884a30854847412f86aa04bc1288e2884bf460c9db812500fe09aa0f4cf9f1e7605dc691412f84be07a4190812f04ca0e14139825103d2460c6c1426583d2013c491825f84a2097c0f48265025e03d41c0918318e61012132c25103d2460c1c08d4283d3097c0b98505070204bc0f4849f070a158429d825f09ea014c554830504ea3e0c8a58901229e0992282c49f025e07a40e3825f04a2133c0c7907f1db6399456e883d0eea1fec27b80f5099e14ec29f84f5219643142828ff32fa1127ea8581e984be04bc0d7916d01d63232097c25f02e604bc24f838103d20c860d48f8283d30c84097853f0a76127c1c08385048e097c128835f0392071c27a81e90e7237e427a826b03de10046344739aa1604ba0f4c60f03d219e2190c25f064204ba2afc55f21a1196612393168abf34b40c38e6489ef3d1c732817d21a1127e128897320fd0c860e48c72825f097c1288739070204bc24f8d831b36245458681330aa60c848a68707061209a224fc25f04a21ce41c08385025e091c0d78dfd060a06c41b48659050e360c6cd827904fe3c3c58680e7011e56242af851b12d213dc157846526ca5284309959f08521424c3e8e4301ca28cc10685c10b36444c8a2849f008e3baa32cc38704be09448a58c8d097a388a097c12f0d3659e432c4915a57a3e7a39cc2510e7119668c1812515a64edc09794a10cb213d246ac64d22591e1e4a988d48d2f1e1c67c46598daa553a227c44f0405175670181751d21113e2ea820a87af113c6c1430389463f1a128c25f02e6150434b8acf04a2199432c825f160220ac79e8c4f070a0e0470682db0a722c1c027813302620b841eb826503660dbc181960484cb09941368369122a346a583c1af09ea3944b024b01959e0944332865912ff48dc421c0f112fd1a5e12f8843159e09448c1916d036206bc9db84f50cca19641c8812f0d2e581415782472dc604924bfc6cd2d71243e3b7806484a309440b9825e90931ae48a7446788ce2d5237ec0f3165513de0d781b109ea0c142af82af2b090d9e4ca8f3486670e6482042518a4a0942135c4c509ea0ccc27b425184be452c2138425229a09ac56786e1009e04cc8c180310a820d9c1aa882b1b52180405683810e0e094423781ad0732356a370d14b098a14e429e84f509ee2c1c33a43338daa2122135cb13159e097ca8e958906661bf41c2827904d60e042a085390a7a06bc0d9813306d20e1c8a593d7084a109c33a803103ae17d4bf886d528690cce589951d159e210c12f8b1912462c048a58d6d229a1094a14897f121e1b84b01833296332b3c12f914b084e549c33a485190a23952589d4b504bd2c3662f952695bb)) (q (ReplayFast.packedGroup 6 0x2a1419084d9197d063691b80170aa6146c124915b27ae56240c6827f07060a9e2c283be84ff48dc8ad84cd0c7210842328649120e248c2f883850cca197448c827f0a5e3034c368c0e84ff3be46d49433064a047c13e8de1054e33fc09f821f09463a4c7e5418d985e2f2c61686a70eea1a24432877f031a06540cf88df04fd06366d48113037606345724775985a1a9c34488650efe06ec8a046e598564dac27c4651947e20fc525439592ba49a2158c60f04860b6c86e937482ab2d4c3078da90562055431d83951d310ac691b8da9119e05541c083471d320c949e9839505620a1230ed3d125c915f68e28c4c8af721f444089c7053226ba2b8c88d173d15b6353979e866b1a9cbea886110221b9c31085a5066a2332048c1550121137663c89c6877f25b4467427f996e3aa42198ea483db06eca44403da30a48dc0758d40802f0efc4fe83bf0a36005c2a980410e6227fc50086a716e62184408827e802f0efc00b803d0aa6146c4ff8a0113221a9c5b9844910c220440f6442f8006272a1dfc01728660efc21784dd0aa60104061876717651376612851b14f2309cbcc8180893f38945d04449a86604940918077004a13348ad80c9068d0efe00b94330aa60efc020844901850efe00b855328660efc224c7670e610efe01e80170aa6112453e83bf0e61112601e80170aa61cc428d83bf14f6520435388611022112453984970afa293a224ca7b0e620494091807f0056009426688f722b617942f786e514ee25a4ba143bfa46e50cc1a3946501e21c64224807d31d60492144ca790302216c439917b24965dbc0f74181a7222f1200bc01713fa005c0c085530e6227fc50086a7007a146c5b98861102207b4020827f8ae25c8413f41eda46e1cc40e1851b13820bf467e81ed0f1e09fe7df89fa844f180c5a24181802e27f400b85530e62146c1aa818113820e042b889c3071a591a0c0c51b002e154c3988a0116e6219c39d88531322089cb1981811365089e28d8b7310c21ef44fb9395138506064c489730735005e00b803d044e154c3988181008224c40614181802e00f41138553184a146c53c827f16fa0efc1af81ef030109fe53c8731184a146c38c827f05120efe613833d17410a261af81ef1b5109fe13f8ca10a3109fe2628b52844f04bc2a98a79044e2df41aa87b710a21f5c26e42278e621c6c38c83550f6e02b411383811175089e1af822703de41ea113c38506d21fba00bc553002e010456780c312621cc200bc5530e62005c49885530e62005c3f3803d0aa61cc400b871b044e0e0424f4227a46e1cc438d86d3098a58cc8a5890112461794be683850d721fbc2b6857a802f00f42a9861d0ca20a24398878f10ba005c5a98b830d2e0e0c3ee9508802f48dc3988a7b14ee16946868697070656241df88a304fe4f0405796b9004e19141138a3920aa1dd400b4289807a154c30e86510e621c6c38c828891970e0c6284289a46e070c24f885d2eea0e0c28787ef1c1a0a22328c731070219441aa8b830d4725a445d46518e36127a30ec03d0aa6232c2bec91103db48dc17e81c30e62146c38d8719120e0e24351850f11be17c4b6985f30c3a23ac2be81ed089229ec53b85a50ca1232e01e855306aa1cc4488890112461c6c38c838516ba1fbe91b8ab904f2143cba58e6e893f343447f882b0fde193413b849e885f10bc2a9484388425d9a224c2a7068e54846f08fd7089115b68848289851215b434b47efa46e20ac47f8d0d1086193424f47d7919607ba300cb531b51166eb1a886d0e6e3b9a2ccc531259115b63268600891b166c6a188a31b0500f628d859d007a15b424689fd13fe2804353987516e515b6a1984f5080209aa246c03d0aa62e1c2cc81c30fae254c9948a450c86108417c848d22d21fbc1c19237084221748ad86992abe4d042b691a48fdf146ca19859d246e488c48385f10be619446f087ef09f221844088a25184a4d1cb2b4a25a1da1a9c20c86c12c49194653c8a250ca213e453e465190c6205c328862714712916522804100e9291628d85990b3a1f06a1987c10706233c771896d9d4206540cc8e8a92a748dc2e0972b0da255ea3e0d23710ba070ca19922324a25b4c17387192af601dc066834714f228945828b7b16ae45bc31387c08b3348dca198125024604bca7b807f00fa01dc0158025099a172405788f722b61b443c792cf283216641a3904520760e144b4981e919f3d0cbb681771a55201e9ce8a5c8faf25b49948e7f2e562caa379cbe1092a3012365ce990d963abc77a40f19d323bd48fe8952807b146c01e8553008203c437987312f1215c2379c553159e005439846a5884e04ccb5740f18082030c4ff89f71396125c500404190a61cc201ec51b007a01045c38b7701e224c41c040f1a46e1b4c262859d0a3658cc45f89b30fce34dc3528a010de603c4430968b184903c6313898923d1010601e84c5170e5d44130804112461f9c1c7923710561464ac48f030bde03c415c4041926248dc13086d3098a167428d838106be58cc3f3914d0a3234dc21383550d4a033c3eb8c2503de36a4451968b10c24e740208a968faf233c5a88bc90bf206ec40387d7166101060dd8b7f00822cc2467d48110c6218443388170e76233cbcb85f7178e5cd43838b672c562c8a467c81106aa25a452288ce970f) (ReplayFast.packedGroup 6 0x48dcb024561a46e22fa287d2372ae1141691b9560854b48dc15244f3a46e559a277d2372af50abe91b82ae864748dc19144e3a46e196a26ed23709dd119e91b946688b748dca324449a46e51aa217d2372849109691b8858821348dc0844407a46e46a21dad2370be10c0e2fb96f485c75b4c556422783763f720c4cc412f2e2a22005c523001505ae21789fe816329cc53d8a79066a29da020d39d2902309200bc8132625002e28d8017076a002c020940b0aa62804396827f06ba218c3f48e7502d5010600580170a36502c0208a03031250d435d904305c637ec12e8c9309ba02c4317822706fa14c442f42e3888e2dca0c4c51b001606220f3c571142505ae4ed89fd10fe279a020c0172816002c171842509e6154c27a83031246452c0208133090a0efc21396ad02d600c420381e707090c86436873706411096171800b0a36109448883871366484c436873706422802212c00b1402002c171851b02610d7637b8b73268d0b8e0058a0284ff17dc30189de826f000c4f040f18af6277a005c017026e502cba882e3246e04dc2a9801728165d4424283bf078201ec203800b01e209241ae86150702543c41588bb1a1a239cb5c86d90e362e0c53d424987063472078c00b077e0f04203808100fe01ec242872d0a3602744ba811f04920d74266871907060bbc8ad80f11a1642b43e0864d14f1002ea0583bf0782101cbc5808100fe12144808923120e244491193d102761c6438d8209049209fc1c291d50016109c2878ebc84ff48dc45f832f0a1e3742124d23731d60272078cb530e4e03c409e813b004a01dc0644137802e502c09b812f00de13d4099816ba29612141df85e510d504de09b8a7d0a3609fc124812f00de1f7cc57816b064109fe00b940b0aa60924097806f0082452c27a8485077e18243524249802e502c2a981370a3629fc12494350daa1cc412e827f0849092628d8017026e154c53f940b0e62097453d842510b621cc8f5862f04922992212d391100d0eae09783550d450d761d5848485130a2454b42a792d2245209bd237002e146c0c78b870c92154c24285630c120efc1e0807b00fe02041f28407054e5bcc224835d084a56240578f03068e009428c84c5026d0a9e1df80b3054e158c1c286b7064a0c6c212c6971b521e1c3ce80ad04421b6461685b50a5e1fdc40243bf805200bc21288f6872b4f0468092e8813b048c092802d01390e46210972e813b01fc1e04017802e02743968552856f1a34271409d802e146c04e82b714060c0c5008a03229a0df44f086bd0d4e452c2f285e930010df64ff86bd0d4e491442d88730a2e062c649891f13610c0e28d8a01017f276c4ff86030d7a1a9c37780bf262227ea15bc09d0a3606265018189140106361a48274831304c436489db13ee27fc30186a70dee216c43991f10a2e279cb9b89b2826326444ed89f713fe14bc11340bf9322276c4f397df23a64912058cc7913a5027604e806f0aa6005c28d812f0fbe02c4c578189017e4ca48a69237315e1b2418185dd08ce21c431d82db056e208cadd859d0dc2308438a81ad18a502fe2b0812f0fbe51fc1c1917510ae0e4435d97370bba21bc436881122a604bc3ef81c3017e35fc347834917624b9c2be40bf8aee19ac2de80bf0b7e04c413541898a360624994818c86434e749c88bc68313146c27c816b90b621cc0c440b1a46e01bc262812f0386248c48f914b22b622fc1bb85e5082217a435d8321185e2d2c37485dd10e221bc43a882310221cec058816b0ab219fc8c38c4a82d72f240b58b30864313e4430885b10ce2044439873b0642482428b91d90c5e2c7a190cc2d0d4e461a181d21310e221b44119153254e2ed45cf96431761063663c8189173e21b46408737273a2eba0c4cc790ffd02c657d8af315563464b21859d0aee2b6a04ec09d14fa02740588a7f0a3606249ce885b10e606340c58a6284ff216c4399209031629a20c6d311241229da0c4ca5d2722216c439818914da062e31791ea831329749c8885b10e64c449048a9082ab231cc6a936e813b02c40aa809d185606ec8a681890e262fb20c4d6f910e902760aa80170162146c0dd894530da06ec5e39391013a216c433816910e61cec8a6871324120e7c5fd8b9505822404282409d8376133c324939110b6219443388730efe1cec38992090312062c1ce839f006e027410e814b310e24fcae5830282ab146c6178bcb185a5e649c840b18a360634058827f14fd02c600b818d01620c842a9851b06fa05542b6859882ab146c0aa96d3089218021becc0d0376251429786c71fa23eec7e58711007621d439d839f073a0874072815307290c862a98bef185a30442968bcb185e1a9c34488670e76146c0aa96d32f362dd2058c18d0a3602c453f888314f609245328a5b08b62a1a13fca7b14e60926124852b14c50926531882514f902c60c6851b016206ec13f8249064261b42cc43218376382a124c0b104922fd45758bd10a624bda13fc1bb17de2f2c5728c11013e14b467b40b1ab1202c40598347004a01dc09b42498a5e1b1c372418da46e005c1249237031a005c2a98a7f27ae562428d915b0d320c841c1882b11a6233ca19953b04fe0d24c0f4321a46e456c34c86390842244448385f10be6182432e8a7b14fa220c353837d0dde28e4ba48a7684ff))) (q (q (ReplayFast.packedGroup 6 0x66477042b98436400a15ac60f080d0ac6b7198a316650a6630485bf0ce104f6396813c84ff125c605425f892e2cba124c6250c4e2c6a113c6c3271907a61b18b9e83cf27f44ff836313f5060604b83b4827b12b42a94137826e271a098cc25135a03e6b2689c481e72e14064c68f178d02fe1658f7e802b149400a40918376614200ac51b001614f4048930d017e510c0648015293e12b425a80c3136603cc50b81e9141503ce07880f3139a00644ee40f38d4e125c5cf89c9138e5ef421640f1942a274c4f8966f141100560058091017e032429e9443261a146c078801501e604c4915861f136603e40f381811ede2742098c0f3026203e409e8dad0302079e4a681e6827b281c09e8a1283d327ccb3789d4827b27bcb3789d0802b002c04880bf0192030c00a812e81e3510c24984a7237e0be4079813101f21a9c07888db023b281c24b89d081f3285c1b18a1a81e7225c50f8893184a274c14c89ba819314f471740bf8122002c058811d017e527c064899d1316266c24b8992819361fc29e921f071e1a64256930d0976527c1f084b5097a146c07981e9299a04ec09e807d0056009410380c90a3217bc15c80f913fe199c4f341e9868e4b442b8838305c502fe08e80b1001602fc0484181859616945ea40bf8a3614f40c098052f9602fa0c0d30d092609ec4ce89971332266c9ce86210bee5452098c9bd137226d419a89b6823b02c4005853d01224c3428d92391366047425e84bb293e18dcc3f84ad096a0f8432d8691239a0604a66813b027a01f40158025041223dc221899113fe04c450281fb25a904c609880f9258614b44f341318aee4594296813083030d1c4ce89971326266c4c786a7079e0d244ad8fc5266e089c775411d81620244005853d247226cc98684930a36047413d98052f9e02fa098c9eb13e6489c4f640bf817e04ea08ec99d132e2664310873e81e7282c504833d139902fe29192fe8163002c29e8091261a146c05f85232f9e0efc1f1811d016212f431b987f243e196c34c838f0a3217bc96881310fde29cc171825f01e504c69ac813b027a092403e802b05b6081c15c40b18a7a148c28d92ff2f9e4c34c15813b0d321fbc0588a7c823b0efc98697cf07c648e44838923120209fc25e84bb0c6e61fc1e0865b0d221a6428c85e5084e0c840c08b21023a04c20c0ca8506920ad40f4411d80fa08241f180f3315628cc08e83251c6504c6249890d29ca29cc07981252da60ac453d8131030103ce3c380f31b5104c609296d311e6218c3f48a59026228a2190d7cf16421fba13fd1cd2f9e4c3497f813b068e09fa171c8e3087a1e8213fc0b104fd0ac652f8a41152629bc5188633107109fe54b8a4115260d8c54d425f87020ac41c14227aa063d520c0ca69146e489c53340f389b2135c2ea8ea6817f002c29e98050123024450080bf00de002c29e825e817f0244500809114fa02fc005853d0a46131413f87ee817f02fc048800b0a7a148c0798a7d0b32089a079c53d092612b42108a7d01e61af4113852f17a630ec2fc890528da612c4388c3115da205c7419785167503ce61f81bb0a5e3f7205fcc2f0123002c28d8181095a12d404880bf01e6280c1be89d90c5e0c848f5425f85c604ba05fc0910016060425a80f30a3602fc50141318c0647b2079c0910016060425a853d098a0b8c12f80f28123002c0c084ad0a3602440378a030262279c29589f6826327fc41289e68123002c0c084b50a3602440988a02856b360cc5585d88123002c0c084b5095a12f429e82b50b360d5404885e10a22248cb6998ab07ad178629e87c10d3e057c595459b812229ec2cd8511122223a432d834903d1166e8b2866d25851446539852b14e10d762978b58856b002c0c084b50a7a024453f427fa86603ca0c4d1cd056a1a5a0c0c5230312002c28d818104fe0d7442d88730a22280c5aa91ea8a2309fc1ae885b10e6131424994c30fae58d42cd42e38386131442e8519229e17942f785e908f61bf428884f483030b8c28d81808b37178461241818b360604612885b10e6178600181ef2495166e364844685c730a40c4800b0a7a146c8a682e304be0d545c0891485c72e5cbea8863102e17dc249859b0fbe31dc32998af123e0b8a2cdcb97098a166c1c98a7f0f864b4428c459bafaa218c40b88230fd217dc24985610d761b5463b859b2bce06ecb698fdd15ae2bf42f08af48b37298454e888b152903ce6c1851901e6604a0c4c523031209fc28d8a0313fa61dc1ae41898a3601bc0c487f70b35111e22394808b37166c14447f780de002c29e8091812209ea3f7c51925a20d1a0c4c06f14fe002c037853d0a3606ec0208fdd1fa6219c39d818909b23ac459f8b188faf279450e8a21111628623e0cfdd1aaa05dc7b5477fa46e2c9237ed2370df91dd691b8b008e4f48dc4a146cda46e1b3238ad237157110ee91b843a812748dc04946f7a46e4682377d2371ce1198e91b86628dcb48dc91746e1a46e38aa35bd2371cf91a9691b977a8d4748dca344697a46e34e2131d23704c50ef691b83bc889748dc225468da46e259232ed237126d0b1691b82c48cb748dcc3d464da46e57ba300d23728e117ce91b95ec8be348dc91245dda46e5eca2dad2372f51161691b97a48afb48dca31457ba46e5cca2b8d2372c7915b691b96548ac7) (ReplayFast.packedGroup 6 0x13f4047854f00be023c83784fd00223b040278f7520e60fe405184cf0811028e047906f00223b04795817d2c0204043af8777299a063c0d3816f011636fa02fc08f20de017cb008f2a80bf40fc02f8d15011e41bc3b487cd0ebe1ddc795817d0202023c83790710a3e10a4ac490771b7d017e3b487fb0fb61d843c287cd0eca1e4c0088ec10146039c02f80db01a6140c7c78dbf099e069c22e907109ae4182073d0730816023c837818700223b040738f8f02ae03dc4858229045e404c7f8851f0a420c2c0f084390bf9039e3bf81c4814713f42a5808f811e41ac29d853720d2004476094331c92028c6df82871f1e038c3bf8149038a1e14939853720d214ec7c780111d82013c1df83090a465c4c17840a39f1e41c4795814902ea0f9a047c0111d82013c27e80150a7e41c404784cf09ae4184a7580111d823cac83483f520e239240a681010146345407784f300ae36fc25b846f03424f6c3f8875908521d8c05980e7022d028e01b80111d823cac838906902ae245c0bd80a3031e07240d380571b7e11bc9ed94030eb241743a1820d07f5028e00893ab1d81023e05180111d82013c27e80150a7e023c795906907ea39241d5c10112f502ee0a6850281470044760804f09fa005429f906907ea41c405180ef09e6015c6df84b708de3cac04581a10fe202ec21487592b3202cc012945901cf392435a8037029a40fc82782791fee1d0a051c461011f0044a198ec08023049c0478f8f00221dfc05190690a6e41c483584d9002a01342df81af114d028e05183ab011e004400f80148147028c6df83ab011e3e3c0b090711e5611bc9f584cf09be53bc83040a38756023c7c780e30efe004402680a32aca116cac480e7002a4edc22981612da641748388f2b0886030c919858b041a24b48304443811e004405183ab2b12114c82e803b009a00549db81c32a9a042407e816101ce3e3c0a1877f099e1424274812d2afa41843b8820d1011028e0478d151e26023c7c780e302861dfc0e2878524e6110caca80a320ba10a4a05906120e2162c795444381123caa1d5ce4901fe023c7c780e30efe3cac0ba91b6811f110c8348f2b0206023c29d907120d6067c26c83f52975023e221854b0e1a39240ae906f1e56040c221906920e2067c3a58d1501de0eac83083ff125a023c39a84cf29dd023e077906908ca11bc6df808f2b12116cab295170356090c78891bb22fa575239ac19f020614cc406880f0ede1f943ad812d00c2016cab5849d1b7e10a4ac443ab833e040c1f4846b09be14cc406880f0ede1f941d5812d1b7e016cadb95888e1b41bc0a08f2b020605f408b87690f9a110c83490712a92147c26f842908624184a05905c88871514838906b088641741f898e51e55110e29f84430a291026aa88f2a80233e3c3bf854f0aa23cac0818f8f0f0e41bc83880111a2a23640448734802353747c787871e5610248388011095a1c342c5864b20c11c367c780d52b1236fa008c96108ca00442c58e8f20c212046df40118206050c06a8dbf0e1a418426f91e30022638a3a5c91702fe022421b874b01451e860bf80892fd50df626c837c8e7f585439f4787a0de05e4795477fa0e20654795473f89ce5dd2366c0ff28460c2cbbc46b582c603bc7248f2b020205f483790710a7e14ec0e5906920d6063c097814d07ea0c1c08c98e50ebe3b043aa81a71b7e12dc550469f846a23d2236c69f1b9a426c23690928d3f1a7c6e2846b1b8d1a7e23790668be3182c2f8466d897a53ea333ca23141627cc4788a168017002c2aa464ba4c2144a319c12f0a8214ec27a80c30d0a1c0c03746098d0a0f5a00dc17b0035178609582268bab119c8da45cda37e0034254c0150a9d09de4bf86cd04ed0d462548351073916fe02792c48b371ea44004599a41e21d2187c42b061d15de1bc812e881b17ec16887a3102e103222cc62108b115765668acb092e2ada288c72b28850bd617a86230686599440589130f9e5c9a253c2fd0c010f5e1eb806e883b0d3c55a430f8c4617ec11d897905a220c445c839b0ca60e7c10c83f7029e15720efc6b52ab504a636486af05e60d0c22384a70ffa4ac48e385cd23b2244c437887502521ed43de873b27da0c3c5e7962122e2085c0e781df280a1072253c6c910c2216c43387bd10e61cec9c7924b033245c2223c3430d5e555c1cd85cd297910f600a854c885b08f489e917b0f9e1f1c40887bd05ee5b9435398392cae0d3416482c70209060698d8181019d103645c840783b224721ebc12f1a5e030a1e8c3d131862d1c2d58b4887a32d0c4648b408757036423683d086fb051c07f941a85131a9ca6740ad802a0a2400684fd0a3602b46128041a68e4dbc9758040815b0054144837d261a0ecca1b8c910a6e1bb4c3f83350d36101c4c886370efe487c1d5923905ca5b4c4b480ac87570e3c7a88383065a0eaa1bec00d076650dc99f837d184a0d24216437da61a0ecc6488537267e1bb490f833507ae48e41be834687af0e3c7a882ad11950a2637683d7002a146c20688d50a4629fc2238288885b42947cf81991d9d0f5e2168991085a005464885370a46101c1eb89111b0623a432d442d802a103699f827a880f058432e959b18ba14621ebc3931036267a1bec0cd018e00a404b864a866b10341b8428985122662190d0e91f6a)) (q (ReplayFast.packedGroup 6 0x14400e86ed1112014c02692ab04d22284037851102e506ce0d9804d009e0d1c45241b3809a013c0d74051a8f22224029804d293e1cb4955921f09f206cc16782bf00a60144026804f068e06dc1a888a90592226a167c1b31112527c029804d25561cb490f84f9003a1bb40278347059d06ce444949f00a60134955872d243e06cc27cc38b00e9007627c8559003a2224034806700a601340e580c32556527c29089408ab30074034806700a6013427c81cb25562504290838b0a4f1cb490f452180ce222403481cb00a60134027806f09ea15142a3826889f30074026804f09f206bc45944f9809a013c1a3401d9112148403380690396182c00e872f09f2007c2f68326803b007444480670a4e02bc29080690396007c7ab45218a4a222409781c3305114464448053009e18ca27cc52522cd0c5e3118316836f013402781b6896f014c027912b312644421d0cef1033a37ba1a8c04d009e06bc1a388a0861f0b2c6d142bf87120afa175c33720fd0b3e45988af114e125c44f42c983f64aba163c33720610afe15f8d6f0b6908f616588ec836f06bc1a388a6836701a403381ca817b02f46f94191adaa47040cc81911e6d04f617b9673061e4d3a07dc5b72e31006600c8511027900668a682f901f6006425b885313a103ee175813c803304f425b801905d6309200cc13d05d60d2407d86d106be006425b949315dd03ee09e8019096e378c61280fb06925c4209ec13d293e080209ec13d003206cc0db823d261a0be44d98593142908f609e8019069208f424b825f177d08f600c813d036606dc98694931556164c57941b78e5a08020d9c13d0402214c00c978d071a031435d81b30372316411e81b706922bec163839f243a4e420dbc2f707421f4c3de833b024e06da0d9c0c50365097e1cd921d229104f6429813d15822e2c12f80c313a5097e429978926222c3c5cf862d1072274a09ec201293e097c100885300320be44d186a706921b0cc4e886110ce204439d86df074613f40dc813c84bf08044298b8d15861cb4429930d28862e7c588862d1072275200cc0190a421cb4ac1423d8aba2efa00cc55910a614841c6859b04be00642ae823d05ee125c2e192530f96219c27c82c78a36091211ec6cf099e063c5608a9f117a23041a486a722920b24163823c8033097c42985210032527c55e401984be166c1c682cf177e2bac00c8aa4859f097c2cd838d15464a9c3e5886728de13e212fc59b071a214c29086050586097c16788690f96219caad949f16710b3ea4f8b0a84bf0b3c16682c30b360e34429818f099e1b3c12f8b0f11c223741a486a7313a08f6430886710221cec9b7965706a20e741fc823c8b370e342ac859b05862cc22cdc55915c5091639682448ab30bac290c4b70ab2510c29045598e560802290cb2d05862b7a281c2c3135513fe27f8b3689e70b2c4d944e78e564c3225bc649040212dc395837e896f1924292820087975c2c9944245895a46fc90f930d079508068a680b4823b30745969645254e1a2c2c98c150f920d0c161882316de5fcc56f40b5816a214c17c8c25023a309a05ac2450c86080425b80b5031e139a05ac2cb0169139e597815585ee17dc3538497306e4c043dd884f2cae16bc0aa423d85f256c205ac5f70dd6189c11e84e7238e19fc341859b100202d43e4881710525e1420891e089cf08f431386eb10c6216c3d5881722f65784bc29715016a124cb7d4441a9220e6c34184410fa112de8a682f91401119e598836318410d5e0e189092ee90aee4928b9e8403214c1ab85f70dce190c15d8b9f08ce0e34bc697890d760be410089d288cf214c15d8b9f16120d8c5d142bb90a60d5c15d81c30da254a42fb8b09053a2e8c31382cb2cce1b0c1a48b9d27021674475435790a62e9215dc853025e275442982bb173e1b44a948357025e26fc140d42d0502218215dc85305750d5e5b88faf161d0aee15d812f13a50aee09785a5137e5d3c8ab42018402208441d80c506ae5b3c11b82ba86af156431085a50402207c4108357107610445fe43e380a60efc1f144618a2a144c2f4980c88bb17e4c2394a52e690a0e30782db303a0744141442188424f5c31c864d23850db631185fb05a208ecaac8979106e0db217dc43305f5114e22981f288873cb40cf8ec2860b0d7c385899f06be14a4a5a8883060a477c001887110da21d45428a6d0f46454c39d852b2cc228bca1391a30ca10c16385830488733e7c79d8195214906960dd81692ede1e040d2440b85ce0042204ced903223ea21fdc37924cd0f9e99593ab0da6119a191c5d509da4cfa187c59d0d0d0c2612686f685e3188c18791f4850f05e493b4151908a5014417414f863e088a073c24f0c95023e0a883f92b610186183812e80bf041ca2c401180223b0402f813f00c241ac0a68e49020e039c09c406180be004476080611f1e053c0a4903f1c92041c143805f00c23e3c0088ec102923924083813f02710186795805f00c2023c83780111d821514834907105e2063c0e481a71b7e11bc3f88429086210dc82e8d15015e00a4b8942f1811e05cc02f813f002204ec760428789da139c191422f81aa3a14268422981da172a02fc08f02e60044760808f00be41ac0f0c15b009e04e4015892880bf0044760805f1c9253ac073c08f02e5028e205822880bf) (q (ReplayFast.packedGroup 6 0x77e52c81df232e2f220efcbc7027a17dc12581df1709092e09e81f70c4a58cc58a81ff827a0b2c35385f706921b0c7d79667291e4e040ff8b6283ef133c5db91bf0a22541a0fac3631785076e07686b6827b2f140fb863703ea2c540ed8bc30e5a092c5c282df158e04f41a48bc685bf092c5c281f5162a076c5e182c30b25092e0fb8bc50e5a076c5e181f5162a18b40fd824b158e0b0c11c928d0b9e1e9c5b187370cf62f24c4e8bc684972f14307824b2da62d8a125c1f7178a527c5df872d03ea2c540ed8bc305e60d0c94d8fbd0b3a4a545db41f783b62f0c0fa8b150c5a2f2c36291d910de1ef40fb8bcb0b662e142df81db03ea2c545e58bc30c5a1b148ec88710f564d520fbc93316c507d60fb8bc905be092c0fa42838f7a4e520fbc24b16c607dc5df81db17861abc1418ac70c0a0bfc9058bca85ff0bfc5c2885314b24e545e38f5b0f750a0e5e2863b03ee2efc1258b6305fe2e140ed8bc30c1e090c3728571176e10443158f8b14b24e54094852d0f7e2f2c1c484788497092c5c28283179207dc5df82ff892e2f1a141c24b178a0a0c52c80f30e52510a141c24b170a07dc14182dfa32e2f2a141cbbf0a5e06944ed424b85fa59e4141824b07f62f22125c283179607dc5df82fd2cf229640ed8bc30c52615c437881104962f1a141c2fd2cf229644ed91b307122f2498c8bc7158e5e64c4e41f7978a07dc5c285b3293e2f2a0fbc1db17862f1c0fb8bc52c662f2c31486a9179247ac9de824b8d4e18a435f83492a4a5ebc97381ff8b3a2b1c3ee8bc083ef07d45e5949f178907d65b185af178a076c5e18a5902522f243058bc70d56549490485a110de2f043598b4e83b72f141258301179616cc5c282df162a093417f81ff178e1b545b1863506aa16bc52c81291792587c2f881db05b60dec8fc926b2c7e07d45ec828283b72f045b1812917920d3c56381f703b61cbc7fe42df86022f2c5e386bd05fe2d8c28b886f1022611c2ce82df178e1af49c28597176d0c06a4f82ff85fe62245e542ff96c62efc5e385af14b214bc04889da85bf16bc52c424b978a092c5e482df179616cc3548b8485bf092c7e68bc884972f1c493892b0b6a133c12582ff17960b7cbc48b85085a2c5217fc6d50386000c2538b84849717345c28a59038616d436a86010d420c0417f85d50a36092a2eac33d178d17360e185b50daa129a2dacbc70d4e2efc3609889179616cc5c285b514b259ec4368737313a16feb698ac68b6b0bf4b3c96d3162a5f1456345b38e1603222d7c12f13b5166e0018ae08abb0d3c0dd943d2665156635391cb0f5d1396357983c892313140b985190a6e388a0ffc6350b7607fc9a842818922280ca4f89ff09fa0a044e5855913f6157492f872b09c915764fe89b305965e1c4e1845914021cac4af840a8ab3139c272d83914010a064ff84911406527c4fe86d309fa58cc4d985590b3a16942d589fb13f2139cbc58a0109ca5d4c14089c28ab327f44ff81e70692139c33e8a0130b62152248c9ff09fa1af42ac816b0922213443991d9241227ec317931113cd124635e91470922270c2ae8a008ab327fc35e84fd0b3a166c8ec85af10e221bc436887514021e8c40b881122a61cec8a389c3038615744e5855913fa1cbc305949912be4a544ed89a72e2a5b744f34559910e1e94178855913f1157635489fd0a4215722d7c9ff0d4e16742cd84fd0319166e314862f13f64e144f3455d8f4a27e22acc7dd134d14f62f585e701da1092290c3790c7e463c288c53d0a8214e421e44fbb09a20da1abc2cb0021007600e835689530074254400b803a002a265c01d0b9910f600e843c896f007442b4299803a0a62056c01d015902c600e80b0802b007400a43bf803a0efa259c01d1d0d113e00e85b28783007449c43bd803a247a16ec01d05b90b8600e82e086a3007438b432d803a0ef2195c01d10f50bb600e91b085c7007426542cf803a2442164c01d12510afe00e890685630074491429f803a5aba125c01d124108f600e824a8367007442e40fb803a2432041c01d2ac501d600e890280db0074480406b803a48fa034c01d11f9019e00e883280a7007447d4051803a23e2027c01d11ed00c600e803080470074041401f8e5a008c20d801e809b0d245044023804618dcc174023803a0bf496e86370c1a516cb698373089e5b8c15885ef2a3603ec195822b05ca12cca7095a90ce1007e31b860d076a0dac90f401d809e2224028801f114e04bc02680530366122c49e801d12de008c033806b00ea0de4b5582ed047a23ba027c29f111204bc011804d00a606cc245801f009e01d4034837905c501a600f988c8047007c0288889004601bc4524023853e222400f804d00a606cc245885300e9008617e9678803f01444528bd7009a013c444801f0b7e014c0d9848b025e00740348021004601ac036835b296a131449d83c109f609a434d86d50a721cc4196832f0b92509c37d9360853f014445241b3911201a40338053009e06cc2a2853f0a9213d430481ca80a301340278051068d06de666819d192d014603480672b6500760d9806900ce0074ad981b6803b06cc028801d0dda2224034806700a6013c0e5854709ea01ba0dbc1b300a20074376888900d2019c029804f00d601b40db8545095a13d403788a7116a0a7c25b41b78366) (ReplayFast.packedGroup 6 0x1fb440b843f0c9e1e3c2ce978b079211d4af3894f0cbe26cc19e838903ed096e12d862510322804431914884b7280498e91e711ad000e8cb800313fd08fe02989ac8007000c07c8525140636bc11f4003a32e000c07c89ff14061acc11fd46d13f1000e292800282d3280c060c053134d000e4f380f9000603048cb8a208183104c2fc80532c6a26b443896bb0e12205c5b889d330a61e5ca4b82d305aa08fc0608a1527e605cc50440c1ac6a21bc3de85810d922f3c9c782f5191607f40a1879b0389000e4f380c100060e4438092f30c325c1456d88d71076204444740c193ce0a0c1c887010c32096c4eb89a3018205a212dc39125e60de412d98451076204444791971421096e380861925e6096c4d085ab0d861172141c0532c6a21c4437881711ae096c308828313460de45a789a085071844b5d8709169e26fa12dc9cf0e122b6a0dfd7cf037b14440b9413183521f9a07cc49513cd014e09881bd0d8e17ec12a83d301f226cc0b482390a2e144443887a30f5601b4029825b059103e61e9837f01f261343e740f9826203e40dec92f141103e60de80f9125e287a0dec62330ae21c43d183d10bf60b44363852f062e0fdc49797b7073e0e6c4b386810d0606f40df822130ae21bc3de86c709c20cfc93440f9925e188c36491d910e2205c44b87a310da454c17889d3050624bc07c413187a224bc12a864906c21604904887110da21d43d18823102e454c39d858905e20a6c50f941313a61484098429b86c248244368737053624bc37a851b22be27c21b0c29b07a2167449789f1270a285214dc2550c46192437483df13660b9c1b082390bf60b443d5881705364774234846f18ea45fa1efc92f05a20f7c4c8871310e2205c3cb94b513c10f7e1de83d3925e188cbff89d287a317ec16884fb11090e463958a0286ff3e344c84365830e50721a1c10313090c363b2800f31a50c163218456860358d4a69886c85ff14fc00a400ba76e542c00542dfadc65a52141c7030a2234ba125c37905fa15a20fbc0c103ee1b4c36887190a222e7c396872b17462e945d08b9b0ab249745c741f7aa52293c060872b17462e940ff89ca818303048cb8ba48183092c0fb80c1172a133c32294430e3e295c368852d319e0f8c88840c1899e0302125c24b03ee133ca2180c1149a27240ffc6a703fd0306322871f0da2510c1bf80ad077e14fc1c8884307be0304b51424b83ee092c23284cf0c8a1c7c3688b9f079e44441f0925b288a4f448b2424b83ee14b4a218a4e83ff5e6434441f783ee497c8cb8bac83ef497c5d586a703ee1a244e641f7a4be510c5288bab10ce1cecbcb89cc83eb474c98941698c920b44205413b8006290a05ac64905960f42009c013016a04ec0978973232e2dd453f96210fa61ed44088c2d278e0c34b1c965703b21dcc60d413ba32e280a05ac0130042070c7d598150e5662ba009c0210a52004c05a813b0d7a24bc0fa942716b62414436915303ee2bfc2be8b651386188c0978a47290605a4a5a91a306ca2da47bc8b6c83ef1af431182cb138604bca418a4683eb166c55d413b8c2e2dc45d1942706da2b8205ac0210a52185c05a8ba306da2b8409d8b2f07a652d4b3e413b860e468c60f920910da454c4ff812f266629ea05ac021060e19241a786ab120a226443a85a50e7605ac09798492f6a0b2c16881bb1452293c51c8a770afa0c12009c5290c46185c71b80b5002604ecaab947716d504ee00985290c2e38dc31189ff025e29ec0dd9483073e6314b3e87cf183e4d9c439871317d5004e05a85290c2e38dc16082d102762dc4570801323f20764b1a87b327d904ee16885290c2e38dc09d89a70c2e091c1bd938713f104ee35e82d1058204bc09d8a2914ea291c8fc834f115504ee16882cb0376241443a873b2f6a2ac457f8b6b04860dec9c340b58a52185c71b8749016a0b444d38ab115c204bc51480c9837624148a197b4816b14a430b8e370c461d2405a892f2c9a2dc205ac9a715c204bc35e94831451008609e80b5179600845e480f3162a03245c2813b158e2f1cb3597c7178214845b1413b816a2f2c09e862323d621d439d80c9170a03cc58a813d05965b4c5b19849178d032605a80c881e700845e4813d016a2f2c09d886f10221b2407981f5158e59345b183792d562964c2589da83eb00845e4813d06f62f1c4478bc1231e14443a441df849a15ea079c0b501e504ee09e80b52c6a2f2a010c13d016a2f2c311802116c650b49f7885a8043276c0108a59027a02d45e5963510ea1cecbcb8bc6804304ec05a8bcb0b6600845c2413b827a02d45e58623162a07fc5e340b5827a077c5df8bc702761cac5e480b516c6125c0fa8b8507122c5431381fe816b02d452c813b0e5607dc5e441f5978e04ec3958bc90d4e077c5df813d0692125ca4796c7170902d609d872b17922f1c0ef8bbf027a19240c780b5176e15645e186d10c7a48540aa8b8482774c340fa813b03be2964a66813d178e2efc3248bc30b4a187457b41f5978e04f4a218b15261a07d209dcbc70692092c52c813d03be2efc006864902563b3c9d5813b002a4bfc2aa424b94b204f45e381df177e454434884cb07ce4b7a0fbc13d03be2efca16828310c1077e5e3824b1792077cbc48b15027a07dc31281fe8497077cbc48b15027a139c5e18363178d))))) (q (q (q (ReplayFast.packedGroup 6 0x17c420403b80be3b6c0148e6501fe00ec7d680db00b646dc014803b1a85016e1d5803b80be3b6c869803b00b3067c7a3403b807601644c8805f1db61d7c3bb8f47051606646ea4059805214ec27b403b80be3b6c0148e6501fe050401d89910a76059401491950abd00ee08b8061023100a67a3805f1db600a40cf90d28053017c76d8103022a016c86280290a8a017c76d806b219500a601490cb022a016c1ef40298eda1de40148dd5007642ec1f8805f04363b6a01dc05f1db6040c02d90c5067a34b4044803b21a205fc0b7403b80b6431429f81148053017c76d8103022a016c86280f702ba022c01d805901a6035c696904f00ea017485d8403089a56d401193ad080a00a43ee83c280bb016c862811502ba01d486a876d00be3b6c02e901f013a43041fe806705d502762c1830280bb045402d90c501ee057402f8edb008e46b411283fd21820e9c18187330b02073410282ab054210bc225403b8116017c76d81470ee21d6c3b68103022a016c86280f702ba011ca9e828d00ba413c03a90d5273e400c115802308060ff485d90c100760e9c18182510e66160480f81cd0409017602f8edb028e1d6c08a805b218a03dc0ae8047292a407c05190d507f2087c9cf953f2a0a400c85d81eb1a59016e08a805b1e8e03440748dd500ba432c02f8edb033a040c869884108de22dc032405d822a016c0778d2d01d237547a3805f1db6434c23784c70a76434202dc11500b614ec054805b80be3b6c7a38103008e432c0a383f500ba016c69694510ed6434c420819f00c9016e02e811502f2432c02f8edb028e3d1c08184532176016c6ea819d11a21dc4035c84100c9016e02d811500be116cab281ab276a210406189f680bb05e4865811502ba083402e806b1a5a114c85d809d0852053c86a88f507aa43020a7c221029e41fa04ec1f3022901ae106811502ba09bc214843321760274131806b063e0ae486a426f80ba432c1fa805f1db63d1c081826f094a434c42087f5033e243a137c05d21960fd402f8edb1e8e040c08a815d21a621040cf834300ca16c43b890d50fca0f4434f9579218105e6249854a80b7016c85d817921960fc402f8edb1e8e086ec7290d2833306ac85b4179858a04547a3805b2176133c02f8edb09d2434c8608545033e0e9c8628e2d08d61f64406853280b7133c08a805f1db605e47a381030a8a4314869819f033213a4860846b0a66203440787d90ede1f94ae2812d074a016cb8984292af10666162817980be13d41d4811502f234b4229897d0a9505e602f8aa909ea434c86584cf022a057476d940b1e8e10a4081819f00ca1dc43f2817921a214fc86284ef07ea037c24e86d5316105e60cf87a0829f087c10d8215209e400c80f826f029d0456254816100be3b6c7d690d30332036c08a84cf023e0b1401680fd1e8e13a4a7f828724ee43043b890d10bb21f8c29b9575218a42ec23595c6822b434c2548fad01b6058402f8edb1f5a066408f82c5005a009407e8f47022a43042c584df02f21764a7f90d12a4e1dc4aba90c50fc6573485d411587fe0c5cc2a405f854a0bd408a805f1f5a434c1f0840b267e53ac7328f47029208bc6ea81ad216d102e02f83ab9f5a104c869426789fa12a206dc0db04ce34b217ac05f1f5a0eac732814905ea154c27590c1218a133c86983e10816104e0ca8f4687c3017c1f0440b87d2045402f8fad31921e2c3c184290f8a571cac890bb074a5c4a1d5c2f500be154c27682c485eb017c254853702e50a9602f84a8822b50cc02f8d43022a3eb486982f51e8d04560c7805f1f5a50cc73284651e8e350c08082a5022a46da152c05f08ca434c862855308d6102a08ac0e101b603548278d2d1baa5624a8b844508a20a9202fc05f022a39941d58f471b2e03bc63943ab8826045426790cb087e43141fa8e6507563d1a21fc53f02e604569d5841321a6069c0d494eb2196063c7a38dd5011610fc29f8114887f3d1c732810121a213dcae79600822b3d1c7328101219605346ea818f218a036423793db0eb21d8c08a812f022d0456183934d01860452209c413035242da209d33f0a7605ca205cbdb21810f4683f8213043a086480f904f07a2400a1fdd3cb00f24672131d07f0432098c80143e1a866350a133c0e301c20354862904f1baa5624ab2861b088a099c28282a52a2d098e83f8213043a088480f904f04c643520bcc1791e8d07f60e780390422012406b83e10b5a1eb43c687910f32083c2d181fc87c3086c06b82930b5a0b5a1efc54521890f562b790d287a70fac1f890c1075242ea1e8c1d1237242da1e4c14d006e0fd4c65437f8b4e50321b0c4290ae50cf6226958884c7503c0168262862f1b542864303aaa6123c26d83d485eb06544c841d3875211fca2795a70b22074c23d83b485df466c177425ba10a068c6e141f59bb207d40d0819f1ae907d66c581a31d1903e60fa989c8007000c50089e701f2096c4ff82f52c6a21c440b88d7060616744fc87dd0602270a17ac92f134d096e12d8a02856f14c42968a0c85073adc095852d079e0ada12dc00313ce03e412d851b050627fa14dd2ff31a1096e4ff80f913ce000c12d8625085228044fc96590d4e579c4d396f3138650b462388610b3a16943de89fb29925c62141ca010d4e104c31285f9111649144fd88630fd2) (ReplayFast.packedGroup 6 0x6402d8959005a0c7479a9359132900b602d81230216016a00cc05b00d62564c55806b095e018402d8019005a093c03380a926b2026c06b839680cf01ac030805b26b2026c06b91cc805b179c2f2802d00ce021617c83d680cf17942f3802d00d6016c4ac812f0632070c2f180670a9a1c9c244406780d601840d685e50bce00b4240870f04e100b6035805b12b204bc192809d00c206b404d81450206011c0c780d3007203b4267812d01ae032c19b80850059006603584af12b2018402d801900ce063c09781ad064a026c04e80470206051406980ed0072133c09680d70196021404b8095066e00b605180db030a3614016403989f20f5a016c21900721db43b8927324760f9407a84bf0852504401640f58cc609c206dc4e31519034e0358061035a026c02d80a90a9a0f5c16286d501ae251c06940d78566034e19b80a2815315342a887190589019e030806b0032062402d80a90a9900b61cc8cf48033018403584af003202e44ac805b01a60b140169359013605140238f532dde1194151855112d20e4c1cb83251a5e0dac156868d013a1cc41578d851fda107c01c864909465c4c6c6402d8e32154200cd6ef00d62564030805b025e06b4192809b013a051410c802d00320914a138200805b01ac02d8959025e0c9404e803900c206b404d8103008e0c640e1818f2dde0f5c267812d0ee21dac06b8f530a9a0584393811f005a5c4c6c6923b28a2019a06bc50506d64fa2069c54d0173120c34b853d0a0901ae030805b01d20574c5e406180b650cc05c90b121ce01844ab406781c633d2030c05b01d205740e5812f03860c64030815d01d2072c2a380672eea1b5406980c500d6082a069c15d00ce5dd436a84f528b200b4015969307b902e6873805b0172070c06980e902ba036c9a68b3d1dae011c08180d7062a0c7c8ce85490a8e063c06190c7099e13d40a3812d291a1dc43b58eb528b25a9c9ea951b27a200b41e2820d209233fcb0989871a89035e06b80d281b7016c06980b9063a035e02f896a81a7034c02d80d72866026a06bc1270361034e02d80b912b20c74257935914d502e602d80b923060d546cf812f12d212ba05cc05b02ba03a459340a3961a3dea04ecf7102ee340a04dcccb02ee3aaa035c02b28b1019e34c84ee80b70c9c02d81ab1be101860978061269a030a02dcdb9064e03a402d805f00d6019c1dd854919e101ae702817b1995019e19381cb02ca175c1fa919d12e2067c1a4834280c304bc06183d72bba5b4c17c825280b7385c02d8ce280bb03a42e5405b8226026c0bd805b00ba37c202fc0e9034e629a02ec327035601aa02dc05b0226026c193817b057a028c02e80671d2a0184ac6805f0bae151406d405f82f6044c04d832700ba028c0338e9500be05ec089809b064e017405180671d2a058c34e881d1e2a0af4069805b107a1dc49cf948d1ec9019e0d483fa80bf05ec02f406182f6044c04d805d00b61d643b7883d099e018402f85d680c3044c04d8327278202e48ce405d8226026c19380a3057a016c0bd897100c2543474a809d00ba1d643b78067107a175c26780b98a8e182202ec1130136028c193809d1b7204bc0bd897100c2543474a83371e3a0af404380d300b602e4ac6828d0dc6080c02e82251e4d02760bd809b022625c419380a300c2543474a83371e3a0af404380d300b6570c0e581650bae019c3ac80b9022a0a342a48209261a0e5a033c17b066e3c74069804500b6026c08980370ede57ac41e855700cd018604d811312e2052c193869d057a034c022805b02f600dc07a80f708aa0eec0e4806101ae3c741b38293275623142678759013a1d0c2eb83e909d61bc206bc113013605ec34e80610776052c15e80d3008a016c01b81150eb21d543a1903501ae584c1f48f651d2a175c37884eb233d045604d82bd2b1a036e3718f6281af052c069804500b605ec04d8113006e1dbc3a19035107a0fa4033c0671ec9028e04d8dec80b7026c08980a3057a034c02d40a3831e044c04d817b00d70c9c07495c3039646740ab89711d2a0cdc78e88911be1016e0c7817b0226026c19382bd00b6175c2a28db903461b8c74a83fb275613ac19189710916070c383405b8226026c0bd82bd008a0c9c035818f013a016c74a409d8226026c19395c32d4a053401b815707f6242cb4a89710776115410e884a80d7133c0c7812b27563a5202dc09b022605ec02d82bc80cf1bc4267919e80c30c9c10e821712e250fc78a405d8226026c193817b0a8a175c02d817b00ba3c7404380d30136050408980610ee21dac3ad80b92b1a0a3423294171e2a085c9cf84731eca0fac2fa86f080c305ec41e805f89b23d8a02ec08701a6044c04d869d064e05ec07f8141006e011c1088293066e25c40b1805d118a1d643ae87570f221d0c3d89273103a3c54a088257039e083c0fe93bb05ae1ccc1db86b1093210542b3405d82f6016e0d18f6280b31414a8b403baa22072a014c03b00be210402d803b2196017c76d80291cca03fc02e94bb00be3b6c02c90d280bb00ec865802907ea0fc41fc83eb218a42ec86a90c11a86113c83f805f1db60cdc0e9901e80b7016c01d90cb00be3b6c0148e6501fe25ec80c83f507e20fe41f583d3031e431485d90d52182513c23f81d3203e0cdc85b907f03b6113c6e9405b8076)) (q (ReplayFast.packedGroup 6 0x627411c84590576218a004c009059d07ae1a48a8483b70c6c99d81d683a7067c0d08d7a839f37340ce8eca8333309451e8a97098228b20a7c6c305110026004838b071214440a7843d0332093c0b98513239a237c1a341998012053c21e849307160e24396872b14fa29ec53c8a390d4e189c187414f829e00241c583890e321cb42888199058a29e451c8329064e0b2cc638af88333053c004838b0e321444162832708b60d1c0df933e829f0e24396872b136628044ff86a713fa0d2499b962b134e02feb6989c280131cb41c4838b2d7a1444289838b00120e240d890152b864cd42a4870b017e25cc23b40bf8012542c1c4838b2b864cd4b5285490e361cb4288872b029e02fc4b9897101ae25c44d9856d261e118c165813c817f1a84004871b0e5603bc05f414f8d260f9c35095c3266a066402b8077029e02fe05f865906e502fe1c285ed0e2900261c4838b2b864cd4b5285490e321c6c1af81c305fa158422488c3065e0ddc00481d30e5a14440e780d71b7202fc0f741d3ab2e4eb4013933d0a1d073e28894dd261e130c01041cd85c614520d8c511049d06664c889731e6a5e748504179868e05e20c3c3f52c1506161128cfa82f306bc4c84107820e1cfca7541779ce63f2c0ba8f5881a71d3cac9402d805a034c6fd416f825e030c35483cc82a7003425440a9871a0e2c0c786a706921b0c0a980a916122324c1b87ea81530d2435380a90955054e1a486a70f1e0e2c1c681550ba22c220a0c02305da2ca2068c14101a100b60168dfa82970d5499a82fd2cf2570a060c1632a36054c0dc86bd0682052c1ce87cf10e624148ec862f0182274433989c881830d041ce87cf10e6241435e91d902de00a430f870b09a6270c06080930dfe19dc6fd416f8e161cbc6fd414b8296054e0dc86bd06820d5499a82fd2b8637a4b3c89b2829706e41a0986920850496269986913a903de50f93c9141d03961c1802881a7000c4f240d1808e00dc96b40bb87e20ee2052c3bf0039006600c81570a8233440b280190a82353c00c85411aaa006429f85411a920fd4c72407d825e270a00cc1c700fa05740b280bb00fa264406880a51a8a057400c8caf020200dc0ab8ccb02c6347c03e813f1aa203641fa804709b2034c1a5928a814b034403e899102ba05f465583f502ae0294c728db881a301f40ae80d11b722642068c07d02ba059405d80d10a92354a068c07d01a2040c26c80650eda1d840ae96010a9232d2068c07d02ae057405289908177352c656817d132101f605d819f00fa35542a48d4680fb03dc0b2815d0176067c081819d008e063c0b1807d196236e46a68d21192e34cc0738d13043a0394ab440bb81ee063c0ab816302ba059409f807d1936332465e80a5199658043b287690ff61f3466880d1199a147c66087db02e6333c0738cbb043a15246638cbb085200dc24983f50862039405d8cc32476135c0248cc51972121c13040d181a2321a07bc15701ee150466840f7833e618a073d3b92a420ab430785f281a306740d08ccc814b332c0be8c9a80af0294714803b824a029409781cb2d4a570c041803b2d2a03a430380e700ae03440d08df881a335ac0bd8c9880af004410e80f72eba03a402b80d11c3a365467480370296061c0148cf107020e1429d82471bf23d8423783f509460bec3248c691e9e39fca0a86150509036e0d0819f1b0102f60ce8df6814b049405e812f039603dcb5295c30106029406d8cab02fa337a06dc17f030e384a052c16f017a04bc2a08547039603a406896a52b86020c01d969502ee036c0bf8187086e25c470a803508de01140a983f52bfa5aa43f9821d042608649398e391c62029412a822281b705bc097969500765a94ae180830396034407480bd02ee11bc022854701b6328c6568ca5043a054c64e81a127b65adc456834f1139036e097803b2d4a570c041854112e202f40be803702de04bcb4a96a52b86020c0e580d101d203dc0bb846f008a151c0a58cd519c208741fa87452d52135c21480db27fe33720bbc177190a05f4644417782fe061c6ac416f825e1504b5295c3010604946dc40e7825e25a205ec12f0a82072c07b80e92d4a570c041803b017a04944b884b90e0d02f607380bc82c3363c0d18e94829f25cc4b841458a8200a209bc5411bf100ee097803a826b3bf416390a6825b1c640144127984a07bc8b24123992210f208fc44320f503d68a694b501e9046612d8ec4822f156c4c841158a3a0082089c5770185042e056855081eb278c0018a1a81db1cb4c1740db99b610c466f40c181b603b4382942706f20304c5a40ed83861c0430589fc81b7070cc18870081af26cc279850281a7067c1a140c7883213fa054c2cb0881006e0a6801a81470514366409d8cca1bba00cc0190579026e17c84f8812b038400840938a6e0bfa042c52b08bd01d60c7813480d70114726405180a20cb2033d3170125016e19580750a9500fe84490e30db243aa01cc03f0d3900b6001813680330064a4295888033016c00c802d025e019c7868959063a3cd40358ff91d2a00e41cc8f2701d60cdc78e97b123222a341bb86d530fe4a3a01cc085007101ae00c8f4880cf00b400c81ab1e9100b602d98b9005901861549184805b018400c805b12b200b418e8f351e1a0e6479380eb0552031c013903280c3) (q (ReplayFast.packedGroup 6 0xb421e94a10aa214940208509098a14642488c5d05ba08cc4b140418a121314158915b229612442f285e901020b842768560807b00b42a885250a3610f427e803b006330940208c26805b00b40aa803b098a05cc28c80710a764f4427a840118ba30943478126805b00bc0e481b9294252d42628133035204c4167915b077e14647148c73286617a42138031005a0a64711951b03ca12cc097807d12e662d409280f6805b0b3c64f802c805f00bc41a80f5087900be0179359007652d426285192f9e17942f48427007a055cacc96950cee309471281ef1bf227f201ec4c5005e14642138e29087a13b48da80a5021a00f41b7838105e900f6262802f0a32109c21e84ed014a0d54be7803b072602c41af814e805f13148ad802f00f604d40a596a50079052e01d8c2502aa0e4c1cb868f0296053a0aac7670a765f4a09ac03b00f6131421e80f50aa2146c29281350da65f2c2b0835f06aa053e3db8646826b309434781ef04f6212203dc02f00f610f405880f58a7205ca058d49f072e10f4284850b05ba124203dd6a500e305cc29d826a807b13142a085472cb22ba2017c7e7007a00ecb65802f184a38941a481ef210900be01e8071005e44fc2f485e52cb21314b5295c315d201ec2a3867680f701a4574402f898a150429d96a52b86501c5749335005e081c2b54071898a457401e853b2d4a09aa01ec03b087a142c03894372a3608d49e0807b007a44fc8af97e90cea4b3c6128ac9032d01ee21e9437046a142ca8d803b00f644fc33a8a7880f710f401d851b0a4a14e4bd3867921d22a640f78c79152d01c621e94b502e614e403d899100e200a44518b1280f710f40b9803d8a720c8201dc03b0c9252d426284cf22b605cc1df8519037e144404985e50bd2109c03d80150a12142c21180f5034a04d424693b7058a070c1d786d52d1a053c058803d068e0d120a7c45b0d4a0d1cb69826914e104d60d28649026a360c22d86a5015e0d1c03c8e7f2de60d641534135a76e0b140e186d5032503d62628519296a05cc324807b002a108c28485e90bca024c288915b0076133c0d79589010202c407a812f038606cc8a7819281eb01ec0b98281002902c66bc8da519ce28d41d84081835e45b42b1407b898a146421385e50c9205cc04985110a4a06fc8ad803b296a14ecacc9407155213d413591bb2d223f8403f808101620d6c1ec807b000603d44f093b113c901ee135808100fe0d6c03d84c50a3217943248aa9280e13d47f09691278605cc21395990a360efc09781350062516463481d528f60bba09ac08100fe0d6c0c783e5098a501c32484cf005603f4103814f058250c41de813518ee06d4622948119b2216c24a88732c6a2e620a7cd7919ce00448068047122e0b6413240b1ab32024c28881a52d2a31a42b28d791b4a002ca2c819f00562a2c0148207063a04d201dc649296a13140aa935902e61444049915b0a32109c0d280b12656055cacc9695021a31a401d81c318c6453cb5285c8807705cc29284c522b652d40d280b102ae00ea058c177296a05540b9851b0a4a1314288915b037e069404993590162123427e859d029e2f8c5f086c30bee0a220a7c1a50bf2184c3798495029e301a0bbd4b502aa05cc29284c50a22456c0d28519084e024c9ac81e303d202c4246850b09da0294abf81770c2612545314177a6b207cc298849502ed07ce383843883d3078ca5a815502e6146c262851122b6069428c842701264d64acc81e92eba1254bfb86a717d507a60aa81730a2252d42628519084e56649ac852522b6069404981e303d229bc24a975c83d305549ac81730a4a024c262915b296a06940f18519084e56645f68531092a379a0f1d4b5004105560b994b5098a456c0aa81a5800600820aac3bf0266452c21380310bca50cc32480930a2252d409784b7053e1b54b0a84f1078e170400a840f2b320f04634823103c5031e0638010823b5aec03e40a980121a3a000c6a705ee0d243618497307260dc3dd87d1109e0cec1ce839b2cae038410f83f900010026004872d0e5602a408e8155174a2e8414e8349291e2aec0d2838f0f1e07a20d2c1f70b0a00820aac11d01521cb4395834902aa5a1c53e415585ee1b0c1a486a7092e60e4c1b87bb0fa2213c463834d067e0e6c1ce9657043e03841fc874531b24a044a8411d80121cb4288872b184a2e8c6158155165e05cc08e415598aa307c31e86d112ed04763968c250e5630ac2fb800917460bdc0548a7b0a2204744ff81bb30165c1c356835315c2305c8ae8585079504760548a7b181a00245d18beb0a5a06944ff40a980121cb4054811d184a2e8c60f8c55165e5e2406189fe823b02a4396872b0402002408e978902aa2e945d08b8f173e15645cd415580120474bc480c30e5a1cac0c781f302aa28020f9c27f184d0476054818f00121cb439581e903e6047461341f382aa119a0f4cba103d22c22054c72d0e560804004878f0c7a1b441c6820b03fa2e945d0829d161207cc16585f704925e841a486c327022d6cb8d80a883fb0814267872b0e5a002431e86d10f1e0e34105818f03fa0554596895512a210b2102c72b0e5a002431e86d10f1e0e34105818f0186280410289ca841730945d18c2b12ee2cba102c49702aa302a0fecc27174a5c7c59841f397422c2455d85f70596) (ReplayFast.packedGroup 6 0x2fd2092c23706e9013612a86d10da6488c0638125003e2efc004894903d6090c1618245040a013412f8a08848b3f3c0ef81ff1869049612a81310249090e10d8b39044307fc4d941eb844228ec54281eb0db5031e03880c6825b4c641bb812c83b35b4c57540bf861202fc30781e913ca180c16d863b048e1abc8e3886110ce1ed4408873b27da0764bf186fd230e2882054d1f1015108fe27e8274847b07ec316828284770bccbaf40bd9ed602f477d42399d36068c6ca4237849a4c6a11ac26d026106664b684091e85004e0098198822f004c08b423380264b2a118c013184d08ae0098666844b004c5bf406f802601ba038c01300e1088e00983828443004c543421b80262cea10cc01317ed084e0098a6e841f004c520420d8026287a105c013187d08160098a0a8403004c50041fd8026285a0fbc013143507ce0098c2e83d3004c51141e580262a4a0f1c013152d077e0098c3683ab004c61d41c1802630020dfc013169906f60098c48836b004c52f41b380262bb20d2c0131461065e00986b8832718d415a418d81ba4a0a0c4c0130701060e10f82151e3105ee4f482b713e905de41386ca82ab0024b5e8030829f09ec4c8413b94f60024008813b14f2053c92f82cb1471053e009813b14f229f4004801114e60b2c51c84972472293a09dc01314fa29ec09d8a4f293e052e24b8a728277002491886bb24724c340088637293e1a9c5398a7714720d2431682c31452183cc0191c30b3a298c1e794aa826b004c53e41339ed614447b1413180260e12084d1cd27521552005c013001651640e18108824b0024014411d9ffe410412b8d2481cb004c072411380260e0401441059ebe39e40bd8d4c818f0b9c06340b98172062207bcfa1066641d207ac5790afe16f4b5640d7a9ea429a064c4ad252a5684955405b8aa2152c7118c5d02ca016a058c46321324232029c00300a502a60168bbe814b00b44fb4013802638a2048c2e701ae01ea029c9e500a6269201dc64905ce13cc03d401380121cbc04880131766004c05280910a2200241c8803b01522b9453f8ba7284e15745ba40a980260244004812f2d762b1201dc0910722004c01d8091001229fc048839100260024b848ba680270294048872f00120e44054837b06f204bc6148b7500262b9453f834f102a0b440dd8c1b07461f5440b87a30bf6027cb7382590bb6101a054c5112d91029604880091859024604880b10e5e3094054803b0e5e024461280a5047d02a604880a90e5e309406482d1014a29ec38988750e760e7c0dd823e816302a43978091184a032416880b101ee014c53d81bb22c61c4a054c72f0122309406480a90162144407a8a7b01ee2e548af811300a503de1bc812f00a503d639780a50122309411f872f0122309406486c93095032605480b10df602943978091184a188c560837916e226b40978a7b0376032456a81df0992555a064c5311ab902a639785110122309405880a90192029457040c98df6188c11d955908560db420693f70f3e20dc49a87c905e102a63978091184a188cbff80a9014a1cbc0488c2505d202c437d86230a221b24a5b9665096208dc2e188370b3e15ec329864121ae106c11e40a9814a02443978c2505a2132405886fb0c46144401694b715d608dc2ef857b15aa38d45788641076a106c56580a9000502c6048872f184a029411f80a50e5e02446128511015202c453d86c930965b2456040b18a2200b4b6480c28153188c1af86c905ee5fb453d817301850296048872f0a22509c61286c9014a0dec0b5812f14f606ec8ef88750e7625cc1ce40a5805a024430c8f8113fe1444048942716e204bc53d81bb06ba3572048c72f0a2202c406480a5284e1864054834f06aa00b47c089fd025e0244c4b9079048e4ebc0c1898081531cbc28880a5284e03245b740a581921cbc28880b1014a02a4b648abe819302a428880b11b5e03d4a1386192766272c09780f716be032452940f7acd62c24121938681eb14440588daf014a2b6c0928511016236bc0528adb0b560ba435e890510de092c55d40b1814a144437d80b12d7638dc0548aba807700ec06140b180121a3c058812f0df20294397851101ea274438489aa81eb02c409786fb0df2029428880f50e1226844b9963510de22545a78ada81eb02c409786fb0df2029407a811d155d03d6b1a886f069e22545a789ce81631bec37c800901ea02441aa8393015202c4355834f0c461af4374963505e6555c0c6886f112a31ec44c8913108e0b541698b4f008e051c26a891b020902c609d83492c6a16644df40918e5e02c40548a5503de02444e840f58df61be4052872f0a220d7c38480f501ee049456d40f5956626ac07a8a2c824b51dc20e889481ef03dc092963503822682092c3492c6a21bc43a8b4f0e76588451340f7956626ac51687b7169e1f4cb1040f583de0242052c0f50a2234bc397892f015203dc09297c70149049635e961d160503de397892f01ea02a412a8f8d14f22dbc0f780911c7903d6397892f0012127a058c0a916c102964d98b03069e04bc51e81bb255207bc989408193ca14bc5df407b8a220042038c0090e61010653f803da76229ea018c03b02a500beb5295c30b9100b6016809302e500b60de803b005a10f42a884fd0a36149401786d330fe00c2017c03d005e)))) (q (q (ReplayFast.packedGroup 6 0xbf4052408587ca05640e183312782050485a8107015100ce07b8fa1013e070c1898085006601d204fc159043e027a019c22d07ca4f0401940f1a16a02a61fc90ae813f523485a408580960124855901d09ba0744a768595087501d60708307063e39640a4811a801f00d4183818d0e82163400787951cb2077418f8ffe802f0004004801714fd00fec4e80cc802f04d44c8807514c600b40008649007e174c30286031452005c2ee80f280eb06c400040178d7a01d443a873b10e21fb400b8a7314725b4c5238085309101d68f88517147500fe53186a70012471c42d8873031629fa000c02d026a000453d807514c629cc04f8a7f009a61fc09d8013071e0b6c01f409f8d4e10a408b97fa80eb00b409a8001085212b49eb842104ba264422d860f0216502c802853b14e628a404f8d551a7a353c26c8c6b22b6043ca6a4001826a29ec03a8001230229fa000c07514c261fc0098001170901d632480750842183409e407580ea298c078885b10e602a2078c075022e4e7203aca630c1a12d4a5a94212f564fe403a40ed805a08ca00bca7901e2220c00b80ed14e5005e31788252ada04543028a770836064c00b40f191060d7c0f78a730a5603b6076886d0e6e627400b8f9d14c503b628b80ed0a36045451c8a7714c6468cb3b40eda73a218440891f10d4e61ac9b78a63037213f4256843c819b033400b89a701af00b403740cd802e0134004949f1292026c05240179452033401689a715b22b84297801729ba0452066c03f15c9026677b912f033e3d9a048c2230ac204c201fc0cd007e033400980090e3e17a42f1987f05ce0afc986802d22a20d7ca6e82b1077e01b428c85150262133404980ad012214eca2c95c32d4a4ea49d68099009e0a7c0ed85c518d2049a066c00924460392064c12f0149031e06180a4816f369c0e98160814b08044ff8079139605ac05a98b324be029205ac0091405029624b89f680f3029405a80091366272c2679805261a01e205ac9cb1fce26cc43b89ca80f3125c0784075a60609a201fc38f007d01460e18322809b002492c803f80125e9c01f8075243e1c84722804d018627dc4f789d1136659bc509403f8a4e0024bd3804d007e078c9278079015900fe92780092f4e391401f853b02ee1f0a026c0092f4e1c8402680750186079c4d9404d80a2013403cd6bd0275014600497a702a5013600497a7001a00fe0048e45031e00fcbd3804c807f04249d480148027004c03a871d00f212d425e865b0716002402884a90a6e1b4c99f8271029d004e004807500a212a403c853707161b4c99f800d071200fc3688699016a053c369800900ea0144254800d184a1a9c1c5933f09fa0e2401f86d10d7607b451e8a8f00264dbc0fd812d109a29243dc9296816b457405b407980ea0e2c369800900a212a499f800d007e0d7c085807903c607dc09581bb03de3ab203cc009300a01d41c580090da6014408584a9267e0e24368925b00f202d41aa82252c5a11b410940b580ea0e2c369800900a212a499f83890da2007c158837702f20d1c05a40799aee033403c8334816b079410781b51f9e0692028c0b500ea0e2c36983890e3a002436886990d361a44028853f08c10146ae196a504124eac39c82df2d2a091c15a860f2da605741b98c5d022208d42e381d700a203d205ac07507161b4c9d58389001200fc36886990d220d7c9718519077e1184ae196a52d7a00bc2f2968f0a764cd400892d3016a049a05bc1e3037e070411e81bc80eb0024391404d8f864eac64a403f801248e436986d1009a002401f838b018e1c7406480750c1e0ad40c09137016e086c59c8a3b163a09a425a8221177d02de3698009007e0e2c064871d0da2013406380750c1e060415a9137016e049420880ed01ad04966da9029205e07ac2388a650692068c80d94cd1d7103b616080ed04d212d45df81fb03be30d41a4825e81db07ec5f840d780121b4436986bb002203b4c018bbf0b3a035c14a8293051e316c62b812503f6077a092c6030e8e208440892b31fc630d206bcc711b6a40a48178c6f05220a5c238821917e2180c41640b7afe21f84c0c407581921b4c368804d001200fc1c580c701ae04941a481b315062fcc61980b703f601d20d9c34906c6077cb1596d316f1035e36986d104362cd459c8b370d4e0d24ba640c98da61b440268009007e0e2c0638305177e032410d8b39044228ea064c6d30da2002401f871d0716013406380c901ae2a0454283631505035e36986d1001200fc38e838b009a031c06480d7024b082c61281d91f5e2dc206bc6d30da2002401f871d0716013406380c901ae077c1b181d481af1b4c3688009007e1c741c5804d018e03241828bbf03fe28143698363140d0326307866d084a0322063c1b315d6031c515834901ae105c5df81ff1351035e5738aa503f62b4405b807580ea406c4a38dce807f002402686d30d36391401f812501ae2a94515930715a1035e00486d326320d5439e9088807f00fc00486d10da62524063931906aa1cf4097901b136607ec502403f9c8a002402686d10da61a4499d94172fe200fc4a480c72632515c39e812f01ad00fe36889470da21f84bf8933b0da6376c0f5803f001a090c12280b7145608dc5414245954a08dc59b424395a22fcc11bc637300507ae5428b39016e) (ReplayFast.packedGroup 6 0x1d443c28061162e03942a186fd0f3a134467640e59f2a368426840e1831e5b4c4e1835512e6091c1af82551b32361c6af8dcf029201c405a82b10e9a03143648c8f019209cc0b886fd0ef234ecad640cf831e06a407080cf1abe373c6b8854706fa3722070ce891c1e3cec2a3837d1e65033e06785470a92038403087570ef205c2070d0971c9e0df476340cf8116395c767810102da1dec3be876f0eb620f403084d9213a151484f40bf80025b4c02189c306aa25cc018806f072e02b405a81e9017e10e40dc942e815b14bc01680ac819302d428b886f0f7a18c403880eb01e2033c21e86ab047d010eb69812f00020d544b980430a2210e4303804108b64562021d6d3025e00041aa89730062038406481a30086010428040e1ada604bc1aa897308b625c2064cdcb1abe05f46c340439d9237fc0be8e8880635b4c018812f000225cc1aa804300ae05740ab8ecb01c203246e640e188b6161c28890a48193067479b4043ada600c44b983551f3604bc00081911e6e460c0ba8e5480635b4c4b98355214a010cb69835512e6270c06483870061032605a86c900964df443787bd01c203240fc98a081c34df4436873710de1ef43188e6900e20834067929b01ea03cc50a92b1024a283a064c0b50d92012c9be886f0f7a405c038859d0192033e318820d1266111c2728a150582033c4f040c9842a16749be886f10221b2435586df07f24df443787bd044e03243de833910221aac36486df0dd207f408d820509aa31f445840c98d5621bc3da986b088e0384330823a808700b4b6989c30002010c05a80c90d921c4443787bd0bc202b2064c129041902b6094820480875b4c1aa8973214900f6180820c80732884bd081e88063144490c4013802600c40854029831200a401e80c9000200e48c18198807b00e40528511065100e60528113031200e47a1854100ae43340ae8fe8807302940648001007200f4020c15700ad00e608980a5019201046c4845b008605742a08038808701046c480e90192072a020c0a5019200040cf805702ae05746b9845b11c900f60d081a31d15007e501811503e5005e000801701ae05a200bc03101c9000653d8181002e00040188a7f007a04d2000c0710226049c5278001003e0102000c001132204d453d801700e20454014837714520b440a5911b0085010609a8a7b0082005a000c02d026a144401480ad03020ddc514814b000106060938a4e82970b440c08010803f00c400f412786be052c0c28135024e304c53f41858012044a0a5c127026a304c53f893114f6052c09a4127826a1a9c53d40e580e20392067c0cf024d011e2d48046806319240184017802e011a066c0cd008d00060008046807f00fc02340bf817e011a017c649005d016e02d804682df05bc02341818c9244d20bcd7e3008d05de15a8046803f007c023416b8c924bfa0b0c299008d057e19a804682b30dc402341558eea011a0a8c241008d053eae9804682873174023406780ce011a04ec09d008d05063318046827b1b84023413b84ba011a096d819008d04aebfa8046824f5c940234125ad02011a08ed49f008d046eb758046822f4f5c02340fb81f6011a088c4e3008d042e9188046821316dc02340718c9201c2083c5bb008d03de2dc804681eb19ac02340f38cd2011a078c657008d03ae32a8046819f18d402340c58c1e011a054c66f008d029e25d8046813f19dc02340858cf2011a037c01330fe00c2025c02d10a601bc4d94031a9ba02140098047001238bc911804b2f9e00c498693a905360f8c1348b1a81373afc794819d1b7902160388047051a0d5c0238e2f02a900c6004803080f3073428940758d0a01ba030c1a1154d01560048460809700248a84049833608ba023c02d046227f4024804701ad01261188c2514f207fca6e813c808f013400494430716026c03c4033861636aa007c3a92be9001e232847117b64252002c007000a09f41ca8033000a001c6798033000a001c030827d0566003c29a40078066001c154827d035a069cb0b8534800f00cca0b8007000a545c13e81ad031e015402590db1e9634cc803804720a6095c3a6400784fa069c0258fc1000a545c0d68033008e001c29a9453267605640e183110b2a13743514047aa8e03acbb281850c1e17fa019c00504fa011c01981a7275100ce024827d00ea01247be8005008e4614067900f004a012413e92e90065011e024827d008e01d60d69022808f01248118049000a09f4156900f008e3df41cc8395202d011e002827d001f003cbee40338732405a007c025265500168a6803304fa001402a804929d6003c0c781a7018a456c3498699087639ac7a590231f66505c0ba8e3b1d3900ce13e81ad229a003e46f915a800f001c6928e410a2200a2003c00706aa03da003d041060e3e8407b80e11a4a00a40038ed1001e00cc08e8fff008e0c5472c8151061a2112023d3c10662057c1f281c3028242d403883ed07e65724855894b215100ce116803300e250dc33480f0806708b485683f5286e42ba007c143008e00a469280e103860c1c007831f062601d472c821f059a084442290b5203a1d942c7875100e25dd40538669085245d41d6956e801f349408e8fff042e003a003cfa11a4a03dc04f8033023a021400394331cb1001e07083070292001c0074085810a)) (q (ReplayFast.packedGroup 6 0x934023800706e6081c36a8090801b005402a800f006e414c76f800103ea116c699827d001a0054c5c98cd005e39ac842872506ca08743b083c9006900de0008005001e07d422d8d33001a0054b4a815d1cd600bc39296010eca1d444c18035a1d2152486f402f801e00542a090e8801f0054000800f006a00bc2a080bc805f00340028015000202dc05e8549005e06dc01b83f501be10dcac987530ff201c425240379bd60674776402f801a001400a800101de320c8ce802f039e58043b487fb0fb6152401b819d1bea0294038800702aa565a01bc1011afa3bb41fa806b014a026c0388007013900d60078005002a000405e8511016e05fc0be81b7190600be6b4819d1c0d003e00a845b3172003c09b8db8801f005422d800501d2072c00c95c301ce6334c5c800d005e00dc0078ebb04fa152401e803901ba087401a8eed1c0e0fd408095328073391c8369065086e00e201ac21d006900f672a909b1bae00e201ac0dd006a00f473d8e73086e061c069403d81ba022401e8255014100f6111813106d20c1c197884501a21d941fc83f107ea1d4489090f706c25692007c005002a116c07481cb0032022401a800d319a62e475d95c301ce13f4000854b214a00447408efb013202e410e80dd014202ec34a900b2206003c8884037800a005422d80e90396006400698cd317209f42a0809300f63a0408090a5043a037489195691d0100be00a800508b603a40e5801901120034c6698b91d76570c073827d0002412c08f8ed9043a040c0a280e72096037473090cd014202ecab48255200242e486180ab0aea02e2006c015006e003401791150a9244aa006c0152b865a94004802d261a004c9d5803d0a8a003201bc0152b865a942498037001200b49868013275600f4006c069001a057a01ec005002a000401e8ef1020a0674c5c8dee806f0054002802f225614440389127006e00f46a6808901be10dc1f7959321fa1d4c3fc84a509360fa41fb8465221a44a48dd83a90212568a01ed5c32d4a0004041845b02ae0e8201bc17d02fe39e46418d4c805f00540b281cb01d2151c00090e9017a0e4c02880070262434a002c015005e00147af85471ed500160178015008a001401e8f5901b2037c6c8845b19c9001602e8015005e00dc002806102ba320c039806519ca3d6403187f91ed601c4b6d813280c3017400a802f006e001470c806124d2141c401876100ca055c0b18e971e6e263410e83071bbe3ca411a8f4280cb00bc00a95c32d2a3ca410e835b1e6d01860178e19000a00547b585110a9201c47ac806100ee055c0b18e971e6e03fc36c80a31ed23c5c07580f51e520874ab48db900ce09e47a14061805e00547b585491eb201c428881332b865a940e5808301d233946dc8d91086e02d4100808701f24e4a02ec02f029a051c70c93591d2d0116017801507ea3d6401ec5491ed500de01b80351c32320c6724005808a00146c8402f805e00f4000823900b3005402ac02d275500be01e801500be63340188093005e015202bd4dd0db9015674d8f4d1e760cdc1cb82b31e3d00be00a98b908b6570cb52804d261a004c0738159005e31a201ec0150a22017400f403180ba005200fc001007a144405b802d00121444000803129ba007a01ec51100ad00c6127817a8027002400980a4803f045402a824f01da007a00ac03d0062000400a834700af144c0b988de807b00c40008347005a4cfa018c02d007a00c2021c093045100f601e85150b964b44091403d8a22000413d8051002900e60a6837e806300a41588131000f00c40038f828063001cb69835512e600c400080391d8a067c7974039848e00c4b69897306aa001c01c805f00023e4c0ca8f2e8073000408c80392dda370a01cd78f2655001eb69835512e6001c8c18039000200f4c5c8190807b00e400096d3000e460c1aa8973006258b40ae8057138602b405a915880735b4c003918306aa25cc018835f031e04bc1c3804b007200f40dc815d024203f4021812f12e602d43648de880873cec6e78ecf011605b43bd877d0ede1d6c030909d0a8a427c26c8064807b00e4b698ad3000d00e61c3804b2da604bc03e800712e606ac01c8071016a1b24064817700924edc21e4039a76e12a2003d6d312e6010c4e180bf10a60e1c0258007035a06ac02c80710072189c01e86ab04ce09d202cc08d2da60d540c78973048e0954062808f00b201240a081111cae3e7c691809527f5023e02596d306aa25cc1238255011e025c7678f9f027a540ca8b8d22812f17a406296d306aa25cc12a808f1d9e3e7c02d809f2a0609dc691408fada60d546fe818f12e60d7c05a86c90a2e21d439d80970f06023c6f440978eee05c2047c1c525c20e6a046d6d306aa012c0c789c312e63a247078f011e7603fc03880b50d9203240bb80491e62038c8db4049812e11f4afc4007817e0e1c02580430062063cb6989c306aa25cc123835f019e06bc0708045000e319c7078c651e023cec01b814901aa01c428880b5018a3cd436486310a2e03244388177082201247988543015203cc37e8f3302f23ce4a0b8183011d012626887890fca21e4237808d093610d4414400780625b4c1aa897301ca12a47cf80071c3e0122072c031031e5b4c4e1835512e6091c1af825500e202d406286c9019205c43be87790eb6) (q (ReplayFast.packedGroup 5 0x140e481c7000e14642f48427028605840078197001600b436b400b877e5dd400e806d0051001e001800d000a035c00081c70392002429180930a221a8434c84cd098a002c05281391f063e34158804b000e06ac0598131060e004c1e0933504060b941f28ddd160e00442508d9d01a236c2009d19b18c60212004c003001a0004b2c80050392071c06b82c929ba144c28a8027005602bc05286a128b20ac4003813100f212140048549014e03ec1a8919b0259002602d80b513fe03041a4801280070054001806f000e001406b94dd00a5000e01680a501860012000c02d0002002400640018002000c002816f014a3e3400b80930092145200bc005000605bc0528f8d00960efc0008015087a562c00b85511922001c1d980cb05ca009c213807b0a321a64095822b0586033200bc16f014a3e3400a851105923244aa04003800a005406b800329ba0082004c00902a5000600b80190001005e00b81ae80330d1c00bc005002e3e340634017800a005400b843d02b600642888523027201d40158025014a013c717800700a6566c0a14019802e078421e401781260b24659854f000a002406b82c90056596400a94dd0a261a644d980a5016a04e431886c900fe05ac8ec83db01e621b400389ff029e1cdc01f822a802b093c8ad914d0a22024c00298052e6e063c06b80a506be001c16782b1007604c409d811702a20c1c00b81ad258253bc1d9865d027e059cb7182031df2511c0e287830f0a1ddc3b08171002a3a6c19b8f1e802f00047c196d30356005c08b40159d9e211472b401381620082007c10701ee008a006c11d000a05bc009400580020054002800d033e003c017805f1dc20014000800d033e0054ae1800f003e024c017845b00be62e407481cb0032633429d96a501ce01ec7798e091dde3b3c10e801b00ae3b92017c00f00020014006819f034201646c0401f801e0054ae196a500020014006819f034200c406d890b0a960144017400f80e2003401a801f006a00cc00a8001000a00340cf81a1001e00dcc68854b00a23602007c03500020014006819f034200540079695006f055c6c0400f806a0014000800d0342376c00a96a52b86024c01b803500020014006819f03420e4c0078d80806f4c340ac4035802a570cb528035009a002498680e70086056201ac02d002a116c00280e903960064c5c805f2d4a0004006819f0062537402b854101262b747318080806700a40008005001a067c0d080152dd2001c017813100be25cc221402f8052570cb748007026235cca2d8dc126b201040f88d610066270a007c05f2b86055cb4a93ab26560e5c015810d021e) (ReplayFast.packedGroup 0 0x901261444001800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32649 : (runProg 6 (evenMask 217) (s32649,get4 s32649 0) p32649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32649 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R (R Z7528 u30 30) u111 111),(R u1 Z5 1)⟩,⟨Z956,(R (R (R Z4866 u42 42) u78 78) u106 106),Z956,Z956⟩,⟨(R u68 Z1854 68),Z5748,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R Z7043 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4003 u78 78),(R Z7699 u31 31),(R u68 Z173 68)⟩,⟨Z1123,Z5024,Z1123,Z1123⟩,⟨Z2010,(R Z6670 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2917 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4270,(R Z7814 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5199,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,Z6800,Z2252,Z2252⟩,⟨(R Z3205 u125 125),(R Z7296 u77 77),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z663,Z4702,Z663,Z663⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5416 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2613,(R Z6916 u64 64),Z2613,Z2613⟩,⟨Z3462,(R Z7422 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R Z7601 u31 31),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R Z4902 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5781 u42 42) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2807 53),Z7071,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,Z4080,(R Z7727 u111 111),Z249⟩,⟨Z1156,Z5062,Z1156,Z1156⟩,⟨(R Z2054 u48 48),Z6734,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2944 121),(R Z7192 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4407,(R Z7840 u111 111),(R Z490 u106 106)⟩,⟨Z1329,Z5264,Z1329,Z1329⟩,⟨(R (R (R Z2371 u42 42) u45 45) u48 48),(R Z6836 u111 111),(R (R (R Z2371 u42 42) u45 45) u48 48),(R (R (R Z2371 u42 42) u45 45) u48 48)⟩,⟨(R Z3259 u125 125),(R Z7332 u77 77),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z720,(R Z4752 u78 78),Z720,Z720⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5547 u42 42) u106 106),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2668,Z6940,Z2668,Z2668⟩,⟨Z3528,(R (R Z7444 u30 30) u31 31),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R (R Z7643 u30 30) u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),Z4935,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,(R Z5815 u124 124),Z1949,Z1949⟩,⟨(R u117 Z2845 117),(R Z7109 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z317,Z4135,(R (R Z7753 u30 30) u64 64),Z317⟩,⟨Z1182,(R Z5112 u124 124),Z1182,Z1182⟩,⟨Z2083,(R Z6755 u31 31),Z2083,Z2083⟩,⟨(R u57 Z3002 57),(R Z7237 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4548,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z5299,Z1394,Z1394⟩,⟨(R u112 Z2496 112),Z6865,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3352,(R (R Z7358 u30 30) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u32 Z770 32),(R Z4787 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1760 u106 106),(R (R Z5666 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2713 u124 124),(R Z6982 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3579,(R Z7471 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,(R Z7672 u64 64),(R u4 Z156 4)⟩,⟨(R Z1102 u30 30),Z5001,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1975,(R Z6222 u111 111),Z1975,Z1975⟩,⟨Z2898,(R (R Z7134 u30 30) u111 111),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z351 4),Z4199,(R (R Z7786 u31 31) u64 64),(R u4 Z351 4)⟩,⟨Z1221,(R (R (R Z5154 u42 42) u106 106) u124 124),Z1221,Z1221⟩,⟨Z2212,(R Z6774 u77 77),Z2212,Z2212⟩,⟨Z3076,(R (R Z7264 u31 31) u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4582 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5336,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6891 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R (R Z7391 u64 64) u77 77),Z3413,Z3413⟩⟩,⟨⟨Z888,(R (R Z4846 u78 78) u124 124),Z888,Z888⟩,⟨Z1816,(R Z5706 u124 124),Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z7013 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,Z7490,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3732,Z7540,(R u1 Z10 1)⟩,⟨(R Z968 u91 91),(R (R Z4873 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z5756 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),(R Z7052 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4012 u42 42) u78 78) u106 106),(R (R Z7704 u31 31) u64 64),(R u1 Z180 1)⟩,⟨Z1127,Z5028,Z1127,Z1127⟩,⟨(R Z2024 u111 111),(R Z6715 u77 77),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2926 57),(R Z7177 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4298,Z7821,(R u65 Z421 65)⟩,⟨Z1296,(R (R Z5225 u42 42) u106 106),Z1296,Z1296⟩,⟨(R u112 Z2273 112),Z6818,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3209 u125 125),(R Z7301 u77 77),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4735 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1594,Z5526,Z1594,Z1594⟩,⟨Z2639,(R (R Z6922 u30 30) u77 77),Z2639,Z2639⟩,⟨Z3472,Z7430,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R Z7617 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z4911 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R (R Z5785 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2817 53),Z7078,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z264,Z4104,(R (R Z7733 u30 30) u31 31),Z264⟩,⟨Z1161,(R Z5070 u124 124),Z1161,Z1161⟩,⟨Z2059,Z6740,Z2059,Z2059⟩,⟨(R u57 Z2948 57),Z7196,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z505 27),(R (R Z4474 u42 42) u106 106),(R Z7846 u111 111),(R u27 Z505 27)⟩,⟨Z1335,(R (R Z5268 u42 42) u106 106),Z1335,Z1335⟩,⟨(R u112 Z2388 112),(R Z6844 u30 30),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3292,(R (R Z7340 u77 77) u111 111),Z3292,Z3292⟩⟩,⟨⟨Z737,(R Z4759 u78 78),Z737,Z737⟩,⟨(R u65 Z1689 65),Z5553,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,(R Z6945 u64 64),Z2674,Z2674⟩,⟨Z3539,(R (R Z7450 u30 30) u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R Z7648 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z4948,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨Z2859,(R Z7117 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z329,(R (R Z4150 u42 42) u106 106),(R (R Z7760 u30 30) u111 111),Z329⟩,⟨(R u32 Z1190 32),Z5134,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2125 121),Z6759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7244,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4566 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5304 u124 124),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u112 Z2500 112),(R Z6873 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3359,(R (R Z7366 u31 31) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u112 Z793 112),(R Z4815 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1765,(R (R Z5670 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2717 u124 124),Z6987,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3594,Z7475,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R Z7677 u64 64),(R u68 Z161 68)⟩,⟨Z1107,Z5007,Z1107,Z1107⟩,⟨Z1981,(R Z6310 u30 30),Z1981,Z1981⟩,⟨Z2902,(R Z7141 u31 31),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4214 u42 42) u106 106),(R (R (R Z7795 u31 31) u64 64) u111 111),(R u68 Z365 68)⟩,⟨Z1231,Z5161,Z1231,Z1231⟩,⟨Z2223,(R (R Z6778 u64 64) u77 77),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7276,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z602,(R (R Z4587 u42 42) u106 106),Z602,Z602⟩,⟨Z1474,(R (R Z5373 u42 42) u106 106),Z1474,Z1474⟩,⟨Z2582,(R Z6898 u111 111),Z2582,Z2582⟩,⟨Z3420,(R (R Z7395 u77 77) u111 111),Z3420,Z3420⟩⟩,⟨⟨Z899,(R Z4850 u78 78),Z899,Z899⟩,⟨(R u4 Z1825 4),(R (R Z5713 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z7023,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3675,(R Z7503 u31 31),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z7576,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z4893 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R (R Z5760 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u117 Z2784 117),(R (R Z7058 u30 30) u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4035 u78 78),Z7712,(R u65 Z207 65)⟩,⟨Z1132,(R Z5048 u124 124),Z1132,Z1132⟩,⟨(R Z2029 u111 111),(R Z6722 u31 31),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2930 121),(R Z7181 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z436 u77 77),Z4374,(R (R Z7831 u64 64) u111 111),(R Z436 u77 77)⟩,⟨Z1315,Z5233,Z1315,Z1315⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6825,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7305 u77 77),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z706,(R (R (R Z4741 u42 42) u78 78) u106 106),Z706,Z706⟩,⟨(R (R Z1601 u91 91) u96 96),Z5533,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2649,(R (R Z6929 u77 77) u111 111),Z2649,Z2649⟩,⟨Z3491,(R Z7434 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R Z7632 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z4919,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z5805,Z1935,Z1935⟩,⟨(R u53 Z2821 53),Z7083,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4114,(R (R Z7737 u30 30) u31 31),(R Z279 u78 78)⟩,⟨Z1169,(R (R Z5078 u42 42) u106 106),Z1169,Z1169⟩,⟨(R u112 Z2067 112),(R Z6745 u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2955 57),(R Z7201 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z526,Z4499,(R Z7851 u64 64),Z526⟩,⟨Z1339,(R (R Z5275 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2421,(R Z6852 u31 31),Z2421,Z2421⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7347 u77 77),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z4773 u78 78),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u65 Z1700 65),Z5575,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,Z6964,Z2684,Z2684⟩,⟨Z3550,(R Z7457 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R Z7656 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z4970,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R Z5966 u77 77),Z1966,Z1966⟩,⟨(R Z2881 u64 64),Z7123,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z334,Z4170,(R (R Z7765 u30 30) u64 64),Z334⟩,⟨(R u32 Z1197 32),Z5139,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2190,(R Z6763 u64 64),Z2190,Z2190⟩,⟨(R u121 Z3036 121),(R (R Z7248 u30 30) u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4573 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),(R Z5310 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6878 u111 111),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3376,(R Z7379 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R Z4822 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5677 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2723 53),(R (R Z6998 u30 30) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3615,(R Z7480 u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R (R Z7686 u64 64) u111 111),(R u68 Z165 68)⟩,⟨Z1115,Z5011,Z1115,Z1115⟩,⟨Z1995,(R Z6447 u64 64),Z1995,Z1995⟩,⟨Z2906,Z7159,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z372 68),Z4234,(R Z7800 u111 111),(R u68 Z372 68)⟩,⟨Z1235,(R Z5184 u124 124),Z1235,Z1235⟩,⟨Z2235,Z6787,Z2235,Z2235⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7284 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z622 u45 45),Z4617,(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R (R Z5379 u42 42) u106 106) u124 124),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2601,Z6906,Z2601,Z2601⟩,⟨Z3427,Z7407,Z3427,Z3427⟩⟩,⟨⟨Z911,(R (R Z4856 u78 78) u124 124),Z911,Z911⟩,⟨(R u4 Z1833 4),Z5720,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7030 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3689,(R Z7511 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7586,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4897 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R (R Z5777 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R (R Z7065 u77 77) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4042 u78 78),Z7719,(R Z225 u77 77)⟩,⟨(R Z1151 u31 31),Z5053,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2042,(R Z6730 u64 64),Z2042,Z2042⟩,⟨(R u121 Z2937 121),(R Z7186 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4384 u42 42) u106 106),(R Z7836 u64 64),(R Z464 u42 42)⟩,⟨Z1320,(R Z5255 u124 124),Z1320,Z1320⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z6830 u31 31),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨Z3244,(R Z7320 u77 77),Z3244,Z3244⟩⟩,⟨⟨Z712,(R Z4747 u78 78),Z712,Z712⟩,⟨(R u32 Z1623 32),Z5541,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2661,Z6935,Z2661,Z2661⟩,⟨Z3501,Z7440,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,Z7639,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4927 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1942,Z5810,Z1942,Z1942⟩,⟨(R u117 Z2835 117),Z7095,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z302,Z4122,(R (R Z7745 u30 30) u111 111),Z302⟩,⟨Z1178,Z5104,Z1178,Z1178⟩,⟨Z2072,Z6751,Z2072,Z2072⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7226 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4514 u42 42) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u27 Z1363 27) u31 31),(R Z5282 u124 124),(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u112 Z2492 112),Z6858,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3337,(R Z7351 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4780 u78 78),Z758,Z758⟩,⟨(R Z1734 u42 42),Z5654,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2698,(R Z6972 u30 30),Z2698,Z2698⟩,⟨Z3572,Z7463,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3868,Z7661,(R u4 Z148 4)⟩,⟨(R Z1097 u30 30),(R (R Z4992 u42 42) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1971,(R Z6098 u64 64),Z1971,Z1971⟩,⟨Z2894,(R (R Z7128 u30 30) u31 31),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z341 4),Z4182,(R Z7776 u31 31),(R u4 Z341 4)⟩,⟨Z1209,(R (R Z5148 u42 42) u106 106),Z1209,Z1209⟩,⟨Z2196,(R (R Z6769 u30 30) u77 77),Z2196,Z2196⟩,⟨Z3072,(R (R Z7254 u30 30) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4577 u42 42) u106 106) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5329,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6885 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R (R Z7385 u77 77) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z864,(R Z4838 u78 78),Z864,Z864⟩,⟨Z1808,(R Z5695 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R (R Z7006 u31 31) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,(R Z7485 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3919,(R Z7693 u30 30),(R u68 Z169 68)⟩,⟨Z1119,(R (R Z5017 u42 42) u106 106),Z1119,Z1119⟩,⟨Z2003,(R Z6494 u30 30),Z2003,Z2003⟩,⟨Z2910,(R Z7164 u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z379 68),Z4246,Z7806,(R u68 Z379 68)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5189,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2240 u111 111),Z6791,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3197,(R Z7290 u111 111),Z3197,Z3197⟩⟩,⟨⟨Z656,(R Z4682 u124 124),Z656,Z656⟩,⟨Z1533,Z5385,Z1533,Z1533⟩,⟨Z2608,Z6910,Z2608,Z2608⟩,⟨Z3443,Z7417,Z3443,Z3443⟩⟩,⟨⟨Z917,(R (R (R Z4862 u42 42) u78 78) u106 106),Z917,Z917⟩,⟨(R u4 Z1838 4),Z5724,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),(R Z7036 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3696,Z7518,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R (R Z7530 u30 30) u64 64),(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R (R (R Z4867 u42 42) u78 78) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5750 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),Z7046,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4009 u42 42) u78 78) u106 106),(R Z7701 u31 31),(R u68 Z174 68)⟩,⟨Z1124,Z5025,Z1124,Z1124⟩,⟨Z2013,(R Z6710 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2918 57),(R Z7172 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4274 u42 42) u106 106),(R (R Z7816 u64 64) u111 111),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5204,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6802,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3206 u125 125),(R (R Z7297 u30 30) u77 77),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z665,Z4714,Z665,Z665⟩,⟨(R (R Z1550 u78 78) u96 96),Z5521,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2623,(R Z6917 u77 77),Z2623,Z2623⟩,⟨Z3469,Z7423,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R (R Z7602 u31 31) u111 111),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z4903 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R (R Z5782 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),(R Z7072 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,(R (R Z4082 u42 42) u106 106),(R Z7729 u64 64),Z250⟩,⟨Z1157,(R (R Z5063 u42 42) u106 106),Z1157,Z1157⟩,⟨(R Z2055 u48 48),Z6736,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7193 u31 31),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4410 u124 124),(R (R Z7841 u64 64) u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨Z1330,(R Z5265 u124 124),Z1330,Z1330⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z6838 u64 64),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7333 u30 30) u77 77),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z723,(R Z4754 u78 78),Z723,Z723⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R (R Z5548 u42 42) u106 106) u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2669,Z6942,Z2669,Z2669⟩,⟨Z3531,(R Z7447 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R Z7644 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z4938,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,Z5816,Z1951,Z1951⟩,⟨(R u117 Z2846 117),Z7112,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z322,Z4142,(R (R Z7756 u30 30) u111 111),Z322⟩,⟨(R u32 Z1184 32),Z5113,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6756,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7238 u30 30),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4553 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5300 u124 124),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2497 112),(R Z6868 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3353,(R (R (R Z7359 u30 30) u77 77) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u32 Z772 32),(R (R (R Z4789 u42 42) u78 78) u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1761,(R (R Z5667 u42 42) u106 106),Z1761,Z1761⟩,⟨(R Z2714 u124 124),(R Z6983 u31 31),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3589,Z7472,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,Z7674,(R u4 Z158 4)⟩,⟨Z1103,(R (R Z5002 u42 42) u106 106),Z1103,Z1103⟩,⟨Z1976,(R Z6234 u77 77),Z1976,Z1976⟩,⟨Z2899,(R Z7135 u30 30),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z352 4),Z4206,(R (R Z7790 u31 31) u64 64),(R u4 Z352 4)⟩,⟨Z1224,(R (R Z5155 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2215,(R Z6775 u77 77),Z2215,Z2215⟩,⟨(R Z3077 u64 64),(R Z7269 u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4583 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5353 u42 42) u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2560,(R Z6892 u31 31),Z2560,Z2560⟩,⟨Z3415,(R (R Z7392 u77 77) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z892,(R Z4847 u78 78),Z892,Z892⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R Z7015 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3645,Z7495,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R (R Z7565 u64 64) u111 111),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R Z4874 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5757 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),(R Z7053 u77 77),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4026 u78 78),Z7706,(R u1 Z186 1)⟩,⟨Z1128,Z5042,Z1128,Z1128⟩,⟨(R Z2025 u111 111),Z6716,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2927 57),(R (R Z7178 u30 30) u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4302 u124 124),(R Z7822 u64 64),(R u65 Z422 65)⟩,⟨Z1302,Z5226,Z1302,Z1302⟩,⟨(R u112 Z2275 112),(R Z6819 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R Z7302 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R Z676 u30 30),(R Z4737 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1595,(R Z5529 u124 124),Z1595,Z1595⟩,⟨Z2645,(R (R Z6923 u31 31) u77 77),Z2645,Z2645⟩,⟨Z3475,(R Z7431 u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R Z7620 u111 111),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4912,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1928,Z1928⟩,⟨(R u53 Z2818 53),(R Z7079 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z270,Z4106,(R (R Z7734 u30 30) u31 31),Z270⟩,⟨Z1162,Z5071,Z1162,Z1162⟩,⟨(R u112 Z2061 112),Z6742,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2950 57),Z7198,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4475 u42 42) u106 106),(R (R Z7847 u64 64) u111 111),(R u27 Z512 27)⟩,⟨Z1336,(R (R Z5271 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2418,(R (R Z6845 u30 30) u111 111),Z2418,Z2418⟩,⟨(R u112 Z3293 112),(R (R Z7342 u64 64) u77 77),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z739,(R Z4764 u78 78),Z739,Z739⟩,⟨(R u65 Z1692 65),(R Z5556 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z6949 u30 30),Z2677,Z2677⟩,⟨Z3540,(R Z7451 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R (R Z7649 u30 30) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4949 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z5866 u124 124),Z1962,Z1962⟩,⟨Z2875,(R Z7118 u30 30),Z2875,Z2875⟩⟩,⟨⟨Z330,(R (R Z4151 u42 42) u106 106),(R (R Z7762 u30 30) u64 64),Z330⟩,⟨(R u32 Z1191 32),(R Z5135 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6760,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3013 57),(R Z7245 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4567 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1403 27),Z5305,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6874,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3372,(R (R (R Z7367 u31 31) u77 77) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4816 u42 42) u78 78) u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1771,(R (R Z5671 u42 42) u106 106),Z1771,Z1771⟩,⟨(R Z2718 u124 124),Z6988,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3596,(R Z7476 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R Z7681 u64 64),(R u68 Z162 68)⟩,⟨Z1110,Z5008,Z1110,Z1110⟩,⟨Z1982,Z6377,Z1982,Z1982⟩,⟨Z2903,(R (R Z7142 u31 31) u111 111),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4216 u42 42) u106 106),(R (R Z7796 u31 31) u64 64),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R Z5162 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,Z6781,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z605,Z4598,Z605,Z605⟩,⟨Z1475,(R (R Z5376 u42 42) u106 106),Z1475,Z1475⟩,⟨Z2598,(R Z6900 u64 64),Z2598,Z2598⟩,⟨Z3422,(R (R (R Z7396 u64 64) u77 77) u111 111),Z3422,Z3422⟩⟩,⟨⟨Z903,(R Z4853 u78 78),Z903,Z903⟩,⟨(R u4 Z1827 4),(R (R (R Z5714 u42 42) u106 106) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7024 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3677,Z7506,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7577 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4894 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),(R (R Z5774 u42 42) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R Z7062 u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4037 u78 78) u124 124),(R Z7715 u111 111),(R u65 Z208 65)⟩,⟨Z1135,Z5049,Z1135,Z1135⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨(R u121 Z2933 121),(R Z7182 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,Z4375,(R Z7832 u64 64),Z440⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R Z6826 u111 111),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7306 u64 64) u77 77),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z707,(R Z4742 u78 78),Z707,Z707⟩,⟨(R (R Z1602 u91 91) u96 96),Z5536,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2658,(R Z6930 u77 77),Z2658,Z2658⟩,⟨Z3493,(R Z7435 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3809,(R Z7634 u31 31),Z35⟩,⟨(R u68 Z1015 68),Z4921,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,⟨(R u53 Z2822 53),Z7084,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4116,(R (R (R Z7738 u30 30) u31 31) u111 111),(R Z280 u78 78)⟩,⟨Z1172,Z5084,Z1172,Z1172⟩,⟨Z2068,Z6746,Z2068,Z2068⟩,⟨(R u121 Z2977 121),(R Z7212 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z532,(R Z4502 u124 124),(R (R Z7852 u64 64) u111 111),Z532⟩,⟨Z1340,(R (R Z5276 u42 42) u106 106),Z1340,Z1340⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6853 u31 31) u111 111),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3319,(R Z7348 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R (R Z4774 u42 42) u78 78) u106 106),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u65 Z1703 65),Z5583,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2689,Z6965,Z2689,Z2689⟩,⟨Z3563,(R (R Z7458 u31 31) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R (R Z7657 u31 31) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z4973,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5970,Z1968,Z1968⟩,⟨(R Z2883 u64 64),Z7124,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4174,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u4 Z335 4)⟩,⟨(R u32 Z1200 32),Z5144,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2191,(R Z6764 u77 77),Z2191,Z2191⟩,⟨(R u121 Z3037 121),(R Z7250 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4574 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5311 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6880 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3380,(R (R Z7380 u77 77) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4823 u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5678,Z1788,Z1788⟩,⟨(R u53 Z2724 53),(R Z6999 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3616,(R Z7482 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3885,(R Z7687 u64 64),(R u68 Z166 68)⟩,⟨Z1116,(R (R Z5012 u42 42) u106 106),Z1116,Z1116⟩,⟨Z1998,(R Z6454 u30 30),Z1998,Z1998⟩,⟨Z2907,(R Z7160 u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z373 68),Z4238,Z7801,(R u68 Z373 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5185,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2236 u111 111),Z6788,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7286 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z623 u45 45),Z4619,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R Z5380 u42 42) u106 106),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2602,(R Z6907 u30 30),Z2602,Z2602⟩,⟨Z3428,Z7411,Z3428,Z3428⟩⟩,⟨⟨Z913,(R Z4857 u78 78),Z913,Z913⟩,⟨(R u4 Z1834 4),Z5721,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R Z7031 u111 111),Z2753,Z2753⟩,⟨Z3690,(R Z7512 u30 30),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7587 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z4899 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5778 u42 42) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2789 117),(R Z7066 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z228,Z4056,(R Z7720 u111 111),Z228⟩,⟨(R Z1153 u31 31),(R Z5054 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2051 u48 48),Z6731,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2938 121),(R (R Z7187 u64 64) u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4397,(R Z7837 u111 111),(R Z466 u42 42)⟩,⟨Z1325,(R (R Z5258 u42 42) u106 106),Z1325,Z1325⟩,⟨Z2348,Z6831,Z2348,Z2348⟩,⟨Z3246,(R (R Z7323 u31 31) u77 77),Z3246,Z3246⟩⟩,⟨⟨Z714,(R (R Z4748 u78 78) u124 124),Z714,Z714⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z5542 u42 42) u106 106),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2665,(R Z6936 u30 30),Z2665,Z2665⟩,⟨Z3503,(R Z7441 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R Z7640 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z4928,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1945,Z5812,Z1945,Z1945⟩,⟨(R u117 Z2836 117),(R Z7098 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z303,Z4126,(R (R Z7747 u30 30) u64 64),Z303⟩,⟨Z1179,(R (R Z5105 u42 42) u106 106),Z1179,Z1179⟩,⟨(R u112 Z2073 112),Z6752,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z7227,Z2999,Z2999⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4516 u42 42) u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u27 Z1364 27) u31 31),Z5283,(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u112 Z2493 112),Z6861,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3339,(R (R Z7352 u64 64) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z761 32),(R (R Z4781 u78 78) u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1736 u42 42),Z5658,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2699,Z6976,Z2699,Z2699⟩,⟨Z3574,(R Z7465 u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,Z7663,(R u4 Z152 4)⟩,⟨(R Z1098 u30 30),Z4993,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,(R Z6099 u64 64),Z1972,Z1972⟩,⟨Z2895,(R Z7131 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z345 4),Z4190,(R (R Z7779 u31 31) u111 111),(R u4 Z345 4)⟩,⟨Z1212,(R (R Z5151 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2198,(R Z6771 u77 77),Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R (R Z7256 u30 30) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5330 u42 42) u106 106),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6886,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R (R Z7387 u64 64) u77 77),Z3386,Z3386⟩⟩,⟨⟨Z882,(R (R (R Z4839 u42 42) u78 78) u106 106),Z882,Z882⟩,⟨Z1813,Z5698,Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R (R Z7008 u31 31) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3635,(R Z7486 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3982 u78 78),(R (R Z7694 u30 30) u111 111),(R u68 Z170 68)⟩,⟨Z1120,(R (R (R Z5018 u42 42) u106 106) u124 124),Z1120,Z1120⟩,⟨Z2004,(R Z6497 u31 31),Z2004,Z2004⟩,⟨Z2911,(R Z7167 u111 111),Z2911,Z2911⟩⟩,⟨⟨Z384,Z4250,(R Z7807 u64 64),Z384⟩,⟨(R u57 Z1254 57),(R Z5190 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2241 u111 111),(R Z6792 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3199,(R (R Z7291 u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨Z657,(R Z4683 u124 124),Z657,Z657⟩,⟨Z1535,(R Z5387 u124 124),Z1535,Z1535⟩,⟨Z2609,Z6913,Z2609,Z2609⟩,⟨Z3445,Z7419,Z3445,Z3445⟩⟩,⟨⟨(R u27 Z935 27),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1848 68),(R Z5744 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z7037 u77 77),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3697,Z7520,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R Z7533 u31 31),(R u1 Z8 1)⟩,⟨Z966,(R Z4871 u78 78),Z966,Z966⟩,⟨(R u68 Z1859 68),(R Z5751 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),Z7049,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z175,(R (R (R Z4010 u42 42) u78 78) u106 106),(R (R Z7702 u31 31) u111 111),Z175⟩,⟨Z1125,(R Z5026 u124 124),Z1125,Z1125⟩,⟨Z2016,Z6713,Z2016,Z2016⟩,⟨(R u57 Z2920 57),(R Z7173 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4275 u42 42) u106 106),(R Z7817 u64 64),(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),Z5223,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u48 48),(R Z6809 u31 31),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3207 u125 125),(R (R Z7298 u31 31) u77 77),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z667,Z4719,Z667,Z667⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5522 u42 42) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2634,(R Z6920 u77 77),Z2634,Z2634⟩,⟨Z3470,(R Z7424 u30 30),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,(R (R Z7604 u31 31) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4904,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2809 53),Z7076,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R (R Z4084 u42 42) u106 106),(R (R Z7731 u64 64) u111 111),Z251⟩,⟨Z1158,Z5064,Z1158,Z1158⟩,⟨(R Z2056 u48 48),Z6737,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2946,Z7194,Z2946,Z2946⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4414,(R Z7842 u64 64),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,Z5266,Z1331,Z1331⟩,⟨(R u112 (R u109 Z2377 109) 112),(R (R Z6839 u30 30) u31 31),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7337 u77 77),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R Z728 u31 31),(R Z4756 u78 78),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1659,(R (R Z5549 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2671,(R Z6943 u111 111),Z2671,Z2671⟩,⟨Z3534,(R Z7448 u30 30),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R Z7645 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z4940,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨(R u117 Z2847 117),Z7114,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z327,Z4143,(R (R Z7758 u30 30) u64 64),Z327⟩,⟨Z1186,Z5114,Z1186,Z1186⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6757,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3010 57),(R Z7239 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4554 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1398 27),Z5302,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 Z2498 112),Z6870,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3355,(R (R Z7360 u30 30) u77 77),Z3355,Z3355⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4796 u78 78) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1762 u106 106),(R (R Z5668 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2715,Z6985,Z2715,Z2715⟩,⟨Z3591,(R Z7473 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3878,(R Z7675 u111 111),(R u68 Z159 68)⟩,⟨Z1104,Z5003,Z1104,Z1104⟩,⟨Z1977,(R Z6249 u77 77),Z1977,Z1977⟩,⟨Z2900,(R (R Z7136 u30 30) u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z353 4),Z4210,(R (R Z7791 u31 31) u111 111),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R (R Z5156 u42 42) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2217,(R (R Z6776 u77 77) u111 111),Z2217,Z2217⟩,⟨(R Z3078 u64 64),(R Z7271 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4585 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5363 u42 42) u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2576,Z6895,Z2576,Z2576⟩,⟨Z3417,(R Z7393 u77 77),Z3417,Z3417⟩⟩,⟨⟨Z895,(R Z4848 u78 78),Z895,Z895⟩,⟨Z1818,(R (R Z5708 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z7018,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3647,Z7501,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,Z7567,(R u1 Z12 1)⟩,⟨Z970,(R Z4875 u78 78),Z970,Z970⟩,⟨(R u68 Z1864 68),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),(R Z7056 u77 77),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4031 u78 78),Z7708,(R u1 Z187 1)⟩,⟨Z1129,(R Z5044 u124 124),Z1129,Z1129⟩,⟨(R Z2027 u111 111),Z6719,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2928 57),(R (R Z7179 u31 31) u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R Z7824 u111 111),(R u65 Z427 65)⟩,⟨(R Z1310 u30 30),Z5229,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6821,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3232 u64 64),(R Z7303 u77 77),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4739 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1599,Z5530,Z1599,Z1599⟩,⟨Z2646,(R Z6924 u77 77),Z2646,Z2646⟩,⟨Z3488,Z7432,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z7622 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z4917,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1931,Z1931⟩,⟨(R u53 Z2819 53),Z7080,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4109 u124 124),(R (R Z7735 u30 30) u31 31),(R Z275 u78 78)⟩,⟨Z1163,Z5072,Z1163,Z1163⟩,⟨(R u112 Z2064 112),Z6743,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2951 57),(R Z7199 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z515,Z4490,(R Z7848 u64 64),Z515⟩,⟨Z1337,(R (R Z5273 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2419,(R (R Z6847 u30 30) u64 64),Z2419,Z2419⟩,⟨(R u112 Z3298 112),(R (R Z7343 u30 30) u77 77),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z748,(R (R Z4765 u78 78) u124 124),Z748,Z748⟩,⟨(R u65 Z1694 65),Z5557,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2678,Z6953,Z2678,Z2678⟩,⟨Z3547,(R (R Z7452 u30 30) u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R Z7650 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z4968,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z5868,Z1963,Z1963⟩,⟨Z2878,(R Z7119 u31 31),Z2878,Z2878⟩⟩,⟨⟨Z332,Z4166,(R (R Z7763 u30 30) u111 111),Z332⟩,⟨(R u32 Z1193 32),Z5136,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6761 u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7246,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4569 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1404 27),Z5308,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6875 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3373,(R (R (R Z7369 u31 31) u64 64) u77 77),Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z4817 u78 78),Z811,Z811⟩,⟨Z1776,Z5675,Z1776,Z1776⟩,⟨(R u53 Z2721 53),(R Z6989 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,Z7477,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R Z7682 u111 111),(R u68 Z163 68)⟩,⟨Z1113,(R Z5009 u124 124),Z1113,Z1113⟩,⟨Z1984,Z6425,Z1984,Z1984⟩,⟨Z2904,(R (R Z7144 u31 31) u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),Z4220,Z7797,(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),Z5163,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2225,Z6782,Z2225,Z2225⟩,⟨Z3158,(R Z7280 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z620,Z4607,Z620,Z620⟩,⟨(R Z1495 u125 125),(R (R Z5377 u42 42) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2599,(R Z6901 u77 77),Z2599,Z2599⟩,⟨Z3424,(R (R Z7397 u64 64) u77 77),Z3424,Z3424⟩⟩,⟨⟨Z905,(R Z4854 u78 78),Z905,Z905⟩,⟨(R u4 Z1828 4),(R (R Z5715 u42 42) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R Z7026 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3684,Z7508,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7580,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z4895 u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1877 53),(R (R Z5775 u42 42) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2786 117),(R Z7063 u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4038 u78 78) u124 124),(R Z7717 u64 64),(R u65 Z213 65)⟩,⟨Z1136,Z5050,Z1136,Z1136⟩,⟨Z2033,Z6727,Z2033,Z2033⟩,⟨(R u121 Z2934 121),(R Z7184 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z461,Z4377,(R Z7834 u111 111),Z461⟩,⟨Z1317,(R (R Z5248 u42 42) u106 106),Z1317,Z1317⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z6828 u64 64),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3237 u31 31),(R Z7316 u77 77),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z709,(R Z4745 u78 78),Z709,Z709⟩,⟨(R Z1603 u96 96),(R Z5539 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2659,(R (R Z6931 u64 64) u77 77),Z2659,Z2659⟩,⟨Z3495,Z7438,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,Z7635,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z4925,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1938,(R Z5808 u124 124),Z1938,Z1938⟩,⟨(R u117 Z2833 117),Z7087,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,Z4118,(R (R Z7739 u30 30) u31 31),Z281⟩,⟨Z1175,(R Z5085 u124 124),Z1175,Z1175⟩,⟨(R u112 Z2070 112),(R Z6747 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2979 121),Z7220,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4503 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u27 Z1343 27),Z5280,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z6855 u31 31) u64 64),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3321,(R Z7349 u77 77),Z3321,Z3321⟩⟩,⟨⟨(R Z756 u111 111),(R Z4775 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1712,(R Z5584 u124 124),Z1712,Z1712⟩,⟨Z2692,(R Z6970 u64 64),Z2692,Z2692⟩,⟨Z3566,(R (R Z7460 u31 31) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3862,(R Z7658 u31 31),(R u4 Z145 4)⟩,⟨Z1076,Z4975,Z1076,Z1076⟩,⟨Z1969,Z6077,Z1969,Z1969⟩,⟨Z2890,(R Z7125 u111 111),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z339 4),Z4175,(R (R Z7768 u30 30) u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1202 32),(R Z5145 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2193,(R Z6767 u77 77),Z2193,Z2193⟩,⟨(R u121 Z3039 121),(R Z7252 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4575 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5312,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2506 112),(R (R Z6882 u64 64) u111 111),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3382,(R (R Z7382 u64 64) u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R Z4824 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3617,(R Z7483 u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3886,(R (R Z7688 u30 30) u31 31),(R u68 Z167 68)⟩,⟨Z1117,(R (R Z5015 u42 42) u106 106),Z1117,Z1117⟩,⟨Z2000,(R Z6481 u111 111),Z2000,Z2000⟩,⟨Z2908,(R Z7162 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z377 68),Z4239,Z7803,(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5186,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u111 111),Z6789,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7287 u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z653,Z4678,Z653,Z653⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R Z5381 u42 42) u106 106),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2605,(R Z6908 u31 31),Z2605,Z2605⟩,⟨Z3430,Z7412,Z3430,Z3430⟩⟩,⟨⟨Z914,(R Z4858 u78 78),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z5722 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R Z7034 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3691,(R Z7513 u31 31),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R (R Z7588 u30 30) u31 31),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4900 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R (R Z5779 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2805,(R (R Z7067 u64 64) u77 77),Z2805,Z2805⟩⟩,⟨⟨Z243,Z4057,(R Z7722 u64 64),Z243⟩,⟨(R Z1154 u31 31),(R Z5055 u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2052 u48 48),(R Z6732 u77 77),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),Z7190,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z469,Z4398,Z7838,Z469⟩,⟨Z1326,Z5259,Z1326,Z1326⟩,⟨Z2368,Z6833,Z2368,Z2368⟩,⟨Z3255,(R Z7328 u77 77),Z3255,Z3255⟩⟩,⟨⟨Z716,(R Z4749 u78 78),Z716,Z716⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z5545 u42 42) u106 106),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2666,(R Z6937 u31 31),Z2666,Z2666⟩,⟨Z3505,Z7442,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,Z7641,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),Z4933,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1947,Z5813,Z1947,Z1947⟩,⟨(R u117 Z2843 117),(R Z7106 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z304,Z4133,(R Z7749 u30 30),Z304⟩,⟨Z1180,Z5106,Z1180,Z1180⟩,⟨(R u112 Z2076 112),Z6753,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3000 57),Z7232,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4520,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R u27 Z1366 27) u31 31),Z5284,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨(R u112 Z2494 112),(R Z6862 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3341,(R (R Z7356 u30 30) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z764 32),(R Z4782 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1744,(R Z5660 u124 124),Z1744,Z1744⟩,⟨Z2704,(R Z6979 u111 111),Z2704,Z2704⟩,⟨Z3575,Z7466,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R Z7666 u64 64),(R u4 Z153 4)⟩,⟨(R Z1100 u30 30),(R Z4999 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,(R Z6106 u77 77),Z1973,Z1973⟩,⟨Z2896,(R Z7132 u30 30),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z346 4),Z4197,(R Z7783 u31 31),(R u4 Z346 4)⟩,⟨Z1215,(R (R Z5152 u42 42) u106 106),Z1215,Z1215⟩,⟨Z2202,(R Z6772 u77 77),Z2202,Z2202⟩,⟨(R Z3074 u64 64),(R Z7261 u31 31),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5331,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6889,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3388,(R Z7388 u77 77),Z3388,Z3388⟩⟩,⟨⟨Z885,(R Z4840 u78 78),Z885,Z885⟩,⟨Z1814,(R Z5699 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z7009,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3637,(R (R Z7487 u64 64) u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4001 u78 78),(R Z7695 u30 30),(R u68 Z171 68)⟩,⟨Z1121,(R (R Z5019 u42 42) u106 106),Z1121,Z1121⟩,⟨Z2007,(R Z6521 u111 111),Z2007,Z2007⟩,⟨(R u57 Z2914 57),Z7168,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,Z4258,(R Z7809 u111 111),Z387⟩,⟨(R u121 Z1268 121),(R Z5191 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨Z3200,(R Z7292 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z659,Z4686,Z659,Z659⟩,⟨Z1544,Z5389,Z1544,Z1544⟩,⟨Z2610,(R Z6914 u111 111),Z2610,Z2610⟩,⟨Z3446,(R Z7420 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z940,(R (R (R Z4864 u42 42) u78 78) u106 106),Z940,Z940⟩,⟨(R u68 Z1851 68),Z5745,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),Z7038,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3719,(R Z7521 u64 64),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3730,(R (R Z7536 u31 31) u111 111),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),(R Z4872 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z5752,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),(R Z7050 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4011 u42 42) u78 78) u106 106),(R Z7703 u31 31),(R u1 Z176 1)⟩,⟨Z1126,Z5027,Z1126,Z1126⟩,⟨Z2022,Z6714,Z2022,Z2022⟩,⟨(R u57 Z2922 57),(R Z7176 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,Z7819,(R u65 Z415 65)⟩,⟨Z1288,Z5224,Z1288,Z1288⟩,⟨(R (R Z2268 u42 42) u48 48),Z6814,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3208 u125 125),(R Z7299 u77 77),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z670,(R Z4722 u124 124),Z670,Z670⟩,⟨Z1593,Z5523,Z1593,Z1593⟩,⟨Z2635,(R Z6921 u77 77),Z2635,Z2635⟩,⟨Z3471,Z7428,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,Z7616,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4905,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5784 u42 42) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2810 53),Z7077,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z254,Z4088,(R Z7732 u64 64),Z254⟩,⟨Z1160,Z5069,Z1160,Z1160⟩,⟨(R u112 Z2058 112),(R Z6738 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2947 57),Z7195,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R (R Z4473 u42 42) u106 106),(R Z7843 u111 111),Z493⟩,⟨Z1334,Z5267,Z1334,Z1334⟩,⟨(R u109 Z2382 109),(R Z6843 u30 30),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7339 u77 77),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z736,(R (R (R Z4758 u42 42) u78 78) u106 106),Z736,Z736⟩,⟨(R u1 Z1663 1),(R (R Z5550 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,Z6944,Z2672,Z2672⟩,⟨Z3538,(R Z7449 u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R Z7646 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4942 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z5860 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2848 117),(R Z7115 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z328,(R (R Z4149 u42 42) u106 106),(R Z7759 u30 30),Z328⟩,⟨(R u32 Z1187 32),(R (R Z5128 u42 42) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2123 121),Z6758,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),Z7242,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4555 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5303,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u112 Z2499 112),(R Z6871 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3357,(R (R (R Z7361 u30 30) u64 64) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u112 Z791 112),(R Z4814 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1763 u106 106),(R (R (R Z5669 u42 42) u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2716 u124 124),Z6986,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3593,Z7474,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,Z7676,(R u68 Z160 68)⟩,⟨Z1105,Z5006,Z1105,Z1105⟩,⟨Z1979,(R Z6251 u77 77),Z1979,Z1979⟩,⟨Z2901,(R Z7139 u31 31),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4213 u42 42) u106 106),(R (R Z7793 u31 31) u64 64),(R u68 Z361 68)⟩,⟨(R Z1230 u96 96),Z5160,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2219,(R Z6777 u77 77),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7275 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4586 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1472 u30 30),(R Z5370 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2581,Z6897,Z2581,Z2581⟩,⟨Z3418,(R (R Z7394 u64 64) u77 77),Z3418,Z3418⟩⟩,⟨⟨Z897,(R (R (R Z4849 u42 42) u78 78) u106 106),Z897,Z897⟩,⟨(R u4 Z1822 4),(R (R Z5712 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z7021 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3651,(R Z7502 u30 30),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7575 u111 111),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z4891 u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1865,(R (R Z5759 u42 42) u106 106),Z1865,Z1865⟩,⟨(R u117 Z2783 117),(R Z7057 u77 77),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4034 u78 78),(R Z7711 u64 64),(R u65 Z202 65)⟩,⟨Z1130,Z5047,Z1130,Z1130⟩,⟨(R Z2028 u111 111),Z6720,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2929 57),(R Z7180 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4373,(R Z7827 u111 111),(R u65 Z428 65)⟩,⟨(R Z1311 u30 30),(R Z5232 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u109 Z2326 109),Z6823,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7304 u77 77) u111 111),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z705,(R Z4740 u78 78),Z705,Z705⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5532 u42 42) u106 106),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2648,(R Z6928 u77 77),Z2648,Z2648⟩,⟨Z3489,(R Z7433 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R (R Z7631 u64 64) u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z4918 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1933,(R (R Z5788 u42 42) u106 106),Z1933,Z1933⟩,⟨(R u53 Z2820 53),(R Z7081 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4112 u124 124),(R (R Z7736 u30 30) u31 31),(R Z276 u78 78)⟩,⟨Z1165,Z5074,Z1165,Z1165⟩,⟨(R u112 Z2065 112),Z6744,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2953 57),Z7200,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z523,Z4491,(R (R Z7850 u64 64) u111 111),Z523⟩,⟨Z1338,(R (R (R Z5274 u42 42) u106 106) u124 124),Z1338,Z1338⟩,⟨Z2420,(R Z6850 u31 31),Z2420,Z2420⟩,⟨(R u112 Z3304 112),(R (R Z7344 u31 31) u77 77),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z4772 u78 78),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u65 Z1698 65),(R Z5574 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z6958 u64 64),Z2683,Z2683⟩,⟨Z3548,(R Z7455 u31 31),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R (R Z7651 u30 30) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4969 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,Z5958,Z1965,Z1965⟩,⟨(R Z2880 u64 64),Z7122,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z333,Z4167,(R Z7764 u30 30),Z333⟩,⟨(R u32 Z1196 32),(R (R Z5138 u42 42) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,Z6762,Z2189,Z2189⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7247 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4570 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1407 32),Z5309,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6877 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3375,(R (R Z7376 u64 64) u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R Z4820 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5676,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z6991 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3614,(R Z7478 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R Z7684 u64 64),(R u68 Z164 68)⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨Z1986,(R Z6445 u64 64),Z1986,Z1986⟩,⟨Z2905,Z7154,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z371 68),Z4230,Z7799,(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),Z5183,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2230,(R Z6783 u30 30),Z2230,Z2230⟩,⟨(R Z3179 u64 64),(R Z7282 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4608,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R Z5378 u42 42) u106 106),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2600,Z6902,Z2600,Z2600⟩,⟨Z3425,Z7405,Z3425,Z3425⟩⟩,⟨⟨Z908,(R Z4855 u78 78),Z908,Z908⟩,⟨(R u4 Z1831 4),(R (R Z5716 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7028 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3686,Z7510,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7585 u111 111),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4896 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z7064 u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4039 u78 78) u124 124),Z7718,(R u65 Z214 65)⟩,⟨Z1139,Z5052,Z1139,Z1139⟩,⟨Z2040,(R Z6728 u111 111),Z2040,Z2040⟩,⟨(R u121 Z2936 121),(R (R Z7185 u77 77) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4382 u42 42) u106 106),Z7835,(R Z462 u42 42)⟩,⟨Z1319,Z5254,Z1319,Z1319⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z6829 u30 30),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨Z3242,(R (R Z7317 u77 77) u111 111),Z3242,Z3242⟩⟩,⟨⟨Z710,(R Z4746 u78 78),Z710,Z710⟩,⟨(R (R Z1604 u91 91) u96 96),Z5540,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2660,Z6934,Z2660,Z2660⟩,⟨Z3498,Z7439,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,Z7637,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨Z1939,Z5809,Z1939,Z1939⟩,⟨(R u117 Z2834 117),Z7091,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z301,Z4120,(R (R (R Z7740 u30 30) u31 31) u64 64),Z301⟩,⟨Z1177,Z5103,Z1177,Z1177⟩,⟨(R u112 Z2071 112),Z6749,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2981 121),(R Z7224 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z541,Z4506,Z541,Z541⟩,⟨(R u27 Z1349 27),Z5281,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u112 Z2491 112),Z6857,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3331,(R (R Z7350 u77 77) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4779 u78 78),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1724,(R (R Z5653 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2693,Z6971,Z2693,Z2693⟩,⟨Z3570,Z7462,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R (R Z7659 u31 31) u64 64),(R u4 Z147 4)⟩,⟨Z1088,(R Z4976 u124 124),Z1088,Z1088⟩,⟨Z1970,(R Z6097 u64 64),Z1970,Z1970⟩,⟨Z2893,(R Z7127 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z340 4),(R Z4178 u124 124),(R (R Z7773 u31 31) u111 111),(R u4 Z340 4)⟩,⟨Z1205,Z5147,Z1205,Z1205⟩,⟨Z2194,(R Z6768 u77 77),Z2194,Z2194⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7253 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4576 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5328,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7384 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z859,(R Z4825 u78 78),Z859,Z859⟩,⟨Z1799,Z5694,Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z7001 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3619,Z7484,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3907,(R Z7691 u30 30),(R u68 Z168 68)⟩,⟨Z1118,(R (R Z5016 u42 42) u106 106),Z1118,Z1118⟩,⟨Z2001,(R Z6490 u64 64),Z2001,Z2001⟩,⟨Z2909,Z7163,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z378 68),(R Z4242 u124 124),(R Z7805 u111 111),(R u68 Z378 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5188,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2238 u111 111),(R Z6790 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3183 u30 30),(R Z7289 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z654,Z4679,Z654,Z654⟩,⟨Z1531,Z5384,Z1531,Z1531⟩,⟨Z2607,Z6909,Z2607,Z2607⟩,⟨Z3441,(R Z7414 u31 31),Z3441,Z3441⟩⟩,⟨⟨Z916,(R (R (R Z4859 u42 42) u78 78) u106 106),Z916,Z916⟩,⟨(R u4 Z1837 4),Z5723,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3692,Z7514,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R (R Z7596 u30 30) u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z4901 u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z7070,Z2806,Z2806⟩⟩,⟨⟨Z248,Z4068,(R Z7726 u64 64),Z248⟩,⟨(R Z1155 u31 31),Z5059,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2053,Z6733,Z2053,Z2053⟩,⟨(R u121 Z2943 121),Z7191,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4406,(R Z7839 u64 64),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,Z5263,Z1328,Z1328⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),Z6835,(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7331 u64 64) u77 77),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z718,(R Z4750 u78 78),Z718,Z718⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5546 u42 42) u106 106),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2667,Z6938,Z2667,Z2667⟩,⟨Z3527,(R Z7443 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R Z7642 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4934 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1948,(R Z5814 u124 124),Z1948,Z1948⟩,⟨(R u117 Z2844 117),(R Z7108 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z315,Z4134,(R (R Z7751 u30 30) u111 111),Z315⟩,⟨Z1181,Z5111,Z1181,Z1181⟩,⟨Z2079,(R Z6754 u30 30),Z2079,Z2079⟩,⟨(R u57 Z3001 57),(R Z7235 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R Z4543 u124 124),Z546,Z546⟩,⟨(R (R u27 Z1367 27) u31 31),Z5298,(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R u112 Z2495 112),Z6863,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3351,(R (R Z7357 u30 30) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u32 Z766 32),(R Z4785 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1750,(R (R Z5663 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2705,(R Z6981 u64 64),Z2705,Z2705⟩,⟨Z3577,Z7468,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,Z7667,(R u4 Z154 4)⟩,⟨(R Z1101 u30 30),Z5000,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨Z2897,(R Z7133 u30 30),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R (R Z7784 u31 31) u111 111),(R u4 Z347 4)⟩,⟨Z1218,(R (R Z5153 u42 42) u106 106),Z1218,Z1218⟩,⟨Z2207,(R Z6773 u77 77),Z2207,Z2207⟩,⟨(R Z3075 u64 64),(R (R Z7262 u31 31) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4581 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z5334,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6890,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R (R Z7389 u77 77) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z887,(R Z4845 u78 78),Z887,Z887⟩,⟨Z1815,(R Z5705 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z7010,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,(R Z7488 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4002 u78 78),(R (R Z7696 u30 30) u64 64),(R u68 Z172 68)⟩,⟨Z1122,(R (R Z5020 u42 42) u106 106),Z1122,Z1122⟩,⟨Z2009,(R Z6529 u64 64),Z2009,Z2009⟩,⟨(R u57 Z2916 57),(R Z7169 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4266,Z7810,(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5198 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2250,Z6798,Z2250,Z2250⟩,⟨Z3204,(R Z7295 u77 77),Z3204,Z3204⟩⟩,⟨⟨Z661,(R Z4698 u124 124),Z661,Z661⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5415 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2611,Z6915,Z2611,Z2611⟩,⟨Z3456,Z7421,Z3456,Z3456⟩⟩,⟨⟨Z950,(R (R (R (R Z4865 u42 42) u78 78) u106 106) u124 124),Z950,Z950⟩,⟨(R u68 Z1853 68),Z5746,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z7042,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3721,(R (R Z7522 u30 30) u31 31),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32649 ok32649)
