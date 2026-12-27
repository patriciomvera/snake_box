import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35076 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 7969876226739257507860) (lf 155653)) (node (lf 1400875) (lf 117653516222471) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 1135002771931168814) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110232232) (lf 124809469132820) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1812045835) (lf 3441009) (lf 114359544709146) (lf 1812045835)) (node (lf 1080961229026295952) (lf 688172) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781650092566125297806) (lf 1035926877187637300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 1022421581366280248) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 1089636) (lf 1044956070835716132) (lf 14161207443)) (node (lf 16711622837) (lf 126457662455886) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881991) (lf 1117004865827799116) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 7231844329804901122060) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214764557) (lf 98964972666932) (lf 114362363281476) (lf 2214764557)) (node (lf 12819243169) (lf 1008908577555300396) (lf 12819243169) (lf 12819243169)) (node (lf 193520556703776) (lf 1135033558256894042) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293449) (lf 7305793436785970806798) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3391829) (lf 990876590483390486) (lf 1597575)) (node (lf 33538393350181) (lf 117656670388310) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921925) (lf 1144009971320258606) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 1022420479841370138) (lf 1958125) (lf 1958125))) (node (node (lf 112709673787531) (lf 3506553) (lf 96767761055776) (lf 112709673787531)) (node (lf 31339638579237) (lf 11677679662) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461298454544) (lf 9150503897146556252218) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057856721) (lf 1022431477373730878) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 17046741118) (lf 127554489745446) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 14362116182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769431) (lf 1135020364117262414) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641107641) (lf 6936804511016068513804) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2886000675) (lf 1116991672560844852) (lf 8560262142076933308496) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 136347495596076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 9372026979807314968678) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 7969669061156398088212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 122887) (lf 3440987) (lf 14899396630) (lf 122887)) (node (lf 25841409253391) (lf 131948912263175) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960662733) (lf 7600977391653600460852) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 1022420480244023328) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 3539327) (lf 7969930276531855818784) (lf 1140973581)) (node (lf 101716973625493) (lf 126455917625396) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966728) (lf 9298122885732774887482) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974899) (lf 2056412) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 6040158213) (lf 1044956071641022512) (lf 3825475609)) (node (lf 68723570860085) (lf 136354475212896) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930377) (lf 1080987063388209236) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050675347516) (lf 118756651761676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 1116994971095728186) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1135039055815114796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1022425976460066828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457325) (lf 990879888884105236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187975) (lf 3539301) (lf 96767358402586) (lf 1187975)) (node (lf 8781505959233624260750) (lf 1080990363332509798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 1035926877187506228) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523751535) (lf 124809469263908) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 13691297868) (lf 96768029491236) (lf 14026940557)) (node (lf 12013854871) (lf 139650460008506) (lf 12013854871) (lf 12013854871)) (node (lf 46734814781461) (lf 963882476215369804) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 7969660049559096819724) (lf 2007157) (lf 2007157))) (node (node (lf 3959644171) (lf 95666437783598) (lf 107764756545596) (lf 3959644171)) (node (lf 174830805049390) (lf 139654620758136) (lf 174830805049390) (lf 174830805049390)) (node (lf 138553499295948) (lf 1080981565830021206) (lf 138553499295948) (lf 138553499295948)) (node (lf 14093884496544902529086) (lf 90169483231246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288670245) (lf 1080976069815566412) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 9150422825756193669166) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 15234875406) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227961) (lf 96766955749396) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 108861583835156) (lf 286731)) (node (lf 3959808043) (lf 6711574533) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 9150548926545760272430) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 16845537300) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3359091) (lf 1044956070164627482) (lf 10403029131)) (node (lf 3959840803) (lf 819244) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412365) (lf 8855473082258443518004) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 15235219512) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 15435874311) (lf 999895885439959078) (lf 1220629)) (node (lf 16711622825) (lf 139651802185806) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 9371981929517390020684) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 999887087601975308) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888104259596) (lf 98964972716084) (lf 14765555780) (lf 1279039888104259596)) (node (lf 12416589985) (lf 112155823800364) (lf 12416589985) (lf 12416589985)) (node (lf 123710025179345) (lf 1035951066443448416) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211535) (lf 7969885230639977381902) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3539285) (lf 999895884366217238) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 1080981567239487574) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386436) (lf 9372026949020989390894) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 1022431474957811738) (lf 1941675) (lf 1941675))) (node (node (lf 112159850864772) (lf 3391869) (lf 101165807632416) (lf 112159850864772)) (node (lf 33538930286629) (lf 131953073193006) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595533) (lf 9150512904345811009594) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587536) (lf 124809469542470) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879251) (lf 98959536521221) (lf 999902483180912688) (lf 118207768879251)) (node (lf 105016045559963) (lf 138552827412566) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865689) (lf 9298194954321929224270) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905573990584) (lf 7231970430594467725324) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013838499) (lf 918836587491065914) (lf 14899871824) (lf 12013838499)) (node (lf 55531042086981) (lf 1144031961552699436) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 9372081028500401651824) (lf 1859747) (lf 1859747)) (node (lf 3522845) (lf 6789095454835348815892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3318163) (lf 7969714100451206758426) (lf 1171591)) (node (lf 97318524510375) (lf 126452763508836) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 1022435873407041568) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 1105964) (lf 118757993938976) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855446076609906933904) (lf 1144016568389943354) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395718072385586) (lf 15571116136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 126452763508780) (lf 103366441533496) (lf 10805780631)) (node (lf 4094074925) (lf 16107044964) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454570648) (lf 139646433263700) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104664395965) (lf 14899314700) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88859811084653856798556166) (lf 927853682350473292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 6862999539014284247086) (lf 118211393167559) (lf 118211393167559)) (node (lf 1044962122311188646) (lf 124809469067276) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3457327) (lf 6936714443421567451156) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3457383) (lf 7010609509406131847194) (lf 1187973)) (node (lf 62125695688721) (lf 1144040758115811430) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609573945543) (lf 1144013269855010868) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927759) (lf 1022420480646676518) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 13825531982) (lf 7231970443788607258660) (lf 7674638256168252850316)) (node (lf 101167016493206) (lf 13690945612) (lf 101167016493206) (lf 101167016493206)) (node (lf 12544308436063486623764) (lf 1117004865827668044) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131061) (lf 81373255860236) (lf 8121131061) (lf 8121131061))) (node (node (lf 102264984453258) (lf 1080959577006932014) (lf 14765490236) (lf 102264984453258)) (node (lf 1564847) (lf 1008901980485435436) (lf 1564847) (lf 1564847)) (node (lf 140202833862871) (lf 9371981935014948159574) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204511576254) (lf 91268994875406) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 7046832169) (lf 113258623828046) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 8855355985369596788782) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 1022407285298987028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 999900282278576148) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 990910675210141716) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 131948912214021) (lf 12550791339) (lf 12550791339)) (node (lf 6107521035) (lf 1080959575597465646) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 124809469149206) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3506547) (lf 6936714450018637217824) (lf 11476787339)) (node (lf 12148170915) (lf 16912449580) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434513) (lf 9298239976024551850036) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 1022435875286089788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704687637) (lf 16107044871) (lf 999903582021468198) (lf 5704687637)) (node (lf 136901614280857) (lf 819284) (lf 136901614280857) (lf 136901614280857)) (node (lf 999917878962176150) (lf 113256409235534) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13872496543863466164312) (lf 7969732107153134878732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 98962757812229) (lf 8560226107782356140102) (lf 1318945)) (node (lf 104466222547104) (lf 1144026463994478636) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890961569) (lf 9372081019704308629600) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 999913476015652878) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3473751) (lf 999903580947726358) (lf 106501)) (node (lf 90673421238059478307602444) (lf 1144031961552699399) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124497688531337228) (lf 837768492375031860) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958059) (lf 124809469181978) (lf 1958059) (lf 1958059))) (node (node (lf 96216999387275) (lf 3506557) (lf 103364830920736) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 102266661453876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085573265) (lf 102260621869114) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367650955440) (lf 124809469624400) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 102263507337260) (lf 990899681972748336) (lf 1253401)) (node (lf 9224227824150620029098) (lf 15435874394) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048106303450790821912) (lf 9298276019115222040654) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1040507) (lf 999903580276637708) (lf 1040507) (lf 1040507))) (node (node (lf 55528894275619) (lf 102260621656069) (lf 14899937368) (lf 55528894275619)) (node (lf 918844288368394372) (lf 139646433181740) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598382910851810972958756) (lf 1022399588180606988) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522851) (lf 990876590349172756) (lf 3522851) (lf 3522851)))) (node (node (node (lf 139271) (lf 3473761) (lf 87971265249306) (lf 139271)) (node (lf 131403519221927) (lf 131948912345095) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 927840484922605620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 15235022880) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 11678048302) (lf 14899478560) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 117660227125306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933443) (lf 1035930175722520634) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 5682263784414951669772) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 138547391594540) (lf 990910677626060856) (lf 12416393365)) (node (lf 12685107381) (lf 131956831289446) (lf 12685107381) (lf 12685107381)) (node (lf 1558312547387064394) (lf 1144040757645852756) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1139548161054572732) (lf 82472901722126) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15503515811) (lf 112156226453509) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 9297969756748374245422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1022401787338113038) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260721) (lf 999889287162134548) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253521) (lf 3391851) (lf 8560136011600552755226) (lf 1253521)) (node (lf 11216124826914660876304) (lf 1144046255673950320) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609573945487) (lf 1008905279020679220) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449731119) (lf 124809469280294) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 1106004) (lf 999903581887250468) (lf 3422724115)) (node (lf 66524279119913) (lf 136353133035596) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106488855) (lf 1008918473160212556) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 6936669403027247153164) (lf 7852564565) (lf 7852564565))) (node (node (lf 102264984453258) (lf 1135002772535476270) (lf 14899724350) (lf 102264984453258)) (node (lf 17114325179) (lf 927840484519739436) (lf 17114325179) (lf 17114325179)) (node (lf 139653010940118) (lf 9372081014206750490710) (lf 139653010940118) (lf 139653010940118)) (node (lf 3416479) (lf 96766553096206) (lf 3416479) (lf 3416479))) (node (node (lf 12416524455) (lf 1035941172919189582) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 927837187461464110) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 1022421578950361108) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 999902481301864468) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1044956069761974292) (lf 1597573)) (node (lf 837765199679471754) (lf 136348368306260) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893198019) (lf 1035923578652753966) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 1022405086678351898) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 91270202834976) (lf 7453250302387237781643)) (node (lf 1466515) (lf 112161863598126) (lf 1466515) (lf 1466515)) (node (lf 62128917192777) (lf 918836584605384762) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 12617277500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83572884127876) (lf 16912523388) (lf 999907980068044838) (lf 83572884127876)) (node (lf 34638710399027) (lf 16912449620) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 8855401038958056620110) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 7231916387398939181068) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 123156108083344) (lf 1080962874132037637) (lf 1044957172629045318) (lf 123156108083344)) (node (lf 4765294659) (lf 117653516222508) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 1135043453861691492) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211543) (lf 1044957168870948878) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3277145) (lf 114359276273686) (lf 1155205)) (node (lf 26941189349391) (lf 6711623687) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 837768493448773684) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 16845586458) (lf 2056363) (lf 2056363))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7674728328156437577760) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 117659824472116) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085556881) (lf 1144016568389894202) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 1044959922616074328) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 5637505029) (lf 990906279042613296) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 17046683738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930391) (lf 6711623764) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089211) (lf 999907978323214348) (lf 2089211) (lf 2089211))) (node (node (lf 92370051022980) (lf 102261292744709) (lf 92370051022980) (lf 92370051022980)) (node (lf 1630279) (lf 139646433263660) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022408384273760268) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 6789122476433113088020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335889) (lf 3391845) (lf 90170288537626) (lf 335889)) (node (lf 8781505959783715651750) (lf 136347495727111) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 9371873829932193398836) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 1022420480512458788) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 12080701492) (lf 6936768495413189017636) (lf 11879456911)) (node (lf 12819308711) (lf 126456320278586) (lf 12819308711) (lf 12819308711)) (node (lf 14430134467) (lf 9298239979323086733370) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 6789068428839538032652) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 810743599364210734) (lf 14899675192) (lf 14564139161)) (node (lf 138551150198964) (lf 136355548954736) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103322218701) (lf 1135043453861691476) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832141422) (lf 999887087736193038) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2751782949) (lf 112159112331340) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 7896044228741662457902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 936826794463068174) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473717) (lf 91269397528596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646745) (lf 3539307) (lf 104463939911706) (lf 1646745)) (node (lf 16174686383) (lf 12080021548) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 1144013269855060020) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194287) (lf 1044959919931719728) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 1089626) (lf 999907979933827108) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 117661569302606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511405016791359471638) (lf 1117004865827717196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114357) (lf 999883789067042828) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093911067) (lf 918833285130780677) (lf 7969930296323065118788) (lf 4093911067)) (node (lf 12819341489) (lf 1080962874132037676) (lf 12819341489) (lf 12819341489)) (node (lf 1843297) (lf 131948912345178) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8560136005003482988558) (lf 3178761) (lf 3178761))) (node (node (lf 15637749925) (lf 1144027563976278094) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 9298086850338686091310) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803273) (lf 1022435872601735188) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 7969849205141493235732) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 990899680093700116) (lf 548869)) (node (lf 3154485291) (lf 6040485893) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1144009971320127534) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129196200) (lf 1044959918052671508) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5033271307) (lf 3457393) (lf 990910675612794906) (lf 5033271307)) (node (lf 1466419) (lf 14362001452) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1080962874132430900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718383) (lf 936849884207251512) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 1106020) (lf 14765293604) (lf 12013756563)) (node (lf 1515689) (lf 131955220676686) (lf 1515689) (lf 1515689)) (node (lf 122610110881943) (lf 1144026463994675276) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 7674566187574735667212) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911061) (lf 98961684070407) (lf 990910678431367236) (lf 4093911061)) (node (lf 12685090993) (lf 1080966172666970156) (lf 12685090993) (lf 12685090993)) (node (lf 123710025212121) (lf 1144040757645852762) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326217) (lf 999906878945787918) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3424597) (lf 7969714098252183502870) (lf 1204363)) (node (lf 26941055082509) (lf 117656670470230) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 9150620984139798331438) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 1022421579353014298) (lf 1941731) (lf 1941731))) (node (node (lf 79174300680324) (lf 3187075) (lf 7969822190140798730272) (lf 79174300680324)) (node (lf 31339638579221) (lf 123156980039726) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553901350691461164236816) (lf 9371864826031473524794) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856689) (lf 1044959920871243838) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252013892092182534) (lf 17046683655) (lf 990893084902883376) (lf 1252013892092182534)) (node (lf 94905178115550791936065562) (lf 126458199326806) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 1144027563506221134) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 999900281741705228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87650737709102135901454371) (lf 1135006071070359604) (lf 118761215164496) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 139646433132588) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 9298276032309361573990) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 999881590580625428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3473755) (lf 127553416003606) (lf 188423)) (node (lf 34637770711055) (lf 136347495645189) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 918833285667848244) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 1022421579755667488) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 1105925) (lf 999913477223612448) (lf 2214731791)) (node (lf 134702591025301) (lf 131953475846196) (lf 134702591025301) (lf 134702591025301)) (node (lf 8265082710607389065360) (lf 9371909862027747311674) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 127558584352872) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 8926216236) (lf 14765391920) (lf 5972959257)) (node (lf 4094124077) (lf 138553498501216) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930329) (lf 1144037459110920276) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436586065756220) (lf 122060555780108) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 56628003282983) (lf 1135009369605242938) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 1144046255204073516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1022431474018287628) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506477) (lf 999887088138846228) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253511) (lf 3359079) (lf 6936804518712649908250) (lf 1253511)) (node (lf 1450033) (lf 1080990363466727526) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551566) (lf 1080962874132299828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211023) (lf 1044959919126413348) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 13691314252) (lf 990893084097576996) (lf 11879587985)) (node (lf 12819161239) (lf 113263388508236) (lf 12819161239) (lf 12819161239)) (node (lf 48933972254741) (lf 112156226519116) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389599349) (lf 990873291277369356) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107127819) (lf 95666437832750) (lf 108864268189756) (lf 6107127819)) (node (lf 1564859) (lf 139654889193596) (lf 1564859) (lf 1564859)) (node (lf 16913244364) (lf 1144031961552732246) (lf 16913244364) (lf 16913244364)) (node (lf 140203773386943) (lf 7674593210272011567118) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825541157) (lf 1117004865827602437) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 9297996778346138517550) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 16845488142) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 6936804515414115024916) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 990906277163565076) (lf 548875)) (node (lf 3959775267) (lf 8926298196) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 9298122879135705120814) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 1022407285433204758) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3391859) (lf 14765211674) (lf 11476770955)) (node (lf 3959840787) (lf 15435874348) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434573) (lf 9150620987438333214772) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 16845832248) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704425491) (lf 15436144742) (lf 96768163708966) (lf 5704425491)) (node (lf 12416622761) (lf 14362001492) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 9150666036628746534988) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 87970325725196) (lf 2039929) (lf 2039929))) (node (node (lf 1279055281669750804) (lf 98965106933812) (lf 14899773508) (lf 1279055281669750804)) (node (lf 855787295642878112) (lf 963882476215304236) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025179297) (lf 1080987063388242016) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 990900779202691086) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3359063) (lf 96767089967126) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 1080981567373705302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12248998395249496195084) (lf 9298276001523035996206) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958115) (lf 1022435873004388378) (lf 1958115) (lf 1958115))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 990895282852429856) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 136351119769646) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 9298086856935755857978) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587504) (lf 1044959921408114758) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429659287) (lf 98964972404780) (lf 8560136023695180660784) (lf 14429659287)) (node (lf 103916399648923) (lf 139652339056726) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 9371981930616901648462) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121530463204868280) (lf 990895281510252556) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476983971) (lf 927843783054671877) (lf 127557308317776) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 6711623724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 9372081032898448162936) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 6936669407425293664276) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3375457) (lf 990879889286758426) (lf 1237127)) (node (lf 97318524510351) (lf 126452897726564) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 918833286741590068) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 124809335013408) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 11677319173) (lf 122060555943968) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 112162668904506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609772716176) (lf 1008908577824047162) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 5903597691702104670220) (lf 2056437) (lf 2056437))) (node (node (lf 12416393367) (lf 131950321729580) (lf 999903583229427768) (lf 12416393367)) (node (lf 68723570810925) (lf 16643981412) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117012018962432152) (lf 1080990361923141716) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104127525053) (lf 127552744914956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745435815) (lf 112155823800325) (lf 11745435815) (lf 11745435815)) (node (lf 118211393151171) (lf 810743596478529582) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071983720075411622) (lf 1044959917515800588) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178801) (lf 7231862348601457147924) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253509) (lf 3309929) (lf 7969840201240773361690) (lf 1253509)) (node (lf 62125695672361) (lf 1144040757645852679) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967751) (lf 963869282344288308) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 1022424878693253158) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 688133) (lf 990895283120865316) (lf 1204243)) (node (lf 104465954029718) (lf 123158993305676) (lf 104465954029718) (lf 104465954029718)) (node (lf 12544308434414017740820) (lf 1144026463994544204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 82472767504396) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403070090) (lf 1080959575597105159) (lf 14899707964) (lf 10403070090)) (node (lf 2089151) (lf 1135002771930857516) (lf 2089151) (lf 2089151)) (node (lf 140202833862863) (lf 9298239994716249522262) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555359906676926) (lf 7674638246268285353998) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7046897705) (lf 113255335444487) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 9150503890549486485550) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 1022413882368851988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 101165002326036) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 8560262109091584475156) (lf 1138821)) (node (lf 11745452171) (lf 131950321729620) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 1144009971320176686) (lf 13893214411) (lf 13893214411)) (node (lf 1007727) (lf 1044959918186889238) (lf 1007727) (lf 1007727))) (node (node (lf 13624270987) (lf 3539315) (lf 999889287967440928) (lf 13624270987)) (node (lf 12148170899) (lf 17046683692) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 9372062981116543303732) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 124809335242812) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840614172431630340) (lf 16107233392) (lf 104464745218086) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 15435874388) (lf 16711622825) (lf 16711622825)) (node (lf 972895731106496662) (lf 1144027563506171982) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466164280) (lf 990882087370522636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297089471455625232) (lf 98964972798004) (lf 114362497499206) (lf 1297089471455625232)) (node (lf 104465954111648) (lf 113255335444524) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890896033) (lf 1080990361923141732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277077) (lf 114358739402766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3178841) (lf 999906879482658838) (lf 172037)) (node (lf 1433647) (lf 123154228576346) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 7896044232040197341236) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859787) (lf 1044959918455324698) (lf 1859787) (lf 1859787))) (node (node (lf 113811198697611) (lf 3539325) (lf 990896382364074016) (lf 113811198697611)) (node (lf 93091568025198314593337364) (lf 112162266251316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595473) (lf 102261292957754) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085497268139327664) (lf 1044959922079203408) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 112155286667269) (lf 8560172052492199690288) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 16107044954) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297584074776) (lf 9372081009808703979598) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 104463000387596) (lf 1007707) (lf 1007707))) (node (node (lf 29140078370853) (lf 1008908577555300357) (lf 1818844) (lf 29140078370853)) (node (lf 109964384813188) (lf 1080987063388209196) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076771388835266596) (lf 1022401787203895308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 999883789603913748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204807) (lf 3490145) (lf 6936714446720102334490) (lf 204807)) (node (lf 131403519221903) (lf 131950455947364) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 8265069185507607035956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 1022408385884373028) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 12080021509) (lf 127554087092256) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 12482986042) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 1080966172667314234) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 5903624713299868942348) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 139646903238700) (lf 118759604551736) (lf 14563877013)) (node (lf 16980091067) (lf 136354877866086) (lf 16980091067) (lf 16980091067)) (node (lf 1558312547387064346) (lf 1117024657037197396) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1139548160517701820) (lf 990876589946519566) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15503581351) (lf 112159112249420) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 9371756733043346669614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 1022405085873045518) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 8560027921910960783380) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384593) (lf 3441003) (lf 103364428267546) (lf 1384593)) (node (lf 11879702697) (lf 1144050653720461432) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 98962758123572) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194343) (lf 1044959919260631078) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 14362386518) (lf 104464611000356) (lf 1812127763)) (node (lf 66524279119897) (lf 138552156323916) (lf 66524279119897) (lf 66524279119897)) (node (lf 12618104419557713788998) (lf 112156897656908) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564533) (lf 7674539165976971395084) (lf 7852564533) (lf 7852564533))) (node (node (lf 102264984453258) (lf 1144009971790233646) (lf 127556100358206) (lf 102264984453258)) (node (lf 140200551866543) (lf 98961684070444) (lf 140200551866543) (lf 140200551866543)) (node (lf 139653010940110) (lf 123152013983834) (lf 139653010940110) (lf 139653010940110)) (node (lf 3449251) (lf 7305739393590442262542) (lf 3449251) (lf 3449251))) (node (node (lf 15637749927) (lf 1080977169192976462) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 8486430111093989425198) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 1022425976996937748) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162431) (lf 8560136008302017871892) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 14765162516) (lf 1138823)) (node (lf 26941055131685) (lf 136347495596039) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 1080959575597547566) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1022407285701640218) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3424633) (lf 7674638256163890004000) (lf 1155085)) (node (lf 12550824099) (lf 113261375242286) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192721) (lf 8265060181606887161914) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 15235252284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 810731505810817156) (lf 16912449543) (lf 114360350015526) (lf 810731505810817156)) (node (lf 33539064487963) (lf 17046683732) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332287348821) (lf 9150548944137946316878) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496542763149099064) (lf 999895883695128588) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2617548835) (lf 1080962875541815348) (lf 14899789894) (lf 2617548835)) (node (lf 13356277955) (lf 6040485932) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 1144050653250650212) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227927) (lf 14899331086) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3293529) (lf 990910675344359446) (lf 1220741)) (node (lf 34637904994343) (lf 126452763508826) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 8855274923874838855732) (lf 121509793849485) (lf 121509793849485)) (node (lf 1663147) (lf 1022407286104293408) (lf 1663147) (lf 1663147))) (node (node (lf 927837190414786694) (lf 3441023) (lf 7969876233336327274528) (lf 927837190414786694)) (node (lf 103916265447589) (lf 12080332852) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 8265105217603160948794) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 15235481688) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 8926167084) (lf 114361021104176) (lf 2214797333)) (node (lf 1548349) (lf 15033204832) (lf 1548349) (lf 1548349)) (node (lf 123709622509721) (lf 131948912263252) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 108861046964236) (lf 2056379) (lf 2056379))) (node (node (lf 810740302977712260) (lf 102263507681338) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630151028807) (lf 1080990361923141676) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 1022418279878557708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 6936696429023057936404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3424613) (lf 7969786158045244817434) (lf 598041)) (node (lf 8781442908838841073806) (lf 138547391594596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139655) (lf 963869282075836468) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168844) (lf 1022421580024102948) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 14026940559) (lf 12482723845) (lf 990888686051000356) (lf 14026940559)) (node (lf 12416508055) (lf 131953878499386) (lf 12416508055) (lf 12416508055)) (node (lf 14430134419) (lf 9372026955618059157562) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 6936642381429482881036) (lf 1859763) (lf 1859763))) (node (node (lf 7969822190145161576596) (lf 837765192095219717) (lf 127555697705016) (lf 7969822190145161576596)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 1144050653250650196) (lf 138553499295948) (lf 138553499295948)) (node (lf 14093884496544902529086) (lf 87970459942926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288670247) (lf 1035940073407561804) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 837765194242801710) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 1022431474152505358) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506485) (lf 6936768486617095995412) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646761) (lf 3285391) (lf 990900780007997466) (lf 1646761)) (node (lf 132503030849681) (lf 12482723884) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781650092566125297862) (lf 1008905279289163828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 15235153968) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 737287) (lf 114360215797796) (lf 14161191059)) (node (lf 1405189058262794264) (lf 13825163342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12618104419007622332438) (lf 1144026463994593356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 8559982881516640485388) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111373) (lf 918833288956182580) (lf 990906280384790596) (lf 1812111373)) (node (lf 12819341473) (lf 1144013269854748716) (lf 12819341473) (lf 12819341473)) (node (lf 53332287299617) (lf 136347495727194) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 103363622961166) (lf 3211529) (lf 3211529))) (node (node (lf 12416589993) (lf 1144027563506122759) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 9371873826633658515502) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803241) (lf 120956211978260) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 990896381558767636) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 8560172037099036901396) (lf 155655)) (node (lf 3959791659) (lf 8926216276) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 963865984480493614) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 9932922900) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812062219) (lf 3482023) (lf 118757591285786) (lf 1812062219)) (node (lf 3959857203) (lf 737324) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 1116991671688265780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1022435875017654328) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 15435874309) (lf 14899511332) (lf 14161240211)) (node (lf 1515673) (lf 136353267253326) (lf 1515673) (lf 1515673)) (node (lf 119311441649815) (lf 8855473095452583051340) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 7969714092754625363980) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093911053) (lf 963869285229969460) (lf 8560262135479863541828) (lf 4093911053)) (node (lf 12685090977) (lf 1116994970222805036) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212113) (lf 1144046255204073562) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195149) (lf 8560172033800502018062) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3473749) (lf 999887088273063958) (lf 1335435)) (node (lf 33538393350157) (lf 117656804687958) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 9371981913024715604014) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 1022425977399590938) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 3219847) (lf 990893083829141536) (lf 918813498284261508)) (node (lf 33538661834789) (lf 11677761582) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858317001) (lf 8265069188806141919290) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057660081) (lf 1044942873944719428) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777027746147745798) (lf 17046757502) (lf 101166881374256) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 131955757547606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287332377) (lf 8855446074954330406990) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905574121688) (lf 101164465455116) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11208532131) (lf 1144013270325116980) (lf 14765654096) (lf 11208532131)) (node (lf 55531042021443) (lf 117653784674348) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 9372063008604333998182) (lf 1892579) (lf 1892579)) (node (lf 3440925) (lf 82473304375316) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3490139) (lf 6936696432321592819738) (lf 319495)) (node (lf 91277957943850287122169894) (lf 136348368306266) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 7896125296833490157620) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 1022425977802244128) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 360453) (lf 8560226086891635212320) (lf 3288473615)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855378520966094717072) (lf 102261293006906) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811059) (lf 1859806) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 6711246853) (lf 14899609648) (lf 5973155865)) (node (lf 68723570860077) (lf 139653010145376) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454570696) (lf 126450683117652) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711436586065690684) (lf 1044956069225103372) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 56628003266595) (lf 1144016568389681157) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821735768226848774) (lf 1144050653250650156) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999238) (lf 1022435872064864268) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3522861) (lf 8560009907512451268628) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3408231) (lf 999900282681229338) (lf 1384583)) (node (lf 62125695688749) (lf 1117019160351539302) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920480632667160590) (lf 1116991671688134708) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584210991) (lf 15235055652) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 13825064965) (lf 999900283352317988) (lf 14027071633)) (node (lf 104465954128038) (lf 13690896460) (lf 104465954128038) (lf 104465954128038)) (node (lf 12544308436063486623812) (lf 112156897607756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131109) (lf 999880490532110348) (lf 8121131109) (lf 8121131109))) (node (node (lf 6107389979) (lf 95666437914670) (lf 114361826410556) (lf 6107389979)) (node (lf 12819325103) (lf 810743593928343596) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295948) (lf 1035945568885309526) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511707358) (lf 999890386271125518) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 7046766629) (lf 1117004866700378188) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 9371783754641110941742) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 1022401787740766228) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 7969822183543728963604) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 999913476418306068) (lf 286739)) (node (lf 3959775243) (lf 126452763508820) (lf 3959775243) (lf 3959775243)) (node (lf 5302214667) (lf 9371909855430677545006) (lf 5302214667) (lf 5302214667)) (node (lf 893003) (lf 1022425977131155478) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3424627) (lf 14899429402) (lf 13624254603)) (node (lf 1482931) (lf 16107044908) (lf 1482931) (lf 1482931)) (node (lf 62127843434569) (lf 9371981916323250487348) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 1022425979681292348) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704458261) (lf 16107044869) (lf 101166210285606) (lf 5704458261)) (node (lf 16711622837) (lf 737364) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 9372026965513663807564) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440164409) (lf 6936714439023520940044) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1279055281267048460) (lf 1008905279020367877) (lf 127556503011396) (lf 1279055281267048460)) (node (lf 104466222612656) (lf 112156226453548) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025113761) (lf 1144037459110953056) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260687) (lf 8560181040999756775438) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3408215) (lf 101165136543766) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 1117010363385823237) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386380) (lf 9372080992216517935150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056431) (lf 124809334964250) (lf 2056431) (lf 2056431))) (node (node (lf 9961593089371192508422) (lf 3441021) (lf 999902482107170848) (lf 9961593089371192508422)) (node (lf 31339638464533) (lf 138550143057966) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 9371873833230728282170) (lf 132505178595529) (lf 132505178595529)) (node (lf 8892402629997261095088) (lf 15235334214) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642899) (lf 98965106622508) (lf 103365904662576) (lf 14429642899)) (node (lf 103916399583387) (lf 15033172058) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769369) (lf 9298239990318203011150) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904768684216) (lf 999902480764993548) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 8338730055520019054755) (lf 102260219002885) (lf 1044956074325377112) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 131948912263212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 1022395190134030348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 7674539170375017906196) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3408225) (lf 999887088541499418) (lf 1368199)) (node (lf 105015240155303) (lf 131948912345093) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 8855355988668131672116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 138003474546720) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 11678031918) (lf 1044956070567280672) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 113262180548666) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 8855446063959214129210) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 7674485122781442850828) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 136347495268357) (lf 107764488110136) (lf 14563877015)) (node (lf 8389107765) (lf 16912449636) (lf 8389107765) (lf 8389107765)) (node (lf 9150593986187843141784) (lf 1117019159478976596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703836) (lf 8559955861018387841038) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745419427) (lf 112159112200268) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 8264952088618760306734) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 15234859020) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 7969732111551181389844) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3342697) (lf 990895282449776666) (lf 1384581)) (node (lf 62125695672337) (lf 1144040758250029158) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858267791) (lf 963869283015376948) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 1022425978204897318) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 1089620) (lf 999902482375606308) (lf 1543675923)) (node (lf 104465551376534) (lf 13691027532) (lf 104465551376534) (lf 104465551376534)) (node (lf 12544308436063486509076) (lf 963882476483821644) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566549) (lf 5903651734897633214476) (lf 8389566549) (lf 8389566549))) (node (node (lf 12483518610) (lf 1116988374025961518) (lf 127555966140476) (lf 12483518610)) (node (lf 17114325167) (lf 1144009971319816236) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 9372026971011221946454) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162371) (lf 999895883829346318) (lf 3162371) (lf 3162371))) (node (node (lf 11342766245) (lf 113258623877198) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 9298077843139431333934) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487591464) (lf 1022418280415428628) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473723) (lf 7010609506107596963860) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 118757188632596) (lf 1204357)) (node (lf 12550758563) (lf 131950455947348) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1008901980754280494) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 15234940950) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 3252619) (lf 90170691190816) (lf 11476885643)) (node (lf 1532083) (lf 98967723868206) (lf 1532083) (lf 1532083)) (node (lf 62128917192781) (lf 9372080995515052818484) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 138003474776124) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 99516071190675) (lf 16644104312) (lf 999906880556400678) (lf 99516071190675)) (node (lf 16711622809) (lf 16107044948) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962077846) (lf 963883576666538062) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 13872496543863466033208) (lf 999889286625263628) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813465) (lf 98962757812231) (lf 118760544075846) (lf 15100813465)) (node (lf 103366442483872) (lf 1135020364117164076) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709622460577) (lf 1117019159478976612) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326229) (lf 118756785979406) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3211609) (lf 999907978994302998) (lf 303109)) (node (lf 26941189349415) (lf 6711623685) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 837768492777685044) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 10335576090) (lf 1859755) (lf 1859755))) (node (node (lf 783705509597364358) (lf 3359103) (lf 999903581618815008) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 113261777895476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 1080966172667183162) (lf 123709085556937) (lf 123709085556937)) (node (lf 974965) (lf 15235416144) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 112159112134700) (lf 107763951239216) (lf 2214797335)) (node (lf 9224227824150619963546) (lf 16643981402) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297449857048) (lf 117654455763028) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007675) (lf 8560172032700990390284) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 1008908580038639674) (lf 15571058792) (lf 55528894341157)) (node (lf 112163408068740) (lf 1144037459110920236) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892455) (lf 1022405085738827788) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 8559982885914686996500) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335879) (lf 3514795) (lf 999889287564787738) (lf 335879)) (node (lf 96218744414351) (lf 136347495727109) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 8855364995867386429492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 1022413883442593828) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 12080685108) (lf 999890387747520548) (lf 9731956877)) (node (lf 12819308723) (lf 123157785346106) (lf 12819308723) (lf 12819308723)) (node (lf 6107619411) (lf 1116994970223149114) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 139646432804871) (lf 1044956072177893432) (lf 12416458905)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (node (lf 1558312547386998810) (lf 1135039055815114836) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 9335178535360133824700) (lf 6493974567954688507918) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486285992611741450374) (lf 1008918475643289676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 7600896323561772761134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 1022407284896333838) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 90169885884436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646737) (lf 3457387) (lf 990896381961420826) (lf 1646737)) (node (lf 132503030849705) (lf 1144052852743716988) (lf 132503030849705) (lf 132503030849705)) (node (lf 131406606491847) (lf 1080962874132348980) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114734831) (lf 15235072038) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 14362402902) (lf 999906880422182948) (lf 10134659219)) (node (lf 1405154423310975000) (lf 139651667968076) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12617969311018801217558) (lf 1035940071327088716) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 7852433461) (lf 7969687071156861091852) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813717) (lf 837768490630152197) (lf 999907982081310788) (lf 2214813717)) (node (lf 17114325167) (lf 963869282075574316) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621446862) (lf 1080987063388209242) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3514795) (lf 8560117990604973473806) (lf 3514795) (lf 3514795))) (node (node (lf 11879653541) (lf 1080977169327194190) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 8855364992568851546158) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 936830092997951508) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277119) (lf 103364025614356) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 14899380244) (lf 1204359)) (node (lf 26941055131661) (lf 138547391594580) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 1116988373153382446) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 1022413882771505178) (lf 614443) (lf 614443))) (node (node (lf 5167751181) (lf 3449251) (lf 990888685782564896) (lf 5167751181)) (node (lf 12550824083) (lf 11677630510) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 918836585276473402) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 16845865020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 98966046916740) (lf 16912539772) (lf 118758396592166) (lf 98966046916740)) (node (lf 94905178124558541550665770) (lf 14362034262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 113256409284686) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238745) (lf 8560081960708442816524) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2885984291) (lf 1080962874132037639) (lf 127556637229126) (lf 2885984291)) (node (lf 14161584323) (lf 126450682986540) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 1144052852273938532) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277079) (lf 127552879132686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3359067) (lf 118757322850326) (lf 1351813)) (node (lf 26941189316623) (lf 131948912263173) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 9150422829054728552500) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 1022413883174158368) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927837190347636870) (lf 3473791) (lf 999906880153747488) (lf 927837190347636870)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 8855401027962940342330) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 16846094424) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 5637505031) (lf 990910677089189936) (lf 3825410069)) (node (lf 33539064504365) (lf 126458870415456) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043081) (lf 136347495645268) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 999913475881435148) (lf 2072701) (lf 2072701))) (node (node (lf 98967120789636) (lf 1080966174076698682) (lf 98967120789636) (lf 98967120789636)) (node (lf 56630687948871) (lf 1117019159478976556) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022420478901846028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 7674566191972782178324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 990888685379911706) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 139646903238756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523106831) (lf 98962086985780) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1022424878559035428) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 12483338298) (lf 999895885305741348) (lf 10805715085)) (node (lf 12819259559) (lf 136351925076026) (lf 12819259559) (lf 12819259559)) (node (lf 117661905731730) (lf 9372062984415078187066) (lf 117661905731730) (lf 117661905731730)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 837765197128482862) (lf 104466221613116) (lf 1269787)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (node (lf 15034196172) (lf 1144052852273938516) (lf 15034196172) (lf 15034196172)) (node (lf 1720444884832141374) (lf 7305649321597894688782) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3825541159) (lf 1080976068271767557) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 837765194913890350) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 124809469083662) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522869) (lf 990888684977258516) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7379454317793767374980) (lf 3375473) (lf 990906277566218266) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 13690830892) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 8855446060660679245876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 16845766704) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 1106010) (lf 990910676283883556) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 123159127523406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110882003) (lf 1035940071327170636) (lf 122610110882003) (lf 122610110882003)) (node (lf 138555110105268) (lf 84671790792716) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 4093861909) (lf 927840488210939956) (lf 999913479639531588) (lf 4093861909)) (node (lf 12819308721) (lf 918836583665713196) (lf 12819308721) (lf 12819308721)) (node (lf 193520556769360) (lf 139646433263706) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227913) (lf 8560145012202737745934) (lf 3227913) (lf 3227913))) (node (node (lf 15637815465) (lf 117653516222469) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1008901980485746734) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621465800) (lf 124809334915092) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195205) (lf 999903580813508628) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 107762072190996) (lf 155659)) (node (lf 3154468899) (lf 123154228576340) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 8855401021365870575662) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621220008) (lf 15234924564) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 9597722763) (lf 3539313) (lf 122060555894810) (lf 9597722763)) (node (lf 3557187619) (lf 15033172012) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 1144013269855141940) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1044959920468590648) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 15436128358) (lf 127554355527716) (lf 7748434236364146507923)) (node (lf 2039993) (lf 138552290541646) (lf 2039993) (lf 2039993)) (node (lf 122609976631495) (lf 9150621000632472748108) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 990879888347234316) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093812749) (lf 98962086723589) (lf 118760409858116) (lf 4093812749)) (node (lf 12685025441) (lf 1144016568389681196) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212065) (lf 1144050653250650202) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162383) (lf 107761669537806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3490133) (lf 87970996813846) (lf 1597579)) (node (lf 33538124849165) (lf 1035945571099918422) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 9298239972726016966702) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 936833391532834842) (lf 1941707) (lf 1941707))) (node (node (lf 112159649513604) (lf 3375485) (lf 999900283083882528) (lf 112159649513604)) (node (lf 29140480991253) (lf 126455514972206) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573325) (lf 8855364999165921312826) (lf 123709085573325) (lf 123709085573325)) (node (lf 132506789224625) (lf 15235317828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1252047977019793414) (lf 95666437472300) (lf 7231970450385677025328) (lf 1252047977019793414)) (node (lf 105016045559979) (lf 136353804124246) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426865737) (lf 1035941170838798414) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905574121656) (lf 7010609501709550452748) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 11476967587) (lf 918836583665713157) (lf 1044957173300133968) (lf 11476967587)) (node (lf 55531042054213) (lf 117654455762988) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 9372081023002843512934) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 5903651739295679725588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3539291) (lf 7674566195271317061658) (lf 581639)) (node (lf 91277957880799342247591950) (lf 139646903238746) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793800333) (lf 918833286070501428) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 1022431475360464928) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 1089580) (lf 114359947362336) (lf 5435957263)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906966672) (lf 1080966172667232314) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 679987) (lf 2056414) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 8926298156) (lf 127555160834096) (lf 10268893333)) (node (lf 8389107771) (lf 15435874404) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905540248) (lf 136347495727188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 14765096972) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846892702916925472774) (lf 1144016568860000314) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118210990497987) (lf 1144052852273938476) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071984270166999206) (lf 124809334849548) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359023) (lf 87970862596116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646727) (lf 3424615) (lf 101165404979226) (lf 1646727)) (node (lf 62125695688745) (lf 1135033558861054054) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858300559) (lf 1135006070466052148) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735143) (lf 1022413883576811558) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 13825064967) (lf 101166076067876) (lf 14027202705)) (node (lf 104465954128022) (lf 117661435084876) (lf 104465954128022) (lf 104465954128022)) (node (lf 12544182333624451366932) (lf 1080976068271833164) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121131093) (lf 8559955859918876213260) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738707987) (lf 1080959575597105157) (lf 118759872987196) (lf 50031738707987)) (node (lf 17114325179) (lf 95663149137964) (lf 17114325179) (lf 17114325179)) (node (lf 123710025162959) (lf 9298194958719975735382) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204511707326) (lf 8560036925811680657422) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 3825606697) (lf 1144026464464650316) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 918829987535618094) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 1022405086275698708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 990893083023835156) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 114359142055956) (lf 548883)) (node (lf 11745452195) (lf 126450682986503) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 95664223240238) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 1022435872735952918) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3473779) (lf 127553684439066) (lf 10403045515)) (node (lf 12550840499) (lf 16643981356) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 9150666023434607001652) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 1022431477239513148) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 16107217008) (lf 103365233573926) (lf 46732801155093)) (node (lf 136901614280873) (lf 15033172052) (lf 136901614280873) (lf 136901614280873)) (node (lf 999917878962176198) (lf 963883575726997582) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66527500640313) (lf 7231862344203410636812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1279055281669701644) (lf 1008905281503756340) (lf 990906280519008326) (lf 1279055281669701644)) (node (lf 104466222612640) (lf 1035940071326973996) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890961617) (lf 9372026976508780085344) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178773) (lf 108861181181966) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 103364159832086) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 1117010364392734806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124496039062568972) (lf 7527109350565335220276) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 138003474497562) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 8560136014899087638560) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 139649654702126) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353743) (lf 963872580610719802) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 1022435876628267088) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963853893275631750) (lf 102258474057733) (lf 999903582692556848) (lf 963853893275631750)) (node (lf 105015911211163) (lf 819290) (lf 105015911211163) (lf 105015911211163)) (node (lf 103971162662587912732344344) (lf 9372026966613175435342) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 103363488743436) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 102263507550266) (lf 14765719640) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 136347495645228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 1022398488668962828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 7969687075554907602964) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3440993) (lf 8560009910810986151962) (lf 1630343)) (node (lf 97318524477583) (lf 131950321729636) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 9371864822732938641460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 124809469231136) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 11677319175) (lf 14765260832) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 12482936890) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 9371954898024021098554) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 990869992742436876) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 136348368306220) (lf 114361557975096) (lf 10805780629)) (node (lf 8389107757) (lf 17046683748) (lf 8389107757) (lf 8389107757)) (node (lf 1117015867454455960) (lf 1135033558256894036) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054703804) (lf 81373390077966) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005338427555) (lf 963882479369502796) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 8855247898978539700270) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 1022398488803180558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244337) (lf 990882087907393556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646725) (lf 3359083) (lf 999902481704517658) (lf 1646725)) (node (lf 11216124826914795094032) (lf 1135039056419192944) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131406606508239) (lf 9371909858729212428340) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735087) (lf 936839988602601510) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 688135) (lf 103365099356196) (lf 1812111379)) (node (lf 1515577) (lf 131955086458956) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 6789095450437302304780) (lf 8389566517) (lf 8389566517))) (node (node (lf 12483518602) (lf 1116988373152940039) (lf 14765506622) (lf 12483518602)) (node (lf 12819325103) (lf 918833285130780716) (lf 12819325103) (lf 12819325103)) (node (lf 123160269340878) (lf 9298276023513268551766) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195139) (lf 8560081961807954444302) (lf 3195139) (lf 3195139))) (node (node (lf 11879653543) (lf 113258623959118) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 7896134300734210031662) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 1022420479438716948) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 990895282047123476) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 122060555845652) (lf 1335429)) (node (lf 12550758539) (lf 136347495596037) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 9298167915131978907694) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 16845553686) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3375481) (lf 999890387479085088) (lf 13624369291)) (node (lf 1466531) (lf 102266258800686) (lf 1466531) (lf 1466531)) (node (lf 62127843418129) (lf 918836584202731578) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225344864161882050265136) (lf 1044959920737026108) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 16912449541) (lf 8560172046994641551398) (lf 810731505810817156)) (node (lf 1531963) (lf 16643981396) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 8486466157483194499150) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643491687329514818043960) (lf 90169349013516) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813457) (lf 1035926879268028468) (lf 14765572166) (lf 15100813457)) (node (lf 1597507) (lf 1144027563506122796) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 1144040757645852772) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162391) (lf 14765113358) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3227993) (lf 990906277297782806) (lf 565253)) (node (lf 34637904994347) (lf 8926298202) (lf 34637904994347) (lf 34637904994347)) (node (lf 121509793849541) (lf 8264979113515059462196) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056395) (lf 15234973722) (lf 2056395) (lf 2056395))) (node (node (lf 927820697673220230) (lf 3383707) (lf 104464342564896) (lf 927820697673220230)) (node (lf 93091568025198314593222676) (lf 12080283700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353741) (lf 1116994970223018042) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 124809469689944) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 112159246352428) (lf 108863462883376) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 16912449626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622509769) (lf 1144031961552699476) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 107761535320076) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 1008908577555300359) (lf 15571075176) (lf 88253503491431971867082756)) (node (lf 112163609419908) (lf 131948912345132) (lf 112163609419908) (lf 112163609419908)) (node (lf 57731273252903) (lf 1022407284762116108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 84672327663636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598021) (lf 3375461) (lf 8560027925209495666714) (lf 598021)) (node (lf 7010555477762724118670) (lf 136348368306276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 9298086853637220974644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 1022418281489170468) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 12080021511) (lf 91270471270436) (lf 10805715087)) (node (lf 12416606359) (lf 12483067962) (lf 12416606359) (lf 12416606359)) (node (lf 6107586627) (lf 1144016568390025274) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 139647037456428) (lf 14765457464) (lf 14563942553)) (node (lf 16980091061) (lf 139653412798566) (lf 16980091061) (lf 16980091061)) (node (lf 12765696388194831515674) (lf 1144046255204073556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 7674566188674247294990) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 112156897542149) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 837765193840148526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 1022420479036063758) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424565) (lf 999890386673778708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384601) (lf 3506539) (lf 999903581216161818) (lf 1384601)) (node (lf 11879702673) (lf 11677319212) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1116991671688183860) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194319) (lf 846773493613166640) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 737285) (lf 107763145932836) (lf 10403094675)) (node (lf 1405189058262892568) (lf 13825114190) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 12618104419557713788950) (lf 1080976068271882316) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980582645) (lf 990876589812301836) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214813709) (lf 837768495663366196) (lf 108864805060676) (lf 2214813709)) (node (lf 12819341497) (lf 98962086723628) (lf 12819341497) (lf 12819341497)) (node (lf 139652943757518) (lf 126450683117658) (lf 139652943757518) (lf 139652943757518)) (node (lf 3383707) (lf 101164599672846) (lf 3383707) (lf 3383707))) (node (node (lf 12416524453) (lf 1117005966212005966) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 9150512897748741242926) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1022431474555158548) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 7231979442191768993812) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 127553281785876) (lf 1335431)) (node (lf 24741897609229) (lf 139646903238740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1135002771931299886) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 1022418280818081818) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 999895885037305888) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 117659421818926) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 8855355991966666555450) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 936853182742134846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966248267908) (lf 17046683653) (lf 14765309990) (lf 98966248267908)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348809) (lf 1035941170838716494) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641238713) (lf 96766418878476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422855203) (lf 1116991671687872517) (lf 990910679236673616) (lf 3422855203)) (node (lf 14161600707) (lf 131948912214060) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 9298240003512342544486) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293463) (lf 5903633724897170210836) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3391835) (lf 14765178902) (lf 1613957)) (node (lf 34637904994319) (lf 131950321729626) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 9371783757939645825076) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1022418281220735008) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3506559) (lf 107762877497376) (lf 1187857)) (node (lf 134702859493557) (lf 12080414772) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353681) (lf 9150548933142830039098) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 1859804) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 117656670355500) (lf 118759067680816) (lf 5972893717)) (node (lf 4094124085) (lf 131956428636256) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043033) (lf 139646433181780) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065756268) (lf 114358605185036) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 98967322140804) (lf 1116994970222804997) (lf 98967322140804) (lf 98967322140804)) (node (lf 98530627489893313900199942) (lf 1144040757645852716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1022424876948422668) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440941) (lf 7969714097152671875092) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1106053) (lf 3506533) (lf 999895884634652698) (lf 1106053)) (node (lf 8781505959783715618958) (lf 139647037456484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758551622) (lf 98962758074420) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211047) (lf 936838889090973732) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 12483354682) (lf 8560081973902582349860) (lf 11879456909)) (node (lf 12819259543) (lf 138550948364346) (lf 12819259543) (lf 12819259543)) (node (lf 48933972369477) (lf 9372080998813587701818) (lf 48933972369477) (lf 48933972369477)) (node (lf 1126034062429536434) (lf 7674512144379207122956) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6107127827) (lf 918829990421299246) (lf 8560172059089269456956) (lf 6107127827)) (node (lf 174826577149998) (lf 138555109113976) (lf 174826577149998) (lf 174826577149998)) (node (lf 16913268957) (lf 117654455795798) (lf 16913268957) (lf 16913268957)) (node (lf 1720444884832075838) (lf 8560027918612425900046) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 7046766631) (lf 1080976069681348684) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 8855274920576303972398) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1044959917650018318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178809) (lf 8560081965106489327636) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006739467) (lf 3408241) (lf 8560226083593100328986) (lf 1006739467)) (node (lf 16174686353) (lf 13825065004) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 9371954894725486215220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911023) (lf 1022420481854636088) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 819205) (lf 118758262374436) (lf 12013723795)) (node (lf 1515701) (lf 13825245262) (lf 1515701) (lf 1515701)) (node (lf 119311441748119) (lf 1080976068271964236) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 6936696424625011425292) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093861901) (lf 98961684070405) (lf 8560226106682844512324) (lf 4093861901)) (node (lf 12819308705) (lf 102260621656108) (lf 12819308705) (lf 12819308705)) (node (lf 193520556769312) (lf 1117019159478976602) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260681) (lf 104463134605326) (lf 3260681) (lf 3260681))) (node (node (lf 15637881001) (lf 117656670355540) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 1080959575597416494) (lf 14564335817) (lf 14564335817)) (node (lf 1117024664621465768) (lf 122055723606036) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260741) (lf 104463537258516) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p35076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93612681d4a5f34bec97c8728a62720cc3cbc8a30f2d4c462a1807ca61f21a442152f982aa4be2445c8ab11161b2297fd2ff0f351e464528790a61b2dec985c341170d4c260a09240a60f03b40925305897e01f2981c04b009a0bb2980c6f3111b227444686c88f0f228c3c352ff912a1eb297ec3070e51496e38484f324b616e23c2c8a50f094bee0ab92f981c601f297bc04b009a0ba297ac345068224aa979c3070e4d4bc6072807ca5df0d6c1c952ed8d960c1c39385f90e524bb4977853925d54bbe2a38ec10b063b1a976c6cb060e1ca42a192eb8abe3b02974c81f09d114d629a877f80ba1dfc41c52e7a5ce1df241bc4a3106e4b9e44a881a94bf297452f807c908b036c03e476182b201f20b7c70709aa154c42288550fde22fc19086170ec105b60b7802302d94b9613f827d00f94b8e102834506411cfe8de86ed0c1a1cfa970c2ed05ca03f40a5812ea50f0a7414d9286a52b1ce43419294a5bf1fc43fc8846a5bb1ce433d8766905f227441752db81ce01f2906c73502ca483296cc7f90fe121a64428868a5af0f3c2e248b5916a1f9c3adc7310eb61b0418e52d5909a15fa969d1fb114d4b4634a826304b14b3e26a85509027229c45b8812a4bb168c92e52cd8e0a199c3ac52cb81b202da964c21124f54b1e1de85b8a4ff214c93f51cf84221cec1b28353239d4b1632a874ea3ef194c04e91f6a58702741d4842ea58312a423f51ed882611323a8c73b0ea21d4c36891eca57f1dfc02e47e1912a1f8295ec73b06a61d4a41dc83b0fcb21243f252bb89aa13da95cc5c30c051dde3bb87bca56f198492652b5a4aa1d62959c6610eb14ac633c86ae90eb21d430f48a98cea1d923a2c72f0e891dc63b888a8a4ab1ccc45a88b90eee1dc4453883f24aa18343a2526d8e661024327926ca55f1cec108836506694ab6108863ca5574a1c31e524d8e66214c93f883d0eb21ddc35a924ca55322dc41e527f8e6615542a9861524fd1d7e398875ea54f01d403c8198a54b0f3c2ff52978cda1d7a429c72f116a22e43bb8771114e20fc94b47758eea214a8e2c73b238948f602e923d05f94a5e2aa85530c1a1ae439f45498ca24a5c3ac45458a8a01e42a452a38836106401752a18e621cfc94fd263253b1cc438286670eb516f62d185bca537169433e83cf0b954a663768c64a52f498c3a2529586e61d9a949c5a50b520752948c195060a0e3a437c77710de187a3a3c7470c3e229c45b886ea51f1dd4422528d8e624a2c39f91e3914e1ddc41e88b523c54a2e205866d0e621ad435c8759098e1542944c8ab107d475e39d829523ad4a1e20b8415005d4a163ac84c7898e20fa941c02b02d54a062e785baa4ff1afc3ac527d8b4e16a4017527b86c61cec14a8338a4f31c1c3ac480f910a203a93bc5590cb21d4a93ac647091649ce203809d085949c634a926f915222ac43f525fa37221f23e3c64724be1a543e388b710f949b645c8771107e22d43bb88a70e7e1ae42a8526b8cc249a6398875aa16f42dc7ff81811e65499e108825ca4cb099434c5263a48a22d2930c89d10cd497e1018265048921c6438861ea4bb0ef42de525b90d2221441852438ec2490c12252598c3e210c4428874a3e347c43b0525782ca47ca92ac7330aa21ae43a144638c1e187434c823908c5494e26684f2a4a3190c927c72f0e7d1d663988758a49b229c39f524b8aa210b4924c83d116e202a923c83d248b22dc45347c9910a1f22921c7c9110a22f2920c2fb247f017491ec7e30eff21ec3bf523b85321b7c08082e6a4730e6c1e95237809a170412881d485a700f40f681a503750b2616486d105a503e607d80f90dbd48d61478330a4670a34173411780760a3414c8116a46300ec37c811ea45f1634357522d89fa1b7a915c1a5037148a60d58218a44f19f4209863ca44b03dc08b522383ce0bd2910c0f702a2045a283c5070dbd487e1f984690991487602783f700f9486e8698691218d48662d287390dbd028e01c80a29007228c401520f8e72483a90bc4b500f948563bb9213914e1d1a908c72f0fce1fbc3bb8775114e21142a985550d7218343a3520f8d060db43b3520d86461b1c2ab520b836a0d243b9431386260c5403e5209880201f2903c6ed0e621c1c26692070e8e229c3bb87e711120c7430d86c8a40f182c30786c9063a4816446889d0fd5480e07a811c8ee70ea4378809d0b4216cc42d877324031efc40691c90c3a10ba8ffc0710a8d47f6408861f0eea21da8fdc8b70fcd47e68ec857c898f1dc445c44c1898201d426351f7891247d6203842c8fd31cc43f487ef0ee21dd445c88450eb218542aa51c98ca647228f9c73106ba19bc104875f23e3473419051c38b421bcc32691c2a3df044427451ed8c520cc28f5c6590ab947a614782d0a3cf20f426783a90eee207c27251e58f3622543c551e38e6219b420587590d7e15428f0c349036a477e0888fc8a3bb0c3416651db852a1b7a8ecd1b91095475e1b18330a3ab1cdc3a851d38dde19441a58740a3a31cec8e7c2950661473645c91cb91561fa28e4c09d045d471e142831ca38b0a541088330a38706d42d951c18e6220f441f87770ee2229c45c873f0c121d628dfc78711462062438c8ab10e146f639984cf0aa146ee1cd83f1076546e645b88b48bff169433f81d30b9517f62fe807b0bfd) (ReplayFast.packedGroup 6 0xd40db43ad806e0eb21d5c03707550ebe01b83ae813f00c404f412580860492093c043024d048e0218122822700cc08940ab808202aa057c041015d072602281c8838f01140e343c1808e0f021e1c04707850efe02383be878b011c1e2475d8e621d722ddc5a30b752086455882090ab22ac42c47b1916e1ec2415c8b710c5201e45b882a8fff21ec3ff47b990f61ee23e8c87b0fa11e3643d878c8ff321ec40347b7912a1eda3cdc8950f35068e3fc81a28fbb1fe43ee47c58ff21f123d4c7f90f51209e42a88269023215440847a790aa1e9a43ac88510e921b6442888290b7227444d47d7913a1f5a411c89d1045200644e885a8fef1fdc400486b8fee21b240ec7f7103920263fb88089093212443547d390921f4a3ddc8490f751ece42487b28023229400847fd914a1ff23b6c8a30ed91fce45187f28f6b228c3da46c991261b2243bc8910d9121ce44786c88f632224364461f90f2187a3c1c8770c3d1e06439861e83471ec40d1405d8f0601723bdc78100b91de63bd805c8edf1de402e40118ede00428f8c35d0cde1cc40b2820923e14a0632f85a3250120fe45c88ab107e155a94bc731252d0c7639a831c864b1cd4192431f8e6a0c7a191c7350645155639985548aa31ccc2a845538e66154a2abc7330aad16be2d085ae8b6316842d845b38b4216ca905c65324154df6024937ca63f1ce498f52cb80924b2a98ec5a526394d9e2549366a5eb195c97a534f8cae4d3a976c73725d94b1639b92c491531ce4454523783de48da9c8c0df014548e60279238a4ef1cdc93b538f8cda49e291ac73b246948ae0f6922aa44300ec9105225807648929c6c0890145075602681d487ab013c1ea43d9809e0f621e9c04f07a50f4602783d087af013c1eb47698e721da23b3c7390ecd1d9639c87648ed71ce43b541b9807a06e219cc73b0671029e01c80a6835b16a40d643a18b4e0e8208ec03b0239046601d81188173012405c40bd809202f22e5c5a50b95480e01d9202825f012c09740bb809202ea05ac049016902de02480b6814b00e405240a9807202a208dc03b0235047e01d811e8b9316942e445c78b4a171a2e2c5a50b8906fe01e81be837700f40dd41bd807a06f21d8c03f07610ed601f83b4876700fc1d943b7807e0eda198c73b06610cce39d8332866b1cec19a43378e760cda8e9c72f23a51d5639b87548ea71cdc3a9474f8e6e1d3a3a6c7370e99119e0248466a527013494951bb807e46ea9c5c22504423c5a3b6c76d00214e2606983df0941024e05a8091012618f29c3c3d50b4e0e7c36f53858c6a085c10a86df2707136426d802ea70342c48b2857b22cd4dfe33385ba88cf036c233937d812602da9bdc21106de09729a3c5a503a64d1a9bcc64d036a08aa96bc6770b4a17bc96b5113809e14526b3c7050e0e359a7bfcf7f047a444a9b2c12b26c94dde83081771e3d4dd67f5817520cd4dce28893718d9e1ca29b7c59f26231504988536d82ea060477b536b829a052c39453698a7e144a9b3c677082612029b2c53f0a294d8e981802901fa075417653598bf60c243935353a1263f0c15690a6a66f006c00e816aa5eb19dc25486aea42b19dc25986ae895b19dc2fc84ad0d51484e18682c880bf4c5c02f47f18fe21fe499b50d78e5e48523f3d1b910ad017e02f801300d201ac3f382790cf21abc86b830706d24d4a86bc2790cf208441b2825d060e0e4c0cc84af016d1f9e98b92ed12324d6490987e7263e4bd44ac899312ee269432486eb04120d7486b52f592324d6490992f4a6a70d641c652f5860e0d649a947e792324d643f39213a5ea25dc1a589308fcf0d6c9ac93630ca21f9c4ac899312ee080c375836b134a435e33790458e5e41124aec13d24811f9e1ad872f12ba25944dd91c70fce22dc45391d292bb0d6c39790d712ba0a14102831d0fce22dc90950d7836a004c034805f016a0c1c00b803d00da435c87781d506f24cf286bc03d1ec24d4c1bc90d7047a43823bbc7770fcd4d8e46a835b26b21bbc39789271262251c8e3864924294d8636784ff0e514d6602f806d002e01bc00c806b26b14d7e2d088570faa16bc15885cd05de1c9a909c6eb0c921cbc909535d8dd619243a0c72f0e814d6e2d29346a6b30c1c14a836326460b9c94981d50bde19cc354872d0b8a14142a384af07a14d5e3ec87c1910a1f029aac6d10e4d4d4e01d803d26a343bc7fa82ad22914d3e01c803f096e115a9a6c40b23794d2e0bd8e18a69319dc25784828e871cbc3a151c78412471a9a3c5ef26394d1699e81c104c609129a1cfc726833c2c0bd9050a67f19dc25786aea67b17bc99dc6730d554ce60da90e0a48b13542a950458e8222d692288b4902f221440b4eff9de23bfc0bd90449de305d40c08ef0a42b48543f3529f8e5e4a7c3a0533791824a7299ac27906d20c1c1c953338562217642e88850fb14cc642d889d0f7d4c5e37c9316a65f18c43575205a40a1b22996c5670b394c5e01d803d051a4c5a995c1b51cb14ca60ec8e72a64f00fc8c653258cee12bc3545323860e0d8c172532189521aa298fc6750ecd4c7633985c6907b20f445b884b0af94c6e29c872490cf19e413c86aa902b219c44e8814a633221442e5317860e0b3a056c04101591ebe3d781928efb22543be805c89431284973d2e700b94c5642d889d1159)) (q (ReplayFast.packedGroup 6 0x31a2a9cd3830a21508637794208dbb1b74288524387e2490aa9bc85b117554d670182af1cc554ce1d9844c974f19243288ba6aa63009c051537f83ce4dfaa97c4cd111554b61dc84faaa570d3ca94c6510e89549e39d91daaa4b054c08f552382ae151c03a8198aa43498c3a2551f813a063aa8ec29d066d546e28d81112a331334274551781ba02a2a8ac0d70175544e33e81d10b95544633e863caa1f02240b5550d81aa02a2a85c1d3112554263379268aa0f1bec1aa828f0e9e54163148336aa070a54173550183ca4afaa7fc35329f553f63718742a9f70a541b18332a9f30d3ca7bc6ed27a9534614a837129a2534aa7ac6310ecd53ce14a8371066552563259494a9e3102421754ef822213aaa73d2bf29cd53b695487a2a9d731f46c581b5176553a637f875ca9cf20e429854e58dee1c92a71c7070eb953860e982eca9bf193c3a254dd81fa04baa6dc89d03aa00940b554d98d7e18542a854d78ebe1d7430494d58d6a493aa69c3710ecd53463188338a99f1464a1654cd82220632a65c0710231530637a94c0914b19bc45254c986a6531e31491d6a983530463154c58cfa0f3c2e254c3836a1bcc2d754c18de2320aa5fc75d0c2e1b0419254bd8c92493aa5dc341110952e6337875ea96f0d8c17f8351071d52d694b8ca6a9670c1c1c754b18dda1d0aa33c6fb0e9d51961b3835328ca519c3a754af85de0b9aa56c30729571bdc39454a98e022232a53c0e30331529637d83570e9d528e14b81d4a943183c191549f868e4d72a4ec60f0e81526e1468301059552663248651176d525e2678552a92b0ea42d94c55989a122462a549386561b7aa48d2a30c79523e92792630eb95236274948b904222e2a44c53928f5521e2538413288319f4a2054858c321542a41c087005d5206328924e82df05940b7547986ca51e2a05c6ef281551fe3378bf4a8fb147427b547b8df20c3439451c18dde470493f524b8ce2492aa3cc211287951de1a694758dde1d0aa39c6e30dda354aa38c7b1114d51be03d80770a9d51b696f8554a3bb1b8c9dc4cd98df24772648d46d19220cfc66c546d869a0d1c61d46c98fba1b22a35c4130add51a603980770331519e3108766a8cb1b443b3863106612f06a32834d06922f02a32cc91069e2de2a31c0750761518603884caa8bf0a3c166545d865205b2a02c4cd2809516e3c88778a8b31bb49dc92471de1515e1428322a8ab081419054538d0a18f2a28c4cd09c9513e411885b111a13a41518714a89b0fb40f5849fa5ce127aa25c6ff0dc650e2a24c8b9288f1dc492754458c921bac92740bd812202f2a21c08b014550be267942ea8830f3c23d543fa86a15faa1ec351246950ee33d8764a7cf0d949f35439a38215443068615249e498c3ac54378dea2232a17c6ed0e7e47042a888b9285d50d6426884b0ee246e4a19d24f0c121d62a18d1b90aa250be30a8758a85b1734392542b8752192c37884cd09ca209440f9319100e16b427994298b9a0ee42e25427a51e154aa12d2630e81508e0d481baa84304441a684eb0e82507e41388b0a83b0e6c1e853eb8dc61c0c9f5851d237a0ee442093f90b89506e37284d50a3a4e629e5c5592795506633d83f508061712a0bc67b282b172c2e2941383e6181aa08c649251902c610980b104b9503e271901ca81b4a242a8540b869a1d02a04c6ed2771501e1d587f700b9501628e84f2a8071b942d65401812611fa9ffc8910e224ff64158896a7f7100c8ca53f990b6173438853f785de0b2a9ccc3a927314fd604780b4a7e71bdc9ce84030e514fc63b88898a7df101c3a353ed8dca174438952d58e7e4b529f5c4d50a3a46f4279882f10814fa60a8811aa7cf084419853e5836a22da9f1c08f01794f8607c811aa7bf434c864870f21511f4e3bd87d304dd4f762e893238c964c8a9ccd3991de14f6e2ac859aa7b322e49448ef0a48b49148db53d7a48e1d029eac6510e814f4e0f581dd111d1cfe94487710e7d4f4609293cf8f2e1dba9e6c6010e594f2e32c874ca793023c96553c7811e02da9e2c5910e594f0e253841308f509de13b827300f90db61b686830ed54f062d693bf89ca4ef6413885ea77715743a653b98c9e493a9dbd2470e854ec610493b0a76b1b8c9d2c64f274a4ece923924ea7630d1c3a092d306414ebe06d80baa75b19643a753ab8a4615f29d4c0e503314e9e280854c9f9b148c08881b51f994e9626a93a3881215429d0c6810ad61d923a3c72f04120d1c3a3539f83ea06fa9cec6f70e4d4e6e2058550a73313949cbc82310814e5694791bca7271b9c2918710a71310242aa537f8ef61f4c13853638b9a16b29afc1fd0c014c8e1d485aca60f148438852e384120c92970c1fd0c094b3e3408764a58f20bc279525b81b202ea925c20310e911f6317847ca48b456438791b0a4870e6c1ea520d9082154a8e3c51d0e213bc620491bc916f1bcc9af48ab808e4e22231c67108c52296398924291471ccc92540938092024a44ec29926c5226e2d1925a8a931cbc2a4489588124832449d30325c105be39a816e8e7f1cbc39f47c784ca1f1a448c709258d1dce3298772911f168c9bf488983063bc2442c735238d220e0219306849b0134126487b852a4c8a43cc7312489218e39a92e290b31ccc96743218e6a0c822d6c5a10b5916e62d185b8836f) (q (ReplayFast.packedGroup 6 0xfd495c564d9bf215ec6fb564b82b20fd42a756498f3a0492718c1751c61591e72381751c5156be32095aeac8b164c3a65643829e047ab20c31f031658fe3d387ee9aa716946a98d4d9a8e173c6a6563d824a4c4c297563b81ee0472647c5cf191d58e606092beac6f48940318f60ac6b1e1c0554e118b5238426c5c5d10baa362ab19d1fb0fa958c609a81249c1b011c0218e0cac5f1b642d285a70a26144423483d2ac5b3b2475d870f1d1158ae191861d0aad56262d481f903754e5e9cb84e8a783192c1d493c0aacb3a9c2718ebaa70f059426a8552a5ef169c1d9484990921dea95cc5a50b4e14041ea4f8f887a0fe41d84f878db64bda7b0c03b1ec13dde0a8811e9d6f0fe4070843f0995371e6e381811bf938fe07095888f5b1df43d64e3b8db616942d4807702b207541744e1183ee06ea103c6f30b560ac20e2ce3f1c760ab46f341b19d523adc2788e108347081c0e281b1050e068a455c45d11553d8607b808924f93d4603c80770c01378e42392d9063d296620585549437039c26449958cc21bfc934483b87ee2652028c04300a23d423bfc77f0a5d142e17d883b0a610b1e3bd87e524450156310862904b901460228f69008e3e3c02882db1eee015437c8a591f2a142c1fb83f11f3a0b1c7c3450b8df201147b480471f1e142c7c389951f3a0b1e38787ff14363d8427182c71e9d29660a6850513070fd42a54055808a3da416d8f7700a2011c7c792031e9e260c7ca814d0a0a0fd42a591bb0e3a3e1c16980551f39260e9018f4f008a3da416d8f77008e3e3c4c184e31f0e0fc452c4983808a3da44c182ad05a63d8252cc0470a163e3a4cac1f325711ffe38785ab14b1142e1cd83b285c31ffc41c40559ec20ab42d5899480a301147b480471f1e378c028814d0a0a0fd42a5804b05c20b6c39385c3270d01460228f6905c6014416d8f7680a30bbc0288f5b029201147b480471f1e378c6f082e1247604bc029c50b0dbd01460228f69008e3e3c6f18de100a2142cab340519f2a55940228f69008e3e3c028805300aa58ac2e18f9d05b63ddc38782fb0fc21eb63d68192ac5701147b480471f1e378c6f0962b05c60b6c91d812eac5701e4b1583d4aacb01147b480471f1e378c6f0857b1f263e6c1f995652c570e7cab3554789aa551ab14c29b042a0cc2b13d0531e1a05ec7e455bd8dca56f2894cf2d21da088c89451d98a461bfc8ec857eac4b035c9fa56238d4a1a7c31e562186c60e4ab0fc6b107121cb2b0ec31300fa17ec396561b882612a4a20561983ee06fab0bc3530e9d585633985ef0d514b5629192d4ac271954a33c35528cd584644b8714a8731c1c26a9438ac1f50943ac46b3a5ca1ac635986210d61583632b84b70d5122462d18890ac1719d4a695609829204bab03d24723a558169279247273520f641e939aac071c0c2909601a49e4fc438855ff8772121c23d53ff8cc6168c2ea93fe8ed71a043b555fd9056229aafdc3670ed157e61e7850eabef177c38854498c865122afac0890669503e1a991d6a44f1694913518ba316503c8d855f386d64b72af8c5ef25e557be0ea82e4ab7756ec2d753fd8e224ff42dc54c7a98e1d4aaf6c71310b62202af5c429090e1aa2af4d53724d1579e2b5943aabcb14e439455e3a632210aaf0c3890e51577e2d684292bbb204442f55db83f206faaecd39b251e22c43a255d7a48e154aaeac36b0ecd574e17785190e51574639c956cab9f198432284950d255736102831cab971964a5255c98b9a571e1318694ab5f198437f85df2b5e49a28f6c4a723d94fde45e88bb2632216c2d78713035e4fdaadbd5b71179571614791e90596054408c55c3861a1cb2ae0c85510fd552eaa588baab7f177c2d795bb0e2556f62ef85acab77215444c48878f8a221aadcc3470e8956de4368694ab6b0c0491955b38dde0d043a051d9a3b21d62ad8d25f0eb156be92f8692ab5b1bb492755abab4e053409784ff05be5692ad4c5fb00be01f2ad3c0ff0202569638e86de825300a401181292a71568e08080ff0dbd568604380d50145567e33f8258ab3b0534282812eab37138c076811288af18843178450889f115c313844eab33112c21d863cab2f0a6c10a8336ab2b053c08c55938e46180aac8c58f0d5d1e8640487a08907138c1cc83aa88fb11f4241558f8cf61daaac6c57b2361562e07384caab13110c265558781c21322ac2c123001a071aac1c3f707ad5606310862f08a555fe3fb8794a36f1a448db557d8b9e0eb2abdd5250232153c37c80f8aaab190caaa557987c61df2abbc28d05c955d633f81d30b8d55ce37d8754886b10d4222863caae3078c01a8043026e4afa439c86910e555be08186deaadb0a3436f556b81ee0462ab4c2d70dbd559e17086deaacb11a428683d0aac702240525561812a05aaaafc299005d02be03f80aeaa7f54fc3c5555d810e035405b475ba37247ec3ad555b8db60ba2aacd2692aaf473418e5555a4e2493aa88d2a32a21554e0fb81b8aaa304d404280f30f161e6c092554fa57e01743ce8809024a003c1df554d87d615ec06884a0aa97216c38955498de21bcc3728c64aa8f1c0c29084f2aa8b1c54aa1c7b1112d5506360831ca1370314061909a810b02140564f5581a2031c7aa553f8f36048a759c3eb1d6554f6a9d8c930dea356aa9dc6e70dd2) (ReplayFast.packedGroup 6 0x5d86ab7816aaebf133c2ab575d84b24b2c130575b85365cec19c57598c8e08b2babc733099e222abaac6e727fd5d4e89e8fdd09c644c244ac6570cee104c9b3847b2b4246ec228461f8812187c43a92d910862252a06d27909aa503445c55c58df6541cb9d95c4a8db1d9c1ad946d06415d4679790732ccb022405355c5851e571407b91e92aa60b32ae2c28f2b8a06e403b81f72cc95d3e0ff83f70c0d5d360e9957505ca17341778712ab9319fc12c95c90b8d5d2e2b4836cae93083c0e681ac99d333a404e8ba0ae8f098c35857458c921bac2d752178972485aba1d73b2b2d5d062ef973faa9626526acc6e50dd63562b9ec1ff0c0d56de3308641132a177cadb4d3b996a059469d52d18cfe55d40e985cd25a15cbe45386172e5d4d169a2935aae770094014816a864b1cc4337820906ba21d43f68843064a1b1c2ab55edabda1a52afac0a7011657d2b9cd53713295cde1a5820304ca474c9bc97178f8a22caa12d42524d14c1625e9304adcf56cc96994baab9b0a1419e95ccad9f0bbc1c64d538bbe354a285c1450a1556a62fc95a8aa231694a88400187c20002aa6c1432a994e1639d93849147102445156b980e255aa170c3e105c151463769450ad6b4a4cb5a56958dfe5b3ab1ac0f32d7104a60358128a7331bc49cc47c78cca1f1a978c04b25e108c60658230834716840d14ed181b23b42241c3e10905566e09c959aab27100cac953ed8e024fb2adec3f72e2d55de1aa96e6828f051cb4a43b187fa0ec2aa7c6412b7938ee0a68e3aa9330c04abb48918cd22242057c0c1015d07d60fa81b8a137031c84d4f5581a63d529e9c70527a5223e321949891071c1444747cb8266220a126c1ef049909be062826f2c6a1f2a06ac0d52a9d5cd60a7956a80a30104028573387f64bdaa0ec3f1283948e61f89238a45700f4915570385265c0ab98d2d911661d0ab97d1fb06395cb60b28554ae574b7c1915729898e49a2b93c6090c1e5562b92c4430d5d5c8e201854e8ec307ec3b0572183ea06eab8fc1fd0c0d0b8609c839909e20ebc170853085870544161571d87d6034c3b7571b81c202a2b24c3f308d20f5a161c2c32d11553e043955d00071a1405a4001808e13c4aa7800300025922b8cc04302721df2b8bc5c307a55c5606d8471278d5c4e29c8514ae231a1423f570f81be4e32b86c0d927e946fe8df849cae1718c431d8484ae1303842219562a41307f49044095812e025431e570781ce07f43538280ae0b03942655703852200bab80c5010add5bfe33b84132dfb195c31e56fb8c9e102421452f182924bc2b7cc65708264d9cb7bc24b2deb036404956f3880e10a2b78d26f0d315bbe37b93caaddb14549b0850eaa7f0fcc1e9425f810a03cca9f425784be18c412b56eb8b46197c43756e98ad215ac57c56e7a46a1bec314875499b30a3c1a88cd8adcb17bc39656e386d61da2b70c36b263d5b7e45793190b655b7614a83632da15b6e06b93c6adb30bfc91956d78da20b9ab6ac33f063d5b4e06e938ca7ff1c2428e93feada30c1c17356cf8dc6583ab66c0a3089d226e1de85cf11355b2e1de85d111355b26286812ead8f4afc41c8532ad8b5a6c091556f820a55bab61c3e9257d066e0cd81c6ad8300dc1f292bead7f0fd403e56b98062034409a80432d71362e6c58b5088ef11dcaae43c5878a202402e565d81c25972350c6a10c0d59c61569670ad7b1644b5dc1570a9d5ae695f879d02455ade14f8112ad6b0a6436f56b38046028a97fd2ff03255ac61fe83b287ab0fdc1ea56af888e0292b56c1590e465aae201854aad53037405156a787360fc41d856a58ada1daab51c3df077d5a860ff807cad3f04dc0f581232d3b0becb4dc7e50f3d5a6603f80c101595a5ead1812ead2b03d409742d585aa1b7ab49d1e501095a46492892100f95a3e07b966eaaf3011cabc568d802a007403e568b8026006c03e5683ad060462b44c0f902315a1e03880750a9d5a1608d9683a46203e2910c2bd24415a06045808d0c7959fe281967d829a5372b3dc03901ba01f2402c3dd07320efc1d587fd1009094e2b692ce8497092c129863c8463088c04f42298452183c11856798b0e0662b3bc0452ceb1decb39c7e505e904062848101025d59c60f182f4acdf054c08c51ff80ea47fab36c477278d000e3fc92bf00060efa3d6c0cf0f59482607392089da3093c0ea802501710b0e1618f769113222476881791db536f66de818502f236cab2dc4f11c25554606195509cff38ac2bd8e28907b133c41e4def9bde395c73f82af1bd9376e0618dda9c93379c09f8e489aa717546a24d4b826603b40914d0b8b4a352c6a983a91a16341e2e78d069a97177c2e88d050752352a640c5a5190232142ea8c82a653596c9948e62acd7050c09d8df89c43035404380b49b7b38840bb8dbcacd3008c08c42f9a57e1c3c17c566782a6153ab32c1190599598e1fd83b2acbf597c16656618db6597e1738c8f828e03d408c4c8b991e322a6f7d65f1bde0aa46f4565f85560ab472c42f98fc60be2b2ec4430149596e0f281df1ca5397601b80351cb95966b2c818302f23792b2ccdef02ea3882b2bc0c901a2370ab2ac4470769594eb278dbd030237bab27c1832c9d594600d806101490b061608e10ac9f06146d74e679cce39e40ed8e729ccf07a40ef8e66a573)))) (q (q (ReplayFast.packedGroup 6 0xd8ca79588b84c60bbc1c9485d836a530c42e82b4b1132e049058c9ab10f19dc25497ef23761132b19c285040a06d4191963305695d1e04e83a90c9a4c6440787c1264610c4bc885cd090e5d1ac42c1bd1f9306d41a48fc8a56309e4958563fac7e0632c41d6e116896206381987ab0ff05d480a555986ba19bc1049558b0fb02540b4587b8dce133428e87b125d10a862d782a10e25523626786e70a3a523493c5879911a21042a858778bbe168437f87310dce22f445d931910b65f5c44658758c760972c39c12d005d61c632a8752b0df48ac175586d864661ae8fd8856b0d30a3417f82e4afab208cbea58679172472cae65865adea11fac31d2592f316186338840710dd617e0c8839290c70d1443194f6afb7102cbed585d8ece1da4340856ea40b133c08886e7050a059419f88770aae187430c92050645616e13c8256a58f4b1c45d4d259a4a2d0ac2cc65130af19bcb4a5855839a0b92c29c6512d29611e456882309d160362e88882af73168cbdc4d25b01a0d8c6924dfb8ba2530a692d80d1a4a1b9c2af8b2d099e2d1437f8dfab027199c2de4dfb852a1cbca798a87157a53e408888a730260b9c1728c8f05a637ec7f38fcf05421ec2c06c55f15aa05b4596816521155ef61ae95089a4b34945a15607a38a58a40ea54f3852a0d4417f94d3adb20b9464797bc9a4b60341b88d250ed215bc6bac68129a53496c0694f306e24c7cb5286e7308e35d463e8d251766581c9a654f386e20d44b6c943d29e604b4ab05851a7664d32c06c36b3019592e288964b0a2d613e2ef8d88858f079c1634877850a1b9c4208847251e208c3eb92d909d20acc191870d0c3621dac06cb43301a2b52c1dc165292d603698f980d2d4a1b9cc2788a7255260ec596584fa49e61343218cccb09b0d1c3a154298e061474266882f10b613cca1491c6ae630d04b98584b850a51c4ad95849a48e525ac23c643165a493c45392a93075611632088749da307bc768584381ae02dac20c0e3307f07bc140583d911e493ac1dd34d15f9314e6298c48aabf0a5caaf5839a2ce45b4387914898a731f42458c52b06f5c6cbbc86aea5a719543a64863a5a6218ac1ac2b90dbd60ce01e803b05a160c6363831cb05f4f643ae582da41635ca942d2851de160ae4ca87e72f6957ae32583a9081219d432a8ef110864c6440793230b9a57aabd0c3a92f4160a680d91af09c64622c13d08b02ea406ac12c88d25125212bf7c4a92fde5e52152c2a51119608e13192f4b043131c9cd581f8222406ac0ec6612d295cc6b988884a55b19e4956581ba2ce45842718ff4b03301fc060809eb02f0fec2a756f9adf24bd2c0ac7390d064ab2c09cf7720356046867901b03023d1ac07c32d0c7960363858545062e157c596816d163e059428e9082af2b195c2549794b0172bf42b68b1eb0130574a4b5807895260162098450b0030484c0043b787f20edac01c1c12f9560061779232afff1b1c2744eed812a55ba5ddc1871dd92ede5db85d117755eaeb9184032f555ff633d85c4aa871c0caa191c6aff70fec1db57f9a3fa5bca428c86d10a14efe37383a9277e5ed2bfbc0d701254e662679398af371334bcd547d899a51f2bfac82309c95fce2d18669081621d2bf8c12d09b6041aa54c5a329515fbead0847eafdb5a0405357a1914e4aa4bc184cf115a208c457880f2f4253c2bc9d79306455fae0b28556afd3304c0e98d82afcf19f42e255c38b9a570aae4c09b0459073e0e795c8afcb04444d257e38d0a1202bf0c13d09d15f7e28c84e8afbb1b4439553ef8c9e19c49f757db8ce221d2becc1652f315f5e38884df2a9d5f560ba84e8afa71734aba57d1809a013c2e557cf838e1ee43ce44498cbe1122be6c1a503a95f2e32f85d50e0216eabe4c033006e13aabe3c5d50e021c4a3e3c1c10f8d5e7e2d1979e81f303e408e5749852e5d22be2c6f10c8a5df4991468987521bc42d084090c8a4c64407887526461a24214549b8df2526abe1c64d0b595f06aee94f0af7f168c3348874af7b48ac16457bb82ca5ec496f8320af7319a443751c78dce471a84ec6e721395ede30e8322af6b0ea4aa757b383a60b92bd8c1652f055d3eaba974f0bfd58ae95491fb2c55402e213900aa38f1c0c8e357af910e1a62bd6c0792f5701dc30357a99fb65de476d54edaf0653b40c657a78c82177c34955c1ab821a4abd2c7a70f855e8e0b28b38af4305ec275579f8e122232bcec1c105de0b923c0c8010f015e6e28e84e8af33133cbc2578f88125e3abcbc56b0ed551f6381947caf2b104c2294173805605caab7d56f02e55e4e3628874af230274329822caf1f4964bc1578d9fde3cac0c090aaaf17194c43a5789830e42aabc3c1512ad55e1620585568893175434a44398872112431e577b8de20ea4bbd9783899e5e02adfc6412b7d5e062048556aeff5a04052577dab821a52bbdd5e30b655de606f80a8aeef1884317844ca3db19648f657758de219042ef84cf075210242d695e30aad5dce3328694a38b0dbc8e25283804e4a0abb8c02b02395dbeb409390aedb017440e849ca13b1c0c28e8714a0bb42747ee817520b95dae02783cd005d07c60f881d4a35b14748d65769a4b2155abb3c0e127195d962e78da6a80318c431a863b2801567e0e9959eaec717546cb41ad8cfe073c0d695db0b8d) (ReplayFast.packedGroup 6 0x50bcc004375954a0dd45a38b4f0dc26004291884d169260041b482ff287e09e4c00819107160ceca5885db914e46e496643758a46600437085db18320db41ba96e12db2364c0908643249e22b4458882f0eea51f42be8d65091e15b4693484d8e02190c2ea96008bb75b8437098010da20dac17f82e5038257f45268a510e02148c14f983d109a22642bf857d27261c540a080d10bb61774b3a583d8dc21dc4c1e55fd8c865f2cafe924eb0031bec5a644f78dc220bc42d84f730021c52b94c66d0eb1552eb9488789b332ab41328a909aa71bfcaa598a497f7198c3328bfa858f034c1634d4d9aa63532424c5d50b9e366210fc21f085d17b642485ecb23314e4a5659179de2578ca4a543f8dda148c37f943ea767193c35f86b527664e8ac8ac36b30b95a8620096a0b2271984a0648a38ca6027445159118e0e4acaac2c77128894e5e37f875881d34d3408884cf272d028605080e887930f2423e49b38dce190c4d991c68f6f471ca9b92788f371e6c3db9584b21f01fc055590d8dee1d32c85c72109fe1b7ac84d0bf2192138c7e3545b829e4892077c13f01de516a114c2630451641e99183a92f81480604e86532401228620984a90899208628e889911424a244108775292e52740ba857eb20b029cb328217066d640e01180710235514e1089452b20313549cd58ffae8a63f698a9444adf70f9c1f596fab1d7059452c584d8cae63aa6fdc64d1bf54ab639d92acb0171bb4c2656e9add2602abc4c1812f115d6e10a975a8253018c09458fb8e0e62eaa4ac6f12929604e3829812b00f195cc0353238de24c8a6acc6f11ab1530e32694c2a94b1954a5253f78dca4fdaa27c6e9289d59de01a9676b1f317342e885c51b4163de0398606a6671934a6181b5266563d632b86aab1e7479405556f387524ac443384870b9a5bccaee9322b1b3192cc6c58f1867e0d0c5bd51bd95d22cbc9058a84993709e41c6460b899e326c3a0860b0c1a223442091bcb1df195c33a84b724ee1abc1bc8766b1db12dc229844f2b021054b58960cb1d712dc357461b9082211c44692d90c360c8ac74c33d178d639e1319790b1cb1bec9e558e38b4a19ccbb786acaae71964ab94859a5122162c70c6fb06ae4752c6fc047008613e2c6ec4cf099a358a9f8d3f1288963661d498d88eef1ddc8e458db80e2130a9f8c5d127e155ce1ab9572aff3101cbfc58d989125bcac6bc663091e1a4ac6ac65f0d25634e3f58322a7e34fc49c958d196aa17545ad58cf8ad222a2bd3c663091e5e9ac66c67708fd632e2478698b193198434958c7a98a2c82a1ad4350af9524633b9490ac7b04e4b1e56d58922117a24bc1652da9124e24984970efd57de37295f69883125462053d9a7b249a2c10d8213175564e0ff9592b18b159c2cb4b7986860cfc5bc58b7896e62da8fac09d0ca647d2a2dd45b0225630e2ea8890b183195499f578182ca5e02c5fc3cf0a2d4c8633b8657264162f632a8866b17719b493458b38cde62cac5cc33f17a162de32b92b0b16b05fc78558b38cda2fe2c58c6950d265c7438858af896e1ac2c56c4b70b3562ae330866d1605629e54d94c5154d521e2b39486b13f2b34a628ad88e2f216c37385a10e2d5d661048343013a099418e87772eb1622604e8f28a84b5c9ca1258878826621a8f5c3570df652948f591d4b0f7042416447178e2e2232c33c1651659332ec448ccaafaf498ca22579b82220cfc159578b8cee5be2a46c01d29195a8e86b831cac975dac2e5549d8dce5e6aa46c0630235521603882808c334a2426785570c325d5aa38c5a128e25112a33c111202d0e861e583a0a88f088c7a353dd82aa066291ac54f0a253f460b285529bff619c4ca4d258222217265dc5d10c9a2172652c8032d45326e45688a7111a4aa4a4241cf841e073a4dbd1cb0ee2527418e49b3a88e226243bc20930c11c5e37385df2fad0a96b1d811d053a0cca143c355246a18a4a334163880e5e2a0afc6e727b9004643b801106c62b52008c011311a3494a7f963b02ba0a541a9964b313e1bfc3ab8b2d099e1b9c449857105a62af408887330aa637fc7e88ff1054a2102008d64b313e1bfc5968877099e1ccc69286e7136626dc65d851d291a30dc08884e9103e209c95491b9100e22849a688790aa23bc4c5292bb194a058c0af8619081e326c666987b0cb212a433b82870d5200442e687990e2e0bcc091548d965a21dc692828d0df60bfc1ab92c5059a333408486612919592ec4f87571a4a1c2cc53940f29fe0d4c14a9561025a136c17382ed06060c14b2596070ae653141e797230a2562a62ea85b8b14b1bfc959589f90ee3494c4d98a50222629ca32829506a62ed4c4f8d8cb14f21dc56a58a5986e519463f58a38df60bfc1ab965eb14321e42639278b13f0cccb14963b3109626613c92f490ef62645968733313e0dac43b589fb1322cb4399989f10ef21dc37f92051579627e5968165062e1c2cb708b3b25ba05b42fe8b3f0bbe423a43bc165099e31fc19f855302ca133c399811110ed609639987591176609445c589d829e0662c4dc357051a1bec17f965eb133624c692489589522252bc9c343040a191cbc955438dce1334aa158978b4a17f476458958a060b9ac49c28d0df60bfc1ab82cd0596323cc48d22b05d1623e320826529864cc69989378b11b)) (q (ReplayFast.packedGroup 6 0x19941329554ae731bfcb9c575795be0d7455654518a3a5142ba0c6fb166d51461d49409283e5142b9cd7392bed4ff62e893fcace7192cad7c09d320d534ea0682f4a91f4c54a04543186ba56daa06c5e503c65d12116cc9b0b02033c064822c9937034c066822c984359cc3cf4bdb8bbe354a5ebd2a928612f562918010919f1024a0648a585fe0e3a18cd31926450b1e18c82c70df6623456f4855afae4b3241dc6732c190c6e566947915350c66163831b0632623456c4319b236091c32486ff0dc20c641ad948e86334b3418c88ba8a4f19b43378bd4863734545eb991b0dfe50bc1638247288a229c8dc87590cde62345ed431990b64984c8d82470da26034bce93ec858f646c4678bd700221bfc12386fb06320b1c55683691a2a61a45aa81c10ba2199c2dd886524c2215445d815f314a2bccc5b8b5a858f0c64163991b119e2f5c00886ff048e19249ae9695115e22b445386670cc219b498c91b90eba0d6c42d991b048e1be414f86e130d25b64c9d8c8f0636629c68a8b51160209e4610431b8c92173441d97450e261c442d681e30a4e14a41d284e305ea1f7c40183bf20110c66123991b058e1bfc1ae866f24d222e43b8935d0df647c459b42c78df6091cc8d8bd7068e0c6437f829f0dc2245c48d831b058e2d6a18dc3470df6646c1238bd7119e004418c833b0dfe534c556866f041249a445c928919361b1c18d88a515e664cc5839785166d2296c8d86ff0cde49a445e931917ae091c37d815f292a4c8c5488b550442173433988a50b8d326ec8d86ff048e168437d86e12eae2cda18cc33b06b60d7418c8aad30ee2d6c17f8c9a858f2eacadb97412b5e149c29482c6b277646c28e84cd09ed61dec3b98a497af2a04c8d8c05048e192437f86e1069e583c337991b180a091c324988d0dfe1b84c9d8bd7069e583c3338d1515b164eec8d8c05048e192437f86e1068a4d74b0788a70cce46e43ae835b30d22a740e98b12980b1bec58c4bab8dfe6294a9b95f6921355d460548cfb2361bfc37d890917561d64602860915be233c5674bab848e1bec45d88b9117e1dc43ba993b326e2eaa602c90932361bfc37d92cd0eb218243378c05327a233e46795acb14f629c54f593d95be51e4556593ba88a2c62a4fc66f0eb130165898d6515392426c8d86ff121222ec45c88bf0ee21dd4123949f1757216cc8d82470df60a7c3708b19122e246c29193930e2a178c2f28c049213646c37f86fb259a1d64337890916aa34545564909b2361bfc3ac86092b72233ec8d86ff0eb219bc14f86e1115a22c442d8775121234544658a9d119e2eaa484c8b10eea22b442d92cd0dfe2c4c48289091757148c9c98bab0e2964e60b2927ea4c7498c3af59378c9256b2a8cc51b2a3164c6a7c9931115d64d61ae875eb26762dc25b86570d9a1b2c33b96ff25ea09fca0091bb2ede601a10fc61d043d64c61a79746b25f080c4385513879e62fca209513025a4a8aaa0c75f0eba185caa0592d87525fe2c95c2092fb564a69eb934cb24f180c3585925899e0ea4275588987526222214c409099e192c1d487310b42645c77893991086210498c880f10ea208c991842f0852199c27581e507da033409f85ecaf830ea4be09494914b070445254d38da20bfc1b494d2b237646c37c8b34b247173c5a9591f8e0e50bac8dc6f93236647c37c9921b11a2b72afcc67d0df21b3c2b395f9079e14dca0a591fb23e091ca2288a7255260eac8fc6f9162d6476330875eb2371bec5af58d58b9e45fac24d445048d60f6c2495acb003173cc6a53eb8e5e1684bed88af2889365e1408392848f1be45a5824716212eae0f585230afa0fb460242479b2e2eac45391b9048e1bfc337926906ba623456b4d97b2362a925d5d801048e1bfca1794f9175535961b791c5057e334268ac2ff174f0da46684247969e091ca1d8b4f1b2e00442b482470cf660043708ba71abe50a44568d64974f365c0088b4f0ad615a4123867b30021b8426793eb1a2a2e9cb0253eb8dc24faca14860d302722b49274d979b2e2cbabaac6432b59365e267852330021b8496a8d97115a229c41194f3a55213a40ba94969b2f60045a795ad0c865b845a44d65a9022eaa693d783248e5022668c6d12f653296351863c916b19bc104835d068e22d4c054c21895e1ac260cc047008a604a0e1c66b0e02168c267872f0c861754afe884d249e55544d98045038614a445788ad046a21a443697db10ea208c42d85b90d26103cbe48ca531610dd6019803709d9091e123836329e6091e1238375300230646cb8cd10dfe19bc1ae983d24d1306e17f839298332b5c60c8247169d30661ba980106ba60f494e4247abaa18c4b718763287a091c008867527426004370986903822d24321924f2bfa229c56c8d271aee4aa4bec4c058afe15f40a080d12ce9091e60285233002091cc0585bd91621dd42bf424786ea301460c8c1b0cd61c04104852330020a7c370836b30d25b840e08a51149a223cad688af115a1f24434885b0b7a16ec38a83e30bba050417a87e3257e030c067824698375b846c94c198a466004370884d168d301629198010dc22d1c4268ad706ce4c7c5a44bf186a20cca1bac37500223594c8d8c1918424e845f8836b2dc21da460d85692eaa3012c8dd20f1aca2d3ac1ec8b90ee2602a6b2cb2f0dfe) (q (ReplayFast.packedGroup 6 0x646c0cf82bf00221da42b492dd241e4c7cbcb86e124962fbc68c81c31a2d0b1e002991b033e0afc00887690ad21bec59442bf858e1bec59b82473236067cc9b88b10eea001416382bf09f2148c2be848f2dc22cca27ccb1d2d4a2bea27bc3a70bc616b2163c00506d6067cc8d82c7269a4aa442593ab091e1b84123924b000a1bec206d6e116b50b1e206819f3236091c37082c70a46133c411944525aa53cc45342c78df62c1c00286fb058d10360cf8005048e1bec42088ad269a64dc58382c7ad4a2ca20cfc0052dc22c540cf82c7180a646c12385df0c920014370960309ee103458544f7980a646c0cf82470bbe1924a2288af10da635c57b440d8ada0db21e2c6c70aa5067e0cf8b0e858f1b84123991b180a2a74bce8a80857f0dac002419f800a483c54e800527422bdc1238c050c9262342d086e1159e067c58641b78e060ef433493fc833f19c42058746800b001427c419d8e064c1a085c73510ed001616386fb16c6091ca2284f7058e2d74c8d80050d821afc2dd8d09048e192408586e1115e4c642d683a72e8a00d4456885b238e208c27b82c70df2067432e86630a5206dc0088bd51b1e1c6c206833b057e50343d98b57033e0f3ca6285cb03e6181c25284032346465424d83c48f67198c30b82470c920b1c3708bfb1a5635946688cad06b65a8a0dbc663058e067c584948716ad067e1638b2a833b646c457886d0216091c324819f0d2a1a4c06993192e8a078400286bf0dc216b41d38035115a216c45388230e5e0b1c2d0829f0a52248c3bd87b3033a21bc20582c7167106760f0821b033a06da0cfd91b000a1afc2dd810b115a216c8e38823115e21b498c84f7058e091c14f86e10a52067c5358a3113f61034afc8bd4833f192434a869301a65d140f085ad074e00d441d877d10361274291819f0e3514a629497e10e35103616386f9008e29ac51889fb079e531433e93fb2829067e32486950d26034cba281e11a2a16b2002c5bb1a12091c324810b0dc222bc98c85ad074a0e9cba28035323622b442d91c710da229c41d872f058e168414f87110e264e4c5ea852909be5034a38819f181a29b4aaa869301a60014206849d184a206c518877c800b1924349940d000a3456b6087e329a5309624e8c251036521c535877c881b1c44294872f12461a4c069803531621dec3b687b3081a06dc10d886e984b12744fd92e6981b13dc6b64a6d89ee22bc98c824702161b842dd991b115a216c3888bd50a323424ba281af238e35b433284f7058e29b46b48d15181929b633286630cba0b1c58482c70d9e57e42098567094e29b45348c2508f612042889749079602ccc394d6d858e2d722ddc4f7058e16ec32f8b5c8b771b84123991b115a216c08588af2632192438085ad0e2214a41d3886d09ee0b1c2dd869316b916eec8d8701021622bc43485bb115a216c370824726324fb4a069745058e0a7cb3b80d32aaa2d72684c2470c92042c37088af263216b41d39745115a216c4368869107613dc163991b053e3434beb8d090e02197c94093ed0e221a5434981d90a52034cb3b4c298e024fc227bc4f71852042c1638247288a22bc98c932315e930a66b6863b0cae042c12386fb0dc230a49f584b709ee36141d1844d1a5e11429f5c573263b157c8d94c299ada18ec318931d0952195c36686cb18521abc8dd9864a63b195c37d9887316e157a925c64930a135b616386cd0d965bfc584824709ee0b1c6b686d11672511420588a725525d7c0ae83372fb22b826c7cbd500221924ad688af115a4c64411885b2e8a4e4c38d81af0d7e0bbcc3d84e89b0b1924c7e85ac9adb1bec1638d6d16c5360e1a8816c9adb0cec36686cb2dfe0b1c123935d114e4aa459c934d161134be318865701164e44b924c298d9a1b2cb7f980725ea022c9c8483ba91e4c8a085d91b048e177c163883b0dc213dc0858d0d1aae30a46c2483b848e042c370991b058e13dc41d8d2f2fae30a458d4d2f8ba234246a88c298c925e84a04483b848e646c2e882c71b06042c12384f7323617442e682c70b421b8498e97d709f2623466497e910764fbc691483b8b9a5314a288d6289f30b1c58d410b848e13dc324872f323617442ef85cd058e168408584f916a2355c6c28d8f326e22bc45688a7105e4aa49a6924b1a5e63e4a6283b92a8e35b227cc24709ee1924c8d85d10b9a0b1c27c8d831aa256b445392a9269a4c8469544f9858e2ce42e686730b8a46ec12384f70c920b1c3658b1b2b5a229c954934d09f22c22085c5cd280a20ecc8d82470bbe0b1c5e182c73236091c2ef85cd280a55d4614820302154ec6205986282170b1cc8d82470bbe17346ab95751852361427b864902164fac9d88d6ca49719f433f8d2f1852102c9258bc2b0ef44d42d590e0ab0b5a040515405848e646c2e882c716ad4ec6a628d2e9e031c0ca0244f98cae12a4c71980689ef1bec1638b6282c33c040c18edc82170584c8d82c7048e0a7cc4684cd0e061474a2288af115a4c64411882f10b652748e3909d2bee04f408585cd19b6534c33987df0b8a1e5c1dc812309f10586c8d82472b0a427414f86490e5e1334381851d0dc25114a3888af115a0a2c1449319104620bc272949d2f92637c1d2813d29a61f7c3b6816127620d6c27b5585848e561444c57d7858e57cc57a579d8bbe) (ReplayFast.packedGroup 6 0x3a8e36d837926ae0b92735cbb91ca6562436d86cd1d460b3cb3083791cd65e82751cbb91f0e3234ac4862b0c6a1b6c4d2835906c649ec17382e501fa49f4047935704ba2f4c94981f31d454d5e2d285a926ad531e13c94c6a6af09f413c81d4a6570da413c83929773394c36d86cd05962ee4126932b30922dea995c6db2b122ee413c827d25260b941ad863523ae394c99586cd1ca61b6c1658c95187e0d1474d4bb98c6a475c3668e530db60b2c1c5835b06d22ee4564932ba656337cbeb9812a657474c1a588a71cb247ec0da95cd19ad2ee65dc8bc716f62db45c386492dcd39ae64797629ca7562431586230b525b2c37c86aa991b1b342e692f31919367672985ab1cd532362e695890c56188c3558c8d1b3629749ab85cd1b3a5622646d3570b9a56242d297852b5a32346d28d9dafc658b2646d3572b5a36742e895890db616942d486cd04fa09e40dc92932eca0b941b1837919ba0b2c1a2932b19195f8e126814d1f0e18ac31192e507fe1aa2bd0c62b0c461aaabc2ca690ba229cabb2cbc50ba22efab93d1d32b662e1a9abd3572b5b173431195890c561aaa9abc2ef1b3a56242d282632e4e0bfc1c18c8d2b5a4d5c5dc834b1d354d5ebb285d115b24d5c5df5765978a33749abc34b26ad35466a885d11ab55c9e2e697a09b3b1b342e68d9d0b4a369c2e892f31b55093636d85a50b520b9c126955aab131b345ae95890b9a4bccb935677aeca3672ac4cec92fc60a7cbc28b5d0db65d8cac4967705ca0da4bf49849a40637bac22d7d7178e604e19e8e58afd30cec5578b4f2bb22a4ab3bd7852ced5f8ebf18ac92f0a5d8c36d85a90d9a1be464782ceafc71b349799896afc3099461657d79b3a06d45e357af819e4902bd0c6cd25e55e165ae83072e4e625abb1c6db05ce556c1b49744aea3399473d82231b995d267328e89055a381aba2c1f325255d062d2972f80ea01cc30057278b4a5c9c2ef85cf1b495c9e2d297631b355c963488e7aad9716a40fa5357850a1bcc10281b526f24d5c15856bf8e52100c9af56a383de0e4ab3bc5a50d9a17f40f987292c7f100c3004ea39bbe3a8c11f8e78ac235a1c1ff84c89a87350c5a055f986e23452aecc203311d56b618183070c4618d431591d707061aac3579557880220c2aa3cc930222356a646cc93190e174464654e58a725392a8ecc9502223572a79c6290c621aaaa69cd571ab6177c6a454c78cf24dea6a1c0111a853d3e7ff8fe1047e3d3a9d8c5a30cd24ec2422c3ff1089296652c93eca20b44148a282231e9152f6321928ca94300445a05495a19e46bc2bd91a4a91f04440da8fd4a1f744ec87d82231e7d521e6e68e0703023942a12d4251e8d425601d8039007a3f5478b8181212951c60358069007600f403789a514be478450f4a078022281a9e7c3e9279d511e01c803d2206511c8a154578dfe1b9c5ea8bd72c215156aaf86dea86f1354a2554298bf217ec03e5425a19e06040bb901b2ad6422aa06c6cf25a94b4e262858f25a5502eb9488b925124d32a02c3bd232d4ff6253847c909b1b8c42653fba352466c22e8f9aa7e31a042098484a58319dc027804908264b029f7cf3f210205ec80753ed8cda4e5a9d5c67b2fa14e562f785c4a7271944c97530f80560f42983c09d25cf044477452d58096013c28b477d93ea27cc017410d821a1df295dc24b012549762789040a1af013cb5f4bf1851e2fc224bc285092d41161a1945487834c3c1e04d8f8e66576436197da9b03104c253847e9adb0d14102835d1ad319bc40d4d658fde18349ca4d2ba942502a690c3572ea1347e0fd82809a2f0d4ca634d158ad21da252cc8b925122962684c61724d1309626a9784981b104cbf14c058c8a199413297af2f212fbe142811114db58fc1914a3184c6095a1e0c709078127ee267943690ef0cfc0b2945690771684c224431a1ae0c8a215c4310c1a10aa418c5a50c052086a0493152929206e822881b0d76555a40dd2690d6a41123d9c36b31451e8632187408e8f0d1432882050fde22c40b287410d760c8a37dc651068a1d0237cc1f90371178e14d8215067116ee377834929f2044445687d7056d13e695491b90aaa154c30a86bf24d113deb9d81bc878319a492e43a583e60baa15fc6f502220ad2123c11d2c7654720e1c089005d06de1b4825904ee04ac18282ea833f5c9ca12972f0e8103c6002803d00760b3a002c6e1048e646c0e1819f0e06133428e81b70e660014324944528e222bc45688a72632208c417885b255213dc27284e90e2a1c449a683a501e204f42e884f325760f043d08122800b646c0e187030dc2067c28e80050e2206dc41082bf00210016c8d8005048e1bec2ef840c836f06dcc8d819f0386001433d84f9285222b227cd8492e8106de59881b73236067c00882470df630a459b42c786d65b620dbc1b7000a1bec16384f92742348227cd91b03861c0c370819f0a3a091c2e8871111321dc4a5e42c7a742347a0dbc2473236067c0e1851d058e1b840db8649000a2cc4c09867b28510b1e37082473236067c0e1851d036e001437d95f31b010afe00293a1033e070c266991b0e06147412386fb2dc20dacc3496d92be61d9c0e081210cba4aec4188869057e5b2c5aa42bf9a5a5f2c69441c3800a0dac002991b033e0afc00887690ad22c7412382c7000a))))) (q (q (q (ReplayFast.packedGroup 6 0xed442485eb076a1cac0f2853503ae07a4516805905b621aa516c5a903723952435c5a50b52075411995ad10d637a46db8e0b1baa643c8f28d4a90d716a40dc484983ae16a40dc93288e5717ac1da81d70a6a3afc2d48e0303720164beb8ea72652376c731823303c20b6c73c8e132b5a352c6ef879d02ea1e34719990f28c6372a2f5c3b50a6a3a9c75f97d70b4e59540a8956b0e560b040f28db702ee386a1dac5351d4e3afc7c78eb32fae169c2f58eaf076a59540a88dc52ad638acb1a8c8f1c1d0ed62f58ea71d7e169c6fc83b5088e623c6e245eb8bd63a9c2d38849076a3a9c75f8f8f2fae15ec22381811b852126beb85eb0af614d47538ebf1f1e169cb26965502a238a40bb8dc28bd73a9c2d398731d4e3afc7c797d710923afc7538f8f1d6614d42f5965b1ab221acbeb814305de35fc6d88a2d1b9a017440e81771b7637ccbc38e249b773e3c6dd81512ad638da6ddc4591bee3794251845d0d22373c9e48dea9b63618c7534d7f9d7e3a9c2d3988f2caa37326acc86b2fae050c1778ea71f1e169c97b83b500f2111cb2b8a2d00ba207424e8dc302ee06047144a2d806600d401892931b5d21ae73682db1c19212605f8c8b2cae021cb5745eb8bd61cae4248dca8bd73a9cc318ebe8a6b3a9c75f85a710d617ac29a96551b9514d67538ebf10d617ac366872b2fae3a147c78eb30b4e0ed48dd841f088e37046e28dc31b76011c387857b01a22d042ac8a2d191e36bc019964f0a6928b66e080471b8a1b642898db109e228b4b63486b8b52075c43581eb03ca06e472b486b9d0e079c0f18e792d96398a2f5c5eb10935f5c753818102ee380cbb18e328bd75f5c75385eb030205dc6f697631c3d17ae73f97d70d9a1cac7428ea71d7e3e3c759988f0bd637e497b80792ad605dc71545ebafae03240188ea70e1e05dc0c291bb16823e3c2d392f7076a01e420f85591c5214d40238e0d191e37ca29ac5a500ba14d440e886b0946127434688490bd635fc6d18d5930a1212642485cf0dda64a46bd4e299bee55ac714588f83025f5a73fd7d71d4e3afc7c78e7f03025932b2dd1bb1d4d39febeb8ea71d7e3e3c97b80792ad605dc73f52939b6e0b046dd4e2d9c5a05d46fe4eb99c5a05e47494eab8de62172736c047008a39b2742c14302823a126edc1d725264ca2645c0d11bb5322675c965b1d5532062d28c81191656a42ef8c88b0f703ccb1e5873883e0ed2645c5a519163202137c07f04dd61ae73a8a26af0b1634bc258658b4a1a9c9af58638b4e5952c24d62d16b25c9676497251d696116315837b0ecd604e3948c8d8c56188c2d285fd191a1ababebd7d71d893ac6758845d1d5136163758d84afd30524a6e54638b4e022422394632d5d070e02580fd03855f8e0ab8198afaf3a9c72892f700ea01e4b3c8ebeaf4303740cc5785829e4ea2bb1c0f725ee01e408c57458db25b7e025804f0a25520e0249482ad7f2f943a756458c465912b34d66901455a36221971aace30374051966180465652b22c6cd0e9958de06b81988a5f14bc5ea8532838716a42d38039038556b60f7824f25254d5e09e96709ca7021c9c848678c56188c9ab88672e8a1aaa433ce530c46219c95881f32aad394e13c862b0c6a1b6c31186cd060e4ac41b482e704ba0e4c9b580db1ca659140cc55a98ba2173c5ac55898092013413055658d2a49bc3d0554d8b4a1b34b5f8726aa6b03c44d2530da61a337cc748c949d673acc1f783ed1d5d3ace7598eb89f1f169c7c74e759cea3b229a5c6490dd65b7ca224dbf9b7e37142718dae9ceb39d42db8eac9f0f5a3408c4be5857a3dda5dccec91d4e16ac73241c58d9a56245dc92c51f0e07140ff83072aae54d20e2d58917721b349628f870c461d3431597631d461abc5f29557295a4dacac8934b038a4ea41c9534bab122ee4a528ac897cb56245dc94a50d9a4b147c386db03e60b9456481c5ab122ee436692c506f652947c39763240616a40de81c515262d3c1b4835b2b122ee436692c51f0e173419d85a9294a06f431a940f0c9a3a440da94c317ca37a4430820303024c2e3e2822e9f0f18ac31186ab2aca3a8a748d4c330d65732747c0df1d1b5a2c051495792a6255ca144e698806323272ecf871c2306040bb8de49baf07fcaab4c8d83fa20c25dccbb9191a07fcac486870c5618d431185a5060e0bfc30195572696384403a83f708063974a9a91d726164c3472c8e8f1d223a3402392b10d5e5d141c48e691c820764aa6845908ba02ec6eb55358c56188c1c186aea6172ee417f8c951c2218d48eb95a8991b2ee46469589261656b417f95652a6a3a5aad6cbb9191a562431a82ff2aca3a5c8eb930ca6172ee4ac4930b2acb18ac31183830d554c2e5dc8c8d0c6a1b6c74b95651c22398c9859637066e4c34beb8c94a61b4c341a58345187d4c2e6468bb91c22398c74b86351b96089c5e38b7b23ae4c2aab2c2ff177154d6708953519294d2e2d281ff07fa180a703d5651c0d49f60f981d49f0f4d2c6f34e6b83de4a4a729cf871cd52ee6ac48bb924fa394aad4d84519bd49f636d935707020b92729cbb91ca6562431586db0c461b3493e837b0d560b2cbb192031bde2b2293ecbb91f0e5624735c6db05ce0b940a4862b0c46169435786ab080203940f995a90c052ee6ac48bb91d4639ac14f962106b1) (ReplayFast.packedGroup 6 0x4444cb50ed822225ea824c3a917b5400e98b80f094cb293c4e1873d01e2017c32b89d894b7195c02f49c3938629944a894791346296c4768f13807600f4a474a6593860d4c9578015002605aa4e1cf131376270c07894ad14ca25dc49888ed00d601bc801920b209226a4b7785469e2723b40788f13262e268c0888951134600ec01e83591f92296a875c8bd21d321b4c644f139e261a1c801c0f10dee0054036806f295a0da497986010bfe56746f24f1381e2299437b88ed20060cec78990e91336293ca6082850c9a4bcc08885cd10b943a6078806b00de19e413c8655321a52b482495910a8d412613c80f100d601a41b4830732324122692c6f50c9a3492789c0f100d601a44a594ad06d20c1c33c82791e261954ac8904983320e4a801c0f10dee4124962894b200623b4078803d007e1bdc3a792c50cb2266c4ef833d036a0ea4874504981e2296c37b92c5149d402e002830d0e4d400e078803b007a484a7f2c11113353eee33086949e2703c44a88e798caa64326e2c03b00724c1a5edd1d3262a470a533c6532585299601d803d1cf128de07889210cc2199c51f9347147522360e0935a81e303c45ed89211b8a22bc453931923724b347898a0c81e32f6c4908a3714ca1bfc42a942f01e21734aba8a3a81e3248451b8a650dfe371445391b90eba0d6c456885b115e4c645ed86e310aa1684463873d0e625f0c389871105de137c44682832e9a03c45334bdb9242371445391b9259a29944908dc5114e46e45ed85cd27da22b442d8a0b149227bc8e392a51445371651b88c70ca229943718741067647146e18fba97b755d45244a698cc2190cb074a65929e28dc3288a190dda24841b48a690e8222bc453931923724b34532957503a61734c3489a12986295a534c33b0696370c4d04a37946e253c5348a3717b63c444954bdb9276248437f8731239e250c902893094d3254451bc9191b8a24843988a691416295c37f8f1113262f6c1a989bb240a28da5edcdc514d23c444c989d9238a26ec19e927714ae282c035806f0a9e2f548b34a6992423f94534900b17b6400c93b8dc312f5400e035803d00de153c5ea8dc3200643fa5edc6e5007600f44c094a50592284c1778bdaa01729a40358069007600e401e81b51f920d247868181212243acb3c90ec94d329a41ab8fe500da01bc0da897b20061564c5b86071f1e46d2801c1b513022484035803900de153c5ea8bab133609e47a08223227d29a61a98357002a004c01e9003130229a4805817b02e24162805c03b007a3f52801c3531fca00ec01e9003291e26ba801c3530676400c00a8013007a28140b8816520b1400e14286e512421bfc32687310222481442e85cd0bbe62f451f4fe594321bc478889a1036a3f941a989c10222386c5224fe59e2226841a48a19007600f48ef4dc5923237144764f1386d255d40e985cd30d224eca6189809b8b3c447898dc5131228dc90589429b8b248437f8731002a004c7f28993240a37144dd4fe59de22104411884326321b9c1d4864b02be16b4c9285cd022255d44cb4f1394ae268452286f10752133c7788841104653ba788c3571b853c3e01d8039007e3b8c805900294d301ac01d8039007a00fc0378ed51e1e3c542718f1114d23c4a7ddd1d30e820d144bb4f8f9326177c4cd4f1980864f42782c039007e3d2c8c684272355299e5338949132e3ace0da98fe9d534b2414a92a52a15081e10391c29d4f0f3c3014e878d7e4aca742c66d2c1d39fe51f85df146d39ee0e9935e9cf30d5c9094e718b424c02731c22521b939867df8f0502f6412272ac6430e89394e2c187649243483c4904de39bc6154a719c6ed0c866142715c16511b9271e50f97e514ba269437a806d28e2291c70d8353138d386e1a481652c65384e01d8039007a3b8c1118fce9243254c4908a1f134a01ac034803b007a01b4037948f14bd248698b892099770ea404e8f189243483c490829f05fe386a534c5830a9d24869078a1f14e6248470989c7134a0a144d2833b0dce2974bf289530c9a32ec42e97d314d1384e90789211b86271c7098a1f00765f947fa4e299db63eec0bb8faa9c3f05047f24e1b934a0a34a9a4e138676370c4d2833d12a5383e1de92529c1b089c4954921a52a2482705c6e32c05380e02a92b09bf3168443787bd26f137be37893c09bdb0f4c28b4de98c9606d4bbd4de5aaea074c39182ea9bc3530c19e93309bbf122cc6a4ddb8752470a6ead20b12a5372e14682ff01e11fc63f895cc9b8b05ac9644dc3800a0a34c194dc1809a012431d862f04c136ee06c983e8b8707cc1fb85c30c0136e601880412c7136de06396c09b63549400296889b5b0dac68a421d843a21ba6bfd17d08ba45d2633c33102d931966f78e0718ba316c632943718cd356656b8165165d322e01c85a90b4e520a516c6d90a260fccb1745eb8bd65b2c64580c90bd6030c6d695ad1b7236dc02c9657145a372c2d58d7f1b8216dc2d28b46991717ac6ac8e53191535660618d591bc135fe2368d7e9ab3021c2f58d59259535fe2d285a72a7d35662d485eb03ea28b4238846d0bd656b402c85a51ce239847548ec30b5616dc5a34a2d88026192435c399077d1caebe781228bd7033c73d453587c64afa02ccea72e663a9c2d396b100b10ed6366981280b33a9c75f85a72caa)) (q (ReplayFast.packedGroup 6 0x2334122805f1b96138403480f100da0a0439b80390026005c01e803f00de231c49590e11e3e61dc1139147225a18041a9897d12ee08644bd8659244e241a463c069048a03c40368281054e00ec01e88c7129e43847f082ad060e4492463c8cd048a372c270806901e201b4140803d2671138603480f100da0a0401d8039007a293c4a3899304ca43847f08f1f143a0ab48969125070a060485042a7918e017c270835300da0914037870b0c0e1bfc6e588cd0cde03c4034803d0502268c4de894713260a9c1a490d8854f138402f88cd0cde372c37f806d048a01bc385860706a6231c03480f10502268c4de89930dd2251c01d803f143a3f6c73b82a7224d287601d8039044e0abc76b49bd807200f437286410bbe437caf68f1d22560aa470649a3848a243a463c245121e233413288c689c301b4122806f0e16181c37f8dcb119a00ec01e89a309c209944a3893112561b942ef835d084a5cfc15482ab1fa5268e37f8245119a26f44cd8951867e1092270cdcb048a2334078806900da0a042708947286224c2270c06d048a01bc3858607119a13844dd899306ba37fa270c03d0bbe56dc86f835d036a25da02fc05f09c209140788069007a01b414090e0911b0c1c446405f80be091453789511199138602f824514de2334270895184ca254246ec17b20c1138602f803b007223747f08f1f12a2089c8968dcb13460ab489284e11439237612280f100d201b4140424580be00ec01c88dd048a296c6e589a314ca088c9738a1c94cb296c02f8dcb134600ec01e8fd50222287252dc24511ba233401d8039294a1f2452d82231e5e3ba41a988d5036a0ab44dd8f2506ba0ddc7994a5b91ba09143e494a5119a00f48778353146625dc84a835d06f643ca519c03d21de27de1a9803d00763f54466909506f643cc1ae8111135d1f2601c803d2715091646e824506921f22446c03b007a439c1578fea8f93091419d8dc311a9091602f82451231138601d811107063f82212c2852ab109166e588dd00d600ec01e803f00de09144b892c51d3243bc7fa91610dc20a9c0da89810752138c4bd916724ee153a153c7311326295c50582ad054e1bfc27184e12a890916466866f11ba080c6e58353084a264c4dd835d2b9a0a143f695590f921bfc382824514ae223452444258e62233433788dd0406372c1a98039007a00fc3268a3313ee25f40da8df91e2e109487b497d919a080c337897712fa5e42519c0f1002e004c46e8731119a19bc1018dcb0caa0d4c10c8737146625dc92b89889467193401c803d007e06d46fc90e11cca1014b11845093ef2334101866f12f626a49bc897d86ba1d6c3de48dd80be23744988951002a004c0b594fe91bb2374466897d1b8624ac4a789d5850a1bfc19f955892fb237402f895112e319544a4c6f70e9d237602f88dd12a1241e466835d0cde1d7c45c9289239622144c0897d269a262246ed4a50caa0cec466866f12560d4c498835d04120a1444295590fda1bfc38287c9129e4d144a448cd919a03c402f897106ae370c466c0f112c203c44ac80f1124e03c4789896480bf03c446688dd120e017c46388d52e6e240246ec0f1119a017c32188dd068e206a47cc1112939206e1ae881a91e71c1cb0748218ce64e5240dc2091ad1087e1a2881a80bf23b439e803b007a243c47c805f0cae4c5c10f89d911e6523c4bd421f91f24c5c01f803b060e087c495894710420ea480382ad2299087e47c9317043e37144c9421fa81222bc407873d00be18fc37688210752087cc9849c38dda64a247ccdcb11f21bfc4d089c313ca253c8248a5693871bb401c803f300e27dc52b924b148923e6a1788f892430d74a5d4907807600f4002835123d123ce32b893481e3400c46388f301e2248446a89070e0e1c144e18a331442296c51d49c39386474c45392a911da525c0ae92c91c55241e4e188d513aa241c20f88ed12421cc47878a3f14ca133c8e988ad114e39c49548285137a60249644f0f9386194446a834b11da1bb44908a378cc2583a4eaca3711e6270c47680f1124250bcc8f870528b227544e789db14b70da41839174946f274c51b80f1060e0da44798a33138623b44909409114e46e4966875914761c1c66895e51441250ea2492b291e723cc49089c311da00e401f8a5b1286601c51f991f285e28a438292a516a1250e52d88f31242270c2bc873d11da03c42ad8943323e50bca2c91df0e0a277c96b89da928723cc51f8279288e250a52dc9c30af21cf4034806f14b6156c8bd84c31e1e46928bdca5b138623b44f6945913913c3e47989c311da1bb424489d32496299252dc8f3138623b4376841f14ca19244838a3f30a227ca483c9c30e7a296c07848f3938615e439e8069007200fc037868711e613248be806900de1a1c2bc88f30992270c476975511621dd4321873d007e156c4838f0f092a45ec271857c920f23b44e186ed13a661444e448f39242270c4769755114e46e4c8888af10da190c330890711e617343498495139e4b3495289da91e724844e188ed2eaa229c8dc991111e5477e4e188ed144251644e74907938615e439e8039007e241c8bec55f089d241e49089c311da5d5445391b9322222bc4368643090e63242e688f3938623b449088f911e650bca628705120d45d629c8cd10e5143fe183872c932f) (q (ReplayFast.packedGroup 6 0x263c4d0854f02e22602122c0151b860914153801900d600e4037898f1342153c4c08523030e3d02122c0151b86005401f9161007a43bc153824500da01bc4c985ab2dc2181c8b642a7802a091407880690026005c01e803f00da01bc153889b21de4584b70836b0c0e4b748ae876722da075434085ab221e02e44b282431ef5226e44d8039007a0abc0c38f1691370a9c00a8245007600e401e803f00da01bc8038fd51dd23fd411396e10c0e407c2d58946854f0a9c12247c9802a00e401e8777a25a3c7c11390e0802b0d5c1228015054f0dac12286f700da01bc98f92dd0c024bca00ac01900d601bc2a7824528ca00ec01e8015137626d44d789c112ee3f344984015802a262400a801900d601bc2a78a450032281c01d82a711d90c662ef95d8854f04440b8c523202900561229465007600e400a8013007a05940b882a720b23edc77e82ad0302419c1c29050854f0064035806f0a9e26844c789810a464212122c2a700be0912153c05f054e29cc00c8a5d00d201b403794a52b96181c2658a7113ce177c78242a780be4c5c122c9c712a50906c6c92492699006639b805f01e2004c00c82410dee5bbc48085a1048a1954c8688ed054e07144b989e70f92291c32587330eee4c944fc841d0ce20c6424397f90402080cb1188c08633585418c477792020904b77805f054e279c3258245148e23b403580690b9a641c04e89568633017c07880690026006401f806f017227e41e983191afe3e0a18cc5831de21c9442185cd06310a9e12082450caa643437b931f115219d42c285830d5e0df4394424592020904b7786f700be01a400c806d00de091450f89cd14264e843bb89e9098a28341e986010916173ca729191077a27fa122c90104825bbc02f80f100d201b4153897313ce29c44a9828104ca0912153c90104825bbc37b80f100da01bc9d087770c021c9428c889b054e257c9cc8962913727249cc89ec854f01b403782410dee1ddc30080692dde4e842628901007e19c415389d3147e28ec1d48dde8eef4e8400a801900de19eca1d92dd0ad213741e8921905ba172a153c4cf04822404b7786f700da01bc300872529ca14649cc89df139e226c4ed424180be01ac0348015003201b4037824114be295c3bb82a7319e27645058a2309ba152c28e88c7013a251a463ca0b00be01b4035806900de297c01d8039007e36fc77081111326223600295d08eef090402f806d00d601a40378a5f0eee27643038a4f14ae03c44b28039118e0a044a3888d04ca027452485d51e39231e078806900da0a04a2389468eef0904527806d00d203c44b2803b0ab2639450589930502251c08882651fb909060788069007601b4037824112da1ddc30388c712be1564c72896112b20a0449381111c263f72463c0f10eee25a44b189610bbe190401d803f2eea641c1d4817b20091dde078805f12e6258c37282a712be57ac4b0424180be09045398a450eee0a9c4f28a190de257aa3bbc24116b22864036806f0c0e03c4034803d007e0a044a78265048a27942ac9141226216ac86d4245807200fc65d424180be090412288c70eee287a463d27731ca284c19d89810bbe576449d477784822734120893b0c96519412282410b42080c5098a05135e19941a1861e848b090402f96e1143d090602f8241048a529415389a51baa279a122c05f007600e401f806d00de181c53885df048a1f248028f352fca061c1ab915e848b017c01d95cb0ab25f9480c424181e201a401d803900da01bc12098e5294a181c14082450eee0ea42ef893504ca0d5c7ef8f1d030e44aa122c069048203c403694a5050201bc30398e500d600fc463854b048a39fc4708a20918f03c40348013002e00fc03682530ad202e4a1d81d51296445c899823d1f090916037806b0a9601a4078806d0502091428e8a29139e24fc211c6410bbe56ba122c06d00de181c01f9185230622344a542418dca09141d482412bd62332120c3a90c96107c0788069007600e40098017007e01b40378607118e094c2b480b9098a50ec0ea894b264640147528f351f0a45fc88b88571fca265c21182412dd5252e2ef85d114c1231e036806f0c0e0ea4035803b007e152c4a585df1fca231c514494b87524c9a470c51d23090916035806d00de252c30388e10a9609147c7897b130a15648d648e18ad21d94470862f0c4200e401f855908a90916036806f1296181c01d82451452273c2ef81110ab24062122c06f00d6152c036894b0c0e14741228659007e00e42ac84550c5e5752122c03b13be09142ef901292970a9cc67897b13a6273ca3287330e0648144d448cd940a01ac01d803f00de633c4c4854b14420444463c51d2001187e399861e9183017c355867512a5223600c806f2bce19eca1d85690b0a0f44a0a88858caa1aba3e4c05f13ce0ea450f477794260ea44ef44e1881649649a642a9868606d43bb95cc854f15649a74245a1da273202fc2a71b96017c12288cd09c2231c48387c91296253c154888d06a624c41ae888525b22304c8e488d8dee00fc3a791610cb224d41d4893a855325f415387c9129e23341228dcb118e241c154888c92fb00ec01c803d1faa3c5c4be818721dd25f602f88cd048a372c46389f7120d1f2646682451b96231c483805f09c206d43e48a32920f266c132892a918f) (ReplayFast.packedGroup 6 0x29ce009921694e3004c9824a6f80264bc2532c0132e052986009920894bf004cb0e4a5d8026544252dc0132a71295e009938284ef004c13b4a4f80264e12524c01326dd291e0099310948b004c97c4a3f80264bea51dc013250d28ce00992e49453004c9514a2380264872017c013005d01f6009807c8627004c1894a218e7605b250fc66f13e528761b1816894333cbc11190ee94274edc2a94a0da4c61e8233dc6830cf60752505c01307fe4b6a503c137024528162bc94568c171cbc30549a3800a268a4fdc73313f527fe3798e1a8553081415449f98e5e4e4a4fbc6e32f391ede33087b693e71c1caa549f18e6664aa4f7c6ed30a127b63268eaa932719dc4c949898c7226224f4c6d50ec1279e39d945293cb01046db49df840a37824edc3831d4527660a4819893a70524b3c49cf8de264924e6c64b320d272632597c092f71b8cafe49778dea25ea470c33d12ed21ae06d88e08f670f74435405f8836017a127c24f1b7507661b78ea8833707640cd44d9851a1eca1d0c4d90741271e2ac91ec938319845fd429985325fc24dec00528bd0b2e00282ca85a3001416842cd800a0b3237ec0050df926ee0219040936b1bc4b7949af8de25d1a4d4c00527ed269639a979293470a34b2f49a186ae57124cdc09502d5265e32b98ec9327104cbf7498f8cae621a0d6c20f035926263149400930b1cccbc749818cc65b524bec6f3266525ee142979a92ef1bccb1949738dde5cc24b6c733240925a639997da8d131ccc34449658dca56fa000c1390001258e685805892c3004c20181fd25f51eb60f387ac92bf0404ab349599926551c5e28fc91b35251e37a951a924b0124027894708fa15c44928049009e251c4a9895911c623f44af891d276625824afc063009e257a4b0d26d259a1d64485865d2fa11f9ec5287e72a9d25664a3804f0092104c23f867d12a624940338063009e012c47e890b11e21c14a1789591239257e025806712b1255e37b8063009e012c033895692b364343a689578d9e48d24a9c6210c4e11fa4a7c6cf0a25252e0a181410e29251e2b9804f009224fe9fd88e89277129c9e1847d01aa560249acef12bc64c8a1ead3210952104c33b85a70b4a01641ea83a308fe5684c03493180264c8497a81fd095219dc209936708f65be406c83f7243a1b3436c88310a7e4dac288490f8e76104c25486570cee1694b0d83cf255a243c23f42df85be1b7a495c1532af5249e23c84730c790b3e00282ce923324645ea8b410a362c9a48ccb0f1616148458b414b82960404ab4490fa4b611e4b7a4907802648ec95545f38be64cea05dc467017602dc26484c3012219e4b7e490180265a821dfcf251e961c3c7a0400b8f1a1fe4056800b077d0ebe1cc83dd075d23b601880c10edd238623680b686130c2417248d5b0ba15c2466c65302ca0814bc748c780ea01cc30248158e06198c1de85d50b72205422f48c185d6528c173485d8dc61bb469e47c98dc61bbc94c47bd806600c4769476182a636c22f8c4d52c0913b60ee82fb2d36049a273c6470406099411541719a9206d4379864d050a081419e817129862174230c857047321848fd87c5064605ec117417182e235243268d5d062e5c9c0b9c33d040a0a140da86f30c9a22bc45688a70f821f5c8fd822f056a05ec19141718b9a0cf410282851a9206d4379829f038a1cdc0b894d31aa2195433986ab04c609f49bc81bf0f7e1ef43eb91fb2ede0ad4191817b1e2d05c62e680f18dee4bca05ccff503023cba059c02702e5026606280cb1d9d01be09c813722a101b601a950080d304e4092405f842602cc04c403f8dee50b201ec4ed0d72139a01dc7ef25b24a3c45985570c1a1d1201cc01300fa1d840fe872680334c4c3e540178dda4f5cbaf40158be21aa2009cdcb002a03c401c80130032257a009c03d002e01b4078805f04724b740ea803b002500f602f823925ba05c4036806f0c0100ee8b98243224100e602f823925ba00fc00a803b003308e402f801902e200e201dc9db0b9e2762009c239002601a4078801901723df400b806d01e2017c11c92dd03aa004c03480190172235401d803d1ece3d7c7a6823b055e0ab47b78f7907063dd211cc36b00bd00fe02f836b02e2017c00a89df003200e60348039007e01bc3b487670c4218bc22b84550b0a132200ac05f2be6006400a89f102e227cc034806f083e1314036860113de173c782401580d201bc0b88019083e13140788039007a01b400a896909160a0487d8926802b00540b8890e802b005448c864511aa1cbc377924f09161914338840700d201bc0b88019083e131402f801301e202e446a801700da22bc453881710da1a6434985cd047211846ec83b930c25ff411a81d51ec508e62458645007600f411f8239047a61847378e9f1bea397c16c82ad1d051a5e31d845080d7173434b405f80be23540b88a71143e005453a864300d601a401d803d00da01bc3e48a5f148e5f9426794210b563f523e4c01500be29d437780f112e619943e4955491371bbc928401980be0a9c00c47c980be03c44b9826512a50a9e967856b0ada6452122c48f077a464a0b8d6e100be0066035806900da01bcb484015802a00ec01e8019242601a400a801912e203c40368281054e256449589070f910066153801900d600ec03782451e22)))) (q (q (ReplayFast.packedGroup 6 0x309c5fc92d71815185e45f875f117e22c4304861729aa1d7230bc8bf253a353c214c5790852157a26dc66f0bde242496b9347316510a626788bf0eba1ad43af86150aa2210441197c90cde1c1c94b8617035a136cc8e94e912e210a4a74929d16a510a6214816512dd25ae4bf8da28c2f22fc3ae88bf0e0e647494e8b51252e1d7c3378aa909f32c949528b0286ab0d4c1ab8c3a835b13e4458833b296222fcc8e94e9253a1fbcaa0875d0ebe1c1c0d6835515b2261c9a3898c835b19bc32e8459323a53a494e857916a21694be886170e7615740d6855f08261d2c4b5863c8c2f185c5ef44f991620ceca5888bf323a1fbc4ba84f92a8252d227cd29d323a2d440d684f892eb22c419d94b109b6057445f94e9253a1fbcaa092970ebe19bc4ba89a713564b245f949ab8e9653a40d6897917ed269e56c8ca9268e149a4bac5790abd243e0b28ad8920b335461e94c31709136e2bc84db0abd1df6c59875e89f34a5ca3f875e89b713e44ba8353121d0d562bc83530abd06b64829347323a15e433f97d10b4a084439d92970eba1c1c2af87490e960d5431e855d082e28ec20a92270dbe06b43be84db1a312416c8e94e916b253a42bc867f0b4a0844119873b252e1d7438397d112fe1d241aa89050aba105c51d84152dfe1b7c0d6802f09b6346a487c8bf29d24a7456c991d252e1d743af8707130e185c9a3890e931b4a9465f49878cde149c5ec8be125ae2f7a4bcc5ef267a0e0c9ce44f992ea22fca74897909f2207c26794e9323a4a5c3ae875f0d6a1c1c304866f2f9260f4214896f19822f8c9528caa92df25bc5f0897117bd25be30b8971121f32fc9528ca88c2f329c9528cbc8853197433786170af2157c8e2842917ea25c45fb44298e765f442d284290cb2489c4b589710952302448786ae92d7085410b873b16b2301c37b8a5723b510a64b7896b17d210a4552496f92e225bc5f58429183925fe6b78c2b254a34c24bcc8bf253a25d42bc89790ebe19845a889710abd25e645f94b9253a2b648e28c2292eb22fc3f794bf117e1d7a4adcde306421b046844945903e1f5437a811112ee574c274493b938e46ec49d494186a649da49cc40b002e5e64307972a9267042417782cc925f1954354492983da5f32482c7370ce6195431e46a184ca277a20dd1e52d31024e33e97d125360f3ca6281d103e6236c36a8a5708365104242840101b601f404993650d41236ea62929b03e607441e7867d2fa2342c28798bf025a05345148013090921462be88510d2523161329772885f029c0548023299508a60188035006e00cc7e78ed5088e3f2a0c6c905085e06341148351006e00c401a8033060e0a5443d836305a60b9c9018fcf1daa3f2c22385649023057493d4229920a063419d8917045223123e1c6432a426442114c2290c2e0814101895b241e2714382854884531944018803512661d120c6c33b06ae0d4c0c68229067600d401b89cb127225fc90086531002372c5044229806a00dc11489a712ea24bc37a8945240108a601a8037006608a437a8285056a1f6c413803d0f4b1464a564229806200d401b803312f224a44c69201040a208c8e4803d0f861e9c408818f0af610aa0c6c6f70e6e06344c3897f0f4a25d20c6c031006a00cc11482b711b6284449c89ad0c8e08140b2822f2f4a063246dc035006e00cc26786f509d620a43ee82b5050a236a15bc031006a25044d88a03147a191c10286f5045e25143df4229856e26e43998229135a27f40b28dbf050a1354bcf920c845300c401a80370066133c37a84eb128a20a43df88410fba4d3415a8285135624bc11492f4856f0adc4dcc035006e00cc4a089b114060a1437a82b50fb24c648e18a34856f00c401982b7127226b41028165050a29b215bc03700b200d401984cf0dea2514275884110524d343ee82b5056e0a0c14282ef0dbe26ac39484fd1129267e3768dbb283e49424c8c08902d125361fc84c4928b00d40198db092675c5c11747a5806200cc0b28dbf0f4a063247fc65329e11dce14e8a28885f10bc47f45b18b9a4bca217c905085e16c448b45b386b60c1c1c645b1806a00dc9a5442f806200d401b842f14aa16c44f185592ae649dc4cf833b06a625348e189bf0c9a2184102930a8b6310bc5218a55006200d44e48a16885f16c451a85b10b661bdc2d18733085e2644a5289a1128a293450489b90cbe2332217ca09081200c401b86f51b76209440f880f255210bc31f86530e9e0d4cbd8892e8b675bbc4eb45b1adde16c4325864d126516c6018803513a216c44a089c9127116c64e880350b620cec1ab83530ee6280c01a8037240220046e585b31b7e25d22d8c9d112e200d42d88a030ee6482c1a18987134226c22d8c031006a00dca7889c9101a284440085b093a35bbc4e889331baa25c44ee89cb0b621bc49de8dba9bab00cc1ab835312f227fc4d345b1806a00dc2e785b09b9700d401b86f30b653716aee91c29b871b1c19147a58f4a133c41197c89b7f1aec35c8031006605940c6962b0f4536ee26797c89b6f1d1492399009b63208c3eb97c90d8e0ad26cdc031006e193ca784845826e281cb4d92228027004c4224d7f802650a26b4c01321ad35760099454836f004c0db4d0b8026544a359c0130d6532ee00994909927004cb254bfb8026557a53ac0132ed5) (ReplayFast.packedGroup 6 0x40a417e80cf247d048eb4e84ed0246135414581671bc513464dd90f121ca43d484990f921aa0de41ee81dd2f5e4372151c07b00ee151a0b1ca89010629b44b882a302ca136c3f7928f02c64c7c1bc94970aaa10242058ce525ea34420b1ca89010629b415184db0fde4a3c0b18165292e3522151c1632dc235f20b1c97514da020c5448163294a35143f88c5e835b0814329861e82c7020c544820514da25c419d94a512ea1bdc0b181ad1aee5294536808315121fc455f41ad899e059418f8d8918f6168c382828513f5058e10293cb02c635dcbdd8cfc82c71cd42d187050cce058c63988cd1895058e10282852b9a058c4fd87ed318233cc3e098e682c7081439a82852b9a27ec3f68cf302c63472041c97106a62b5c4b88353294a020c55841a3a79630bcb398c34810703c42e6897106a6020c0d194c310be209c5ee86f1067652b428c81112ffe27b20d1d6e1170d020e07894a52bb62f744b8835312ea2b64385818d06761cdca568a5f035a2dfc33387050e621bc42e685a30e16530c32681b510ae217c430882b104e1f1460c888303820a8c36384d109a625f44f68a8b27a604f410181a305f621bc11787df01061db2151c519060e1ec4274828305460b941748e572b5506b60788bdd295a14644b883530de217345368e79099e37bc0d694c310be209c8f741ad899e2df408896ef09d22e0441381ac97bf15442048aca94bf17ec32a8a5f29592f764b88bd986a62b3a52fc36914bd29b64b883530676529432a89750dee1cdc1ad94ad060e4bcc9ac84030b9a297c460804b26d635fc519839301ca2214315923b14da04bc9b095a505062b3c5588a7b1a4a2b5a545cd2517b929b637b935912ea0d6c1838655295a4bcc52f88c10096100c9b58a331afe0e4c07288850c5628242e6931f12e20ceca52873714da47fc9b095a505062a2c1ae8aa514ee349454a4a8b95922a4c6928b4e94db0d6c98f94a514da31a40b88ba294db0d6c37b93590caa52b49798a5f06ba2a7252fc403060e4ac499a80e514de055c175804d1afd27fe08889fe93f705944fd98d294af472c94481652e5a154c30e8dc294ab183435c8550926324c41ea978a949f0bac6f281f30c01293637a80e89487323c51ad4992456277250bc35d12e5284e14881b89413065c0ca8a091afe15042ca86b29413065c0ca8a5f1afe12f4b0f432184120d7419049dd851a0c0416744619b1a173410a8ccf176a0814142833d0c9a06d4a61846113d927462e794c2842b6234a328215159125861a989598aba61c210ac35313a20852158c96107190856a3289dd056235f469f8111053e0d4ca078363042a0a94c4242b193ba51941a989590d721b0c36384d5099e35240da8d37281e0d8ca7f8295238a08046018a090fb255841a4812d295e0ac2504c64d263225a4a618d130b9a53146a84959a8ca25646a4895913ba06d450489dd0c9a06d42d0946506a6503ca7f91c5040205745088c030692284c2a988430f8225a411598231a25284e6ab94d32bb128462ae8d1694130a7ca328353128233aca0783630692027410a95f5037a3c324acc9dd06a651941b194ff281e085414f81bd02ba282437a82a512b22f542a98841104647ba504c29f28ca0d4c4a082a523c2340c1a48111013a53b2501c7332ed127f68ea87530da254124f1c20318092776a328a9293af0d4c4e8c6f7139753243a749c98cb23cbcb8d9164938b0d0c54442618cfe08441b781d325920764bae808f04c126fe03c9460937307e40ff82ce93635124c8849ad8cce15224d5cbd7114d269e1428e70931b552464286f51a8d261e06b966c92f304e4299931300d125ae245881492b71024c89490581a21c54388894b28992146331848f10a11f6e30a861130f11df637f870516a61f6c485836312122d54482877c92130a5437b8a4f281d24163828a8b069e2cc40ae879a8fb71c1c3828b22863f509c18f479b8d6a1afc509477d90f60a5496485e306722fc40ea8ac103e607bc5a394f316a22d545459737154d1d763a287430c121ad495a472b863e1d743af928f29b1185e49a94cf2731149e421884725b2269227cc28d059500260ed879b0f1602ac00380090e550c7e45f875d117e0c7c3af442984262fea18fc527117e4a74c8e8429063e2d44336870709f1149e45f991d08520c7c3378aa8885322fc45894d6863f22fc94b852708520c7c45f929d1a524d1c3be45278a4e185c214831f117e1f6c2f794e312111f6e30b831f117e359c3ae461788520c7c45f929d25ae2d52293c8bf297110a618f88bf29d222c430b431f8caa10a43a680050dc21d4c19d8e79117e53a43ed885f06a60c7c65b8b85187a33544828111036a482c2e682b5194262f436093210a4e49a226dc165208910a626d896b0dee10a445f991d12b625e44c386592c2e32d24c3c5790ab925fe61d8b832986334a4b0c6f7273a1ca44b0838e92f325ac2bc88bf323a136c4ad831f23d62de218fc165117e1fbc18f495b917e4a743f7897106760d4c4ba8ad9121e0c7e18f86c712b525d64b8865512f125ae21488bf29d22c5a30bc75d0e0e185a26dc8bf29c622fca7484db1162185e94e92970eba1d7c35a86090cde493c4b544db917e6474458861712ea4a5c3ae875f0d6a1824337924f12de136c69692a51ad525d645f94e292df)) (q (ReplayFast.packedGroup 6 0x5d4a8b90908107058414886f7275a020c6238ce32a4a044418e8ff481070a4437b93ad23aa0b7404185832a4a275c0b28b7d185e325c1a481111fe1020e37b93ad052206340418ab285bb0a4437b874f0c424eb48ea82dd042a12cc2c18765189e340c5c88ca302e216ce08888e089670a440c686f70e9e18849d680832baa313a16ec291031a1bdc9d682dd0106312418f84cf18850b7614886f723aa16442c18543023e413483781831f650586148818d0dee1d3c31f862123aa4eb4016815d2cca52b428c97fb2d1e12cc2d985910a72160c3b282dd02c2311c62687c5188905863e88b7718e631741d4809d02c23ca23e8c7d10f9e31b43e28c828fa3318c3e28c5a8f9f1bc48f3978285bb085463c817116f6321c627978305ba62223e6d1f9323913de10a817089671bdc8ea94ad2d1e4eb4b3284f70b6616442c184b28f8b19844f944f7852213da0d4c1a903791be637b93ad0af215748ea45b38dee4754276d3ad0ab9134ec6c83a91b8912ce1da84b11e2a0abc77244b1830e06147e144ab896212ac03e44ad8c4e1884024804f0909125e37886f5190d089e8948221892e08841138f1a892f398c78a4081867a020221bd58d23510a4618686f70e9e188c39b8497052210dc166429185221be49ce4497861a0b2421bc76128f50ed67968ff1030242b218ecb8d0692311a16ec3a910862104407882329e2061c4e7418d8dee4bcc2d986f70e9e18841ad802d03fa063430097d1021506362d9835b005a063413842b191023eea138c07500f60a0211cd06121021a4484741ad868606b20b8cc69174605c465c42078c521884ac4418d805a1bdca56830725e64fcc158804b149d059e0b298a082c7081419e81b5116e530c11c89ec82170c1c15840f185a606fc13982588107020c45c91cb01e2573453e40f181e2275c5be40f1810622f498c86f725e6275c2e694c31939020e53e80f1042a020c08595f31945042e37b8285067a57348fd810b2be6340a041c0f10106059c142816282cf08541538ca282c729f401686f7067a57348fd81631a0a191c9f28cfc82c703c4041802d02c60a9c686416394fa03c404182a71a06173c74840f194fa03c4ae691fb067a0a1401686f7323a33fc085c64d27c903c601689d7323a327a059c3531395020e5758ae314fa00b404195cd0fde4a3c059991d31d633da059c02d15de57348fd833d050a1bdc32393e51a06123c331920f1532191cae687ed10da4992041cae3010608545654083805a63ecc8e89e1193e2424677402d805a52b2040c2851d2257342e687ed0fd61cb498c87d705de081a016c0f102c652942e6897514da020404180b3005a059c102851912e20cec0858c51135e37bc3f698308217101c0858c6126465774533410b880e193410285a10e6a19a4bdf97b910e21fb442188571016219418e932311221b1c62d978123ee14e4638402d81e2173432a94a502c600b404085a101062dbc5b8864b16e64c8c4da885702162d92059c0b3031a1fb44ba8a6d0106058c016808101e217347488a7d26321cd4325932317262d9c5ce840704125efa0c6c0f10b9a058c53680831d22125c54240818dee4bcc32a84ad0a32058c0418a6d12e20cec2e685fb0102121c259818d0c960b741da86f126460ea46f788572bbe1b1c13843b5a94a2ada16ec5cd02c6020c536897106763a4454086f3050a192c99183a910ae577c138d1fb0c3a0c720c6c02d02c61684041873514da25d437b8167050a3a443798937171e01f429f8b891716133438487b11289059e01694a515650206a52865512e200b433b98372a4a29b4357838706f242da016ca6d0e1625c44ba818d06a6529432a86870e6e107c0408459095a4b0497a84a926422254c4c8383070e0de451995db026200b402c8e811cb6390c73583b51d4217ac95c8e6d03c60f9424f402d8cee5bfcbb798072d62009c016821881030c1c04096ef02475b842b940b394be03c2040d4a501e2576c2fc8e79083e29b4385897112ea06341a986550d0e1cdc09196b1237610f4223843725ee009c015802d01664ac410c811d0c7a059c34e82dd010243c478a905506f605dc8494081810244bc78d905f06f605dc84f408183c602047728f3d1e720ab4069804707be48f2040c1e30446032c13887cf0f9a1f843c282fd04620ab40408fb285bb3fa4791817b20c9048e8ac897114da529437b81230e5254940b3853f01e2576c2fc85fb0d0e1c2c16e84d306f60e1c878912f03c60ab417e87e30fa213b41118f310c3f59ec00d96a889a703c437b81230e5225c45368e79294a54940b382dd0a7e576c2fc85fb0d0e1c2c26990bd26a6424c85a81e306f20bf484f87e30fa213b41118f090886568486189e51eb113b64968271017e01f2269c97106a605d4268c16d21190b76a5295252039059e0b3813d02823ff41bd8fc282cf452c7f4837b0276429a091d4ad01e217e44ba83d702c65294aed85fb0b9a5bbc0418a6d0e1625c40c687372a4a151c098814d02ae297c71d88c102ce13440918abb1d222a12091c97106a605b40418a6d0e1625c44ba818d0245059e0ea82dd005a00a426e95a48247048c0b2906482470cec0f181670246444488c91151fae425c1bc83dd055a442417e80cf2ae21f8a0b3c1e3137640c481a8fa3204a40cc1bc83dd055a) (q (ReplayFast.packedGroup 6 0xd5c55b8a81007e0d5c36484f706aa0c1c01e835302c232bc3ad8857237264423add4c30df317349ce41618d920d5418386410dee4e742e681608d9300fc1a98cb306aa00f43648b9917461be45cd46c9807e0d5c1a98171007a34d401f833b050a08143648b0c86ab00b458a8355005a00fc1ab8ac286ab0d5437b802d007a00fc1ab833b295a54940d18d6116ba1a2608886f5050a1cd426687070d1225121aac03d007e0d5c1a9802d0dee32d41aa8cbd17064bcc2e68cd312fe482c42f8c9f104e5bbc4a38ccc8df319840b346f1877a222c41692528d93059419192df10f11a2670287b08cfb42cc7fd817520e9185e0ba901c8b63059456d457faf462b82272c57b210110ae7e38fb702ee3ba218ed86715a90b7685491530af6453a0b1cf43210e05ec80b4161850a058a01ec03d02c264645874161805a00f458a803f06760b744788161063a027420f8579092a278ca568307153a14f429f82770726545c0cc80e51e7d0c7601e8a8085bb00f4540802d007e0d4c01e816105ba2b3c1ad8357156e2c5458d8285241e5d6454e42dd807e00f41a98a81159e00fc01e8357156e00fc1bb939d0b9a0d6c0b0803d005a57343f6886d05ba573c58a42dd807e05841ad82850dee0ddc3948539007a00b46a0975906d22ff20b0c16105ba00f457242dd863a00fc37b82dd2dde00f419d802d295a10ac586816523e62a7226dc4130cfa11fa215c53f0a7a4bcc1838369096610ac6f285050bfd12ce025804d05d510ae1b48277072651a4300431d807a0c741298b1a863b00f40168b15007e0cec01e82dd050a10ac907831d161910ae5d18d3f1a2608140b2972b31d50c7657b81650cc663ac2058843108e4b644d2832304122d9a16ec03d17b200fa0b0c03d007e0d5c55b403d807e0d5c01e82dd02c22aca136c84b0afd058616e8161007e0d5c01686f70ca60c7437883a904da027425994f118e909b60b0826d0dee0c741d486f1092a027421584b3901a20042d897c2863b0b7401f8357157d0b760b084b304da00f401f83570dee044416e809d092a136c39495250639136e04e8be506390b7637b803f007a044419d82dd050a05841118aec896700fc19d803d005a0b7414281610dee0444259822319fd12ce016816124162d2216ec11104da00f40b0803f06ae0d4c01686f7295a4bcca9295db05ba482c04e8cd3092a0c76774971b201d0b76a478c9c84db00f401f835706a609b4c8c8ccb186d09b6c8c826c856f0274323820508125ec40b282a99086211c40787c125b210b4bc8868b134909b601f8357157a00f40b0803f06761bdc0d1982d19e1088e2d889ec807b00fc1a996ef007a2b5401e96ef165a00f4b77803f06ae0cec37b81a3157903a602681f300f900f6183803c80d740740ba90d0807b00f437b803f06ae05841a9833b005a1cdc9ce87290b9a146456186471562081455d816d02ca38d4111806b15921fb412980e912d22ad2111c1650c8e063442891f315822ad49528a9481d3483c54a406b82ca081439484db06460d6c1418ac90ece1da4315922c807b1bdc01f8357007a54945f28728807b03a40168b33022201ac07482a902c200fc37b8647007a1c9439490150b9a0bbc1c289771f8e1f642bd90e8807b0c1c28c803f06760584035811101d20aa43238285040a0d4c37b802d056e1c2c9ce8feb0b9a0b7435f803d23724aca01ec11113da198432387a30faa207c43e82bf007a1a54c6481b304460f94136818f14724c2216ec66102221bd44a284e90eb62094411835b10da213c34a857f04c6617a154c03f06a62b4a074c307007e0cec08886f70346133c37a816106a64e7439485cd0a3213a4412931929862b5a035c2a90dee058401f8353005a1bd45708ad315b6483c1298647152e2b343328265091e03a49a6851910861c94436806a85531bdc0b0803f067600b40d182a916664bcc13285cd13be2cba154cb39241e2a820b0c03f06a6058453d42918d920afa123c4ff05d105860b0803f0dee0cec54281a3850a133c0b2962b1289063652b88b92599058601f835714f1042e8b083b722c9020e0a087ac807f1bdc3a7802d0106042c01f81a302c20aa46b98d79092a0d2404e89c882c3646437b81a3007e042c0418161052206343a78629275a00b41548d5f1a7235e41a4809d099a04441238cc52b9a47ec4a24247a55e091c60782652f510aa637b81a3007e042c0418161052206343a78629275a0aa49058cb12b2e091c0de82dc83472a1401fc9d7007e2b5c0d180830812042c0c695cd0fde4a3cb96403f8346042c041818d0552068c085808302c20a44016803f241632d201fc349036a00fc8b695db21dd00fe37b874f0c424eb42e6803f0b9e549456c82dd2456171a0d1c08315121bdc30b8a808217042c1488a7882170a440d1898b021600b414881a318ea0c743308c5d18e6020c37b92f306d217345e582652f890c7614881a30dee1d3c31095d518f1068e4eb80830522063401681a318c630ec1028b792f75068e0418291031a1be40d18205063a317c4e297ba863b081420482910dee1d3c31085a1063a05941a181ad28da198427b431d840a133c37883a90d1220943d284e48347102414886f7186e30e461884cf0de20ea40d18a67007e203428c97f48107020ca5642dd869206d47e490532c4e) (ReplayFast.packedGroup 6 0xfd61fa8be102a626fc2a2854b0b16160ca0c84032ef225d4866908902ee3d124dfcbe102a61a1c1fa89bf17e2160cb558bd297e73c7c7a586911e7d2fc61fa854497d7483c460454d80ce018c2a64be197c20fd42c1854497972f2c7f04be988e64aea5f0c3f50a8a2f762c58bba937f0ffc2c489bf0a992f2e80f8691201d0fd61fa8bcb02a6160c5f2854727e615925e5c3f50e722f2a5ecc005057a1c9a5e9d1a522861a448da4bcb9d7e1d821fad9150b06162c1fa8bbdaef21fca1fad9150b0616242c5836b07265ab41fa91a49777609c8674ba587fe132a5cec02d0ac92e6e0fc942297333f84348901e9727591c6fb4b8fa18e403c0ba90808fe71fcc8674b8b84722e040ba900e8bef17dc03e4b899fc205d48304b81a43642825bec2b9284511ee227841307f60ecc1cd847a96eb04dc00446978c521a5a5b9d73314252dbe2278b67804e0eca536ca6d1e5605dc8364a6d82f229b25a3c17503023bca509c6230c661132164c2c905990fd682e869107e90b2650982c895fb0a341664aeb85a6508c17249d782fa412a406c98b13ae122c57e467b80ea01c42a541a5834a19ea3f9d36d1f6205dc771423d901a08f43f98bbb1f4d2a2e72e8db51c2236bc0ba8db294db061477b4a5f9e0e05fc8254a4f9b7a392a51cd2b9044528a64dd82ea94335b340524a05943228147e04a19af1a06140c18ee2940b5e2478349fb8bbe175467e43f5a19a42240ba901887af0fd41eb471b82f63c0a38cc7190d6a1c6a4f6c28d059d241e14b8906834f069c0de49e78c821b94add95f693cb28a423f49e386e2540a4f0ca7b06822a424efc033006e00c476e47878376508c3c349d793162baa4e5c68718a6123c6204035806600d40188ed492eb25d45a585d5168d17861fa93a68baf17842f385d71b2927164e281e303d644024e4cb05159a2bfc55a8a7f0bbe277a4bac5df324524b6067897491db25d4069892c8f0f16a436f40af91da1e1c05749c5a1c607948aa49bb809a07bc03e49b5827a04fc8a949af819a03047c942f983d60be24d2c2fb1c3d25164a28b4092ff1d9c2b8497d92fa46ac1f1919292fb0fb41ef919c911b22344bf897c931712542478ae292ff03340638eca92fb3c0c0608f56911b032406880c31d990406080888c92eb426c7aa8f6a928b1754c2749378c861b8cab248cd82762332496c0c51ead242630293ab00f9240621f83b091c3013c1f8807c91bb177c2e78bbc919b04fc0999022828704d40a18fa0916f16a436d81b9059d14d6023853485f30fbc17c48a181c2132a422c0f31089222e32b88a0911300dca03488189e2289a43ec7971a9521e639b855e90e31ce42b848618c4618cc22840f581ea5652428c85122460784871485183c6079c86d484fa21a076c892482b826630846a54829899e2812409c09d151d0c7e267831e901b08f40c288888ee70d949f389e72c521dca405c285067a277cc45897c8fe705f40bf8ed2847b3bfc7144009847a002216fc4ff05bd1fc60bb81751dd11f767b8845d226d1f660f181e721c11dde3bb87d5a71628623e8c8dd1e3d1f363ed98248f8b123c331840b08be204c92847b181be347a3d6c53926591e9637a94ee8eb7055407289008df30ff48dd83b31b02009c05a46c9a92e491ca7b421f840a087a344c005306913de3288d6c89d703dca8740138092004a230c13701da0aac089436181e60facc3d8bd512f10d560f58033027a55e217dc13f028605147dc42238c6618ac23f41b3ab4658220b0c1570a8d00fe397984a807b01dca42402d807e0dac183803f27e61bdc394920f007a00b43b387690c4264342c191ff0a8e01dc0ab8d9682630dac1c9403f826200fc1a98ad30366088c0b084cd026200fc1a98bdf108205840d984cd09ee044437a88230f4a13a2111c131007e0d4c57096ef036604c427b816102221bd41aa803f06a61b2456a41b3807e0d4c098803d15a1068e24588a282631bdc01f816109ee04c418383570346088c39441318dee04c49e584f702c2044437a8355060e00f40d98ba9172213343228a89075213ac412939d26324d8a0d9c13109ee05841aa8307007e0cec0d986f72796340c15b8d7c83670a1408886f913d904c601e868916561a2427b8307026211849ce41318eb6058434484f7050a044437a803f0676546440f882923f61f74ae68977057e06cc1ad8307007a00b437b870b0e524fcc8ff854700ee04c40ab82fb07261f7c14087f304660d823adc1610d1213dc08886f5176a546440f92a930762ec2364d91129165462344c1a302c213dc01f83570dee52b4111d5250d11068e27b8161007a00fc19d86f70446068c5d2422389ee0a140b08111007e0cec37b8223007a2c8227bc16106aa00fc1ab835306761bdc27b86c916f630fc63f93cb189e0adc63c46c989ee00fc1ab86f70d921d6c9e58ab28d9305841aa803d007e0d5c1a9833b0d9200fc1aa816106ae0d4c19d87ad12b630d23d6ca79056e2aea3adc03f06ae2af2364cb7518660adc63544f7a95a0c1c9f9803d0af2151c0ab8077005a47fc27b828107260d6c0a6803f06ae549428c835506a61c2c0b6857113761b245bd8c3f2f462f4c132905e8d931f348a2901d21a2456424d849903ce00cc98444f7a95a0c1c9f9803d0a8e053437b92f3005a0da45274161807e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434204fc0470ef201743fe8809039101b6343815900da001c2828503013e2e9426080db090a0b5c9ce8564813f1a1c29e815900da38fc5ec8007001e2f6400680cf087a2f644ef841f0a0a13bc5f881e9013e0494023876f0ef2200c3fe81c91e6e060480341c9873255f41e14125a012060479d409f89fe04ec5a38e090e4255a2036c0070a063392003c15917b214f434384ef000e2e048138e3f0aba10f43de80431e163f1c86990a1217e04cc3e581e901964f3a003c06d02b21a1c2ae853d1c7e2f640ef8007001f30c47f040078a7a2f6427786871c7e001c006cf4b0302407a003c0cf026a010c3438e3f087a277c20f81e903c23ba480383e90ef61de43b787bb0f0a1ff43cb8125000e0034007809f04620eb41328fd50b9e48ac0e48fd883c304d402187cb03021e74b618f3683bf2f6461f406d97b22f2c019892d026a010c27787cb0f3a1e5c0f0913b228e03441f6876f00da077c0f590e12216449415d82d283c324b4277815917b22f2c3e5879d006604d43f880cf17f224b4021853523565994223918d2d82079c0f0915b220e0aecb0c453583d21a4429a92bf23260fa461784472d4d1fc60ac8bd90a7a1fc43438b811c7e4d0a3f8c15917b21a1c29e8b8b1c7e1fc25eccbd92a4913f627e855f0dee0312681cb8102ee08e20accebf02b10b7e2808eac82b30b7c0ac8d0308065aea681cd0305be3434b43938c9a1b056416f97231a17054c5dd4d0385be0564b918153302111ae06e97e282b32f4c16f83ff0a9e055c0ac839302a611aa61bc0fd2a1d105620a844e97331e3c3cb87ca888b55447ce42df85be111439183930a7e066406e8ec10ec2278c38e80c509fa46ca24cd01b0f9640fa222c44517a50b7e1bd8377005a11142778b990e3a433c76091571a0646948a1876105be30dc0f3901b207e00cc02187cb0f3a1e5c95f87ab0932064a684cbfb05cd249e39c82de8123249c04882ea99e72d04008c011161d28363308a0c934b04ec4d24a398e665fca093c135024d231632388c491430524b1b42558c86635a048c09104a9106651c848083db053cbd041438276050a0d2c1ed03490e8620c83a08ff34f2c96945298dce14a2077c03301dd1c5e400871688db1ccc9d844459d7e14fc29e844500961fe406d831308d91fe622285050a0633cc29f848505ae11b664793a9072611aea2e8bba888b33cc29f93a9088a11c4236851713d25684c08444599e614f427784590d0e3b0481f87612036106c3e580e11d6e2284222879d231256143fc846b0f66465a679cec10ec21a1c679853d2b0e604216bc2d732150316062816c9a0f05b44f14d05808e01047c54d03819e034489c4d0182a659a2242c62d0c6e121267ec7450dda611a67bc4cf1bdd33ce1ff8cf181ca132220dcf4720363e5c81f841b0f951206319862b0901031639d9492801342847ad80c5001130be8c68c2f226911eeac0847a99df08e40ba8bca99cb46a48db9144882b0fec20a97fa99ab1a14c3a9710999f57042d7425584aa48a262dc0a300e606e24fdc9fb18b5332e935925f1f753306310862904b12f9e5c6826517cd32ce06880c31f21275e65989d71f8205e47d849d79966060c4eb4cb39fde42ac0ba906c9963421c80b8175219532be321981c99573d0c843817721953286a218338993b3a540bc8e2e992f104c4a9844c990b5c3c5024c8382763f9a4aec03312b91a66ad8869898ff19043238a8898f72b2453c8ac7156213dc54a4c73868e0d0c5484117822e0b9a638c2c9037d0cd6a21833498db036c9fa4c6ba19e3d1c630c1772115316e6838d00929b10fc4a64c51861a0e52627c80d2349312e20192e098932e248504c4595f62b34621c1652119310636882e887eb0fd4b7148dd91ba2a22619c0cb019a44ea05cc0b921612fe66198b808fe31fc45fc8fb68d1329f41a18aca873b2774344839d2cc530fe77581811f4930f62048016987306140c18ee8986f04ec09a8fa497e30fa41f19176968f04ec0a08fea93c7422c80d817b1e8d1c6e38d8fad168e411a38dc71b168e05dc76f471b8e363ef21fac9e32d1e0fd24f1c3f517e2278c33d938c98672fcc0c08bca97e32fc42c1858b30212fc62a289e387ea05b41fa8c3301122fc42c185890e72278c3908c3716e65d8261bc9e30e4630da4f1c3f52cfe278a61bc3f517e216242c18c332ac6037c5e94c3397e2162c2c1854328490e9696e83a517d530c60c08f1e801342847ad90270012426214dc29b005d30aeb87839297e30a8caf983f52cfe2fc2607c03d07290fd61fa8c0f0b12160c615873916e61d82617c691230130ae6078bdd8b062f7220ac44f0cb2114c20a83b298471a447ce4c0f8a8a0c1c6074c2182ea060c8394c1d958e306653c83451561303e151920f23fe1a1c14095230261302e20997109733157c5e94b8b970208e45c58175173130262af97768c171bb43054bfd8cbe1994553442b88562ff49a04c0782f605f47974c05a5ba2faa601cfb5030e3bea5fec42b02ea2fe60c08efc97ef04d40a0902c925b410c8158691207123b649688ec905744ec88d914f20722dd47c942ad855a20aa5bac0c516e92fc6183836b17d50fd61fa8bf1322a160c52f85892ef20e54b568bd297e3162ca914a6d86d60e4252fca6d14be42aa5f0c0df007126fe0bc81751fe5) (ReplayFast.packedGroup 6 0x146c9cc4311851a0c04c48949a85fb0c4417e472b80f2636a390c40b107e62ea34dc6270c5e1aba348d0771ffa05ec79842778cee12a413b92f48c4b40747a4818121a10d561aa84571dd918868468f4902f6407230bc36b25ba2facb5182ea8baf16f47e18f0902f641322e3c677110916f62de8fb302ee3b922dec18102ea3be229ac6730912649a27fc62b0c46323435444c1ab9a4734a7440db899e1f3205dc0db017512ee0a998168913100c1ff86b0873b072c175427b8cae0e72009c02d002604362af8ebe802714f429f801304f604340038b3e84ef5bdc23f41e58092013c23e410d805a04340f2931c821b043413b80130a7e14f413dc38306f212cc519427584ea09ec03e4277805a004c29f853d000e122419d80070a7a14fc13b801289332b6c1ae8aa884ef1264489827689332d6c5ae94b1114e46e456d8b3315520d7439544899aae355465a8a1504ee2ffc27b8b9e888b0a1449c44338e8a29543a1439d88ae1aba187d35d0c9227c445742fd861e01f2137d28b23c61d0a125cbd71095086632489c283cb140cb6e401380260436086830706d64bcc3b486d13129043638e8723021a0dac1d24127847e09ba009c127002614fc0f2824b0027049c9768761005a004c2b282df061a0a7c38584ef2286406c8ab81e7027a0bf43ef87970932140c8d94013824e195c29f853d05be001418687270bf6086495884bb002603a41b482568433049c16f8005061a1c9c32b92ed0ec200b429f853d073a17ec32b92ed09761a6c6bf8e8d2d16007c10c863d08663bb44f1424b8e3a092a0f2c6b1275207921cec6af0ec20e7460444158c922a2216fc02d06b1092eb6e84ff2a4d062ea8b8f46824f001c19d8519024e0d440c581e50322092c63e8d4117661bbc8e98111115a208c3eb84e90d8e53ac15f424b85be318c5cf85bd23a507961839620824f049c003833b0a3207940c5824b03222c5459f82df8b7a52c2125c30d07260d6c1258393111e206c1b48aa8849732d466694b1114e46e43958cc683cb001ca928b15005a2b0c088855f2035062e003802d16b5049e0038b5c813f0a140c587a30f5247ec4598d2a80db2bbc2448b02801b39d45254007800e0034b6585a50d0e0e0c1c3954d312e175c0368059006e169434384ef1cca3a2472898971d6a07940a085eb128a125404f82df1d8901b6343954d07fe153c0a6824c801b01b4093800d000e1a1c1c3802d06ae0d4c26096872a4a1a14125816d177a1cdc32c95850829092e342802d2d0e1cdc3a5824b0a022fa4605855c84971574209824b181901b6093806d000e1a1c016920f098101b62b98127000e0e1c1ab952500da111228bd37d049501b609383572a4a001c1a9802d070e0034131851702da14d40368cf3091e2722036c97500da403229ac1270d0e001c01695750981145e093874b0e920d5ca92802d2d0e1a1c00384c106a60e1c39b800d189619fcac28eed19e63114247871a888b1114c0844fd879600ba23dc5c71bd91116b878bba824f001c1c381272ef2159476087613021049e0038387001a049c2af90cf2b42113c7a383fb07664a0c6304127824e104c22c8007070e0034277855f1f2e433c23d85030a0240fc23f9551088a422a23dcec108f65c3c3b08bba898309c401e854e824f049c0068565189d049e006812709820fecaae917c8983001c0068127259655742af8b6e890b323c5dd4127800e0de4006812707f64fac6048766824f001c1bc8387001a049c39c8767088a1d842af8bba888b18bc310970f0abe114a093c573000e0de41c38383001a111409341938c8649c472a41278ed213bc86891a920823e6c6598bf7024e1e5c3d58193091e2bec5838b092aa211ae32192b6888b001c1bc8769029a012c13b89c10a0a0e1c00693fb15f62c1c58490d10c86493464786168883410c8698445211d00e632196f11ca90036006803904930d4c0b64039800e0034b8783870072054c118c55f302100e600383ff00720de41c180e7145100e6003814d07fe039c2a7814d1376012c1bc83830072078636882e4801b003400383871a16001c1ff81e101ce26ec003838306f20baa0f0cc8f000e00341c38bba801b1a1c00383ff14360e1cac584131c7e11042af8737005a24ac2a7803d0d0a18f4124929b0bfa00320acc6610cbe2d5a003c00704621a1c0f0972507fe056471f85a50b5200b41ab81bd1d925d4446e41e18d0e07821e1cf7f047608fc7b443ad9ffe3ccc0bd907887331f447f043558c4a18dc22842d7879e136a003c687000e07860f097aa84d70e641ee83c2847307e45be42318abe05620f0c15903bf00b42af410d8a06249c3b440078d0e04341ff81591c7e001cb5e96672c225314006c975001a434a086c10d08d6001cb438d0117024e34677412582f608e2086c00717e65a1cbf18d032d1e2fe2067d8d116bd01b6862817520fd001e29f8007275205645ce800708d604942828503000e01b49fd897d08fa107c5ec8bcb17e6033c8a38f710a0a44dc73e8c330a064fecb4c878b06aa0b5c89240cf9866014406780332d321e2c3c48785303209ac0868af6824b001c092846b17e507263e5800b0f3904960038125039205645ec8bcb02f613f411c41c98a2e1b3c1c28726824b140467240cf98463e4a036c53f2c6d001e003850300da)) (q (ReplayFast.packedGroup 6 0x357eb768a230e593536c4b9749190130e66a693df16b13086610817d20a102e661c80b89a9b64246a690d2987330e478581871f8d35760bc8fb68f97409c3e58fc696eb406c845817d22d120ae09b8f1883030604730457b886e5a348d942dd8af661fc842400985ba0024415857b1f2a44fc81e8b7522391b5636786d50db203e2093d1431f2e3d1c093916e9aaf4dc42894d558a724dca6a8cb9d1a69353e1e183989a9718a49974d49a07e447c8ab914316ea3e5a6a3c3e107ce45da641c0df190535166a2817f030e3ea26a2ced902fa3bba601cc0302fa05fc7734c8397ee5dfa62ac11f023a01c4b59414198aa05046414c55a14a04f47e04c538e1e5a7a627ca2d1ab90fb639d980e8287050c1f64bd9847e1f4a52dc1e509fa11f2466c515009e296a3facf2b1a8a41b23dcc7b90fe91ffe808915121fa0ab481d43ed919a2f6409c8f9e87d30fb462791a107d245e2023c0470082314c7c48f5d1f021ffc7c6418183023b840bb8fae830306040ba8ef4934b269486083e7217126961f583e521750fb61f583ec85f7269417d90a3027a05047df43ed87ca0fb48c24c4f87ce0fbc8bf40938b4a024a2fbc53f0a7a01f22fac5f50bed2fd66de8e4086c315ec1b049bf989e26fa526cb5917fe30445268bf498a7011c0208f728eff0fac3bf4129823e0474a9281288a670fac29949cb98a615e44e58c5497ef037c5fb4d4582f63fba6a0cfeb20ce05ec7924d359a6a41ca69cc14f27c134d66038ff49a631c144a84d2d8e12383a136cbd704d929365ea8a4c94af295c45c4d2b8e0225b2694c17b2109347e8c784f1206d21662ea925124de0952306c19d1c16226430688588d6f1adc7484d1b84ca00e2686c6ff0fd1250e37f86e3128530961ef849e9357309426a89aa999f216c4824c9597ae4ba23f4c349040a0a140b287e906452f2632184308f371e6c8e047978f2e0d341a38bc89303545c4c08bba98af0cfc8f84c33930224e2612cc33256924de49b8bb08ef71dec1a7834d16f52e56b2189e2947328cc1c649f18c82333a4f3cd7b241633e24c0c0a7320602a24bbc075014524de04e8cfa9123152c2ce480b8dc64942148c6f506920a42229c4b70cae114a3ddc67930991dee64a8349178d0ef662b834917290aa6323820502ca3394204809d055106b620481ad06860ef235bc35b10151a369a68669a51e22fc9f6461b8bbe279a2f9c4e90bb31c344bb45b9867e0a1437a861a841b168c10644f3867e13ca148c5a1036a0a4215bc343056d155e37f896c89f71684c9644f38e06347a1dec6b7077912468588f2f02ee41ca17ec00505f912367a39169030e406a17ec2fd0e51119637686e3196d117e0e0949888b717fc68694e0877b1b0c35e86c50c36155a1ddcd2527d908361428d1a841701f451985f283b7168c39786430dc6175438087a1126e22bc456886910da216cbe585b90d265f1c38881db0776124422d81450ef621d43dd82090416071a055c3bd0cd21c242d184d5081630944218841102e21a4417846508be260444884f309f61a3424685d92e3227c451c878b041a02aa01fc4cd007d349645c877129f9347e26a816519de3092150c85b0dd219042ef82a11ce1347619d8e549a370444c40430f8b420c3a521ca432b6934660b284310c1a15520d2c1a5059d10c63a088a7255205942aa85530c3a1b1c2184c2f86ba30ba68bc40b24b26402688c2d322093436090952c810b031c8df80849a1707c41764d038bbe530a677c2850dd2186e39a861a984b05946124ce589aa5e02666c1d330d128de32186e3146d00fe377803e90e721cc4414cb3991e0b3a21cc0a9014610d4acc84390cae02342264c8da7f222ea63ec62924f5318eb5a82ea8a6b14d43574c61a45627b2627cc4f02f205f47e24c4f9f6a060c82749bfa0e226fc8574c4b813a3bf22f0c1530bc131167168e4a988359647204c3f9fea42c40ba907293e705944f94c3ba6ee4282619c6090e8930c618384b28963393c70081811b9101ae035908c876b12c41da4c2faa1247341904939927245a2258c4b11e12060c7724c23847e090c8844c1d8c4e18bc3544c0da0d23fb40bd8f2698133c847f1817b20c525165a089451b152fe60548bf788965612092cbcb024a2fca5f8d03f22ae450c422908a97d30ce41ac4be38966342212fc0c104bd2d1e8648b4721092f660a188cd1f7d2ef60ee81e722152ece59b8ba595a60d0455d4b9f9caa262ea588b1490c301641d1886080db262c03644e589ca414221bc43721a12e764f08c1c970717bc93e4b8198821ca25bcc3fd01d12dbe13c970c968f05dc7a042259dea41ac112905a93c3278419e834b15bd0e2e37285df0cc262946a988bd05de21b4ae3838a94ab00b46794a4b85fe61bc27c4a2980ee537250ac6ef050a10c221ac0e12e36510c21a4a05a35e40fc278919693bf55848eb49c98ae246ca0e4c4f1039127061ae92e2934f45a486781851e8d1ef637687bc9273433c0c1901a925b2de45c183491875039e073970705025f740f78308924f43acc8e48b381c2558a425c07531ed20fe0e982ea901312645ae47f1800a55b217cc14505f11f4637686eb0dde317a3e6d5a916a11ef637f852328691eaeb1d8a04882b194420a47a3860a0c0c03e47138dca1c4a3cbd8b917c51e2639a89a68f0b) (q (ReplayFast.packedGroup 6 0x21e004820f01220e3c02f804702da037c045808719e5022ea37920f0501021e96e9779088e5a342fe8b8f05ba30e2023c16d0ae615c45dd977906b21cdc32c93910116489c22c80252e42107c043801b01be1d24b468447045217f408e85030a1a302c023828103ae17f41f482fb171e30e406882dd2ed90476175824d05ce241c0f7825103a9017e004805f01c6627202fd2030c2e15cc0488c5502da09dc02f9203023a52340158d0884ef480c0488009041e00f408d802b003a362a129cf4b21a605dc8474091841e00240b6838106f2024413b89d701be02a4ad0968d08960a6439c876319061b341298c40853305b42b9857105ae17f461f89bf12ea24b2048c00906f20e0404842538e9e2e72107c00902da09fc107825304ee0a641c389d92fc60e8432b82f32f2a12a443083ad0ae221c496e8222875b29b42af42f3a63e15ca14cc16d041e094c215427787020de411e4253841e048c004827f02da028c054865704a609dc1c382990e6e127c9624299870e2e7474e838704fe028c05486571d365a0213bc27f0152195c0518123071e0d6439b89db2d01094e13f944302460e041bc89d704a621e421c42538d9a4b146a2420f801209e413e9203041e0de4b7088d50ae61b5446095251b61088ec038413248609da107c00904fe6274048cc55044500260b680090122094c69e829904a60244004816d047a4f741bf80e511aa083c96e88c70d35083e030816d047a035c07285731096049410789668533094c048800902da10ac22a93dc84a73ddc048422382da04c66b98490824719d433b8572812300240b6809100e601c405f813102461d2c1ac82230856039406b837b308a4b74463816d024a2d6496e920f0e6e0e646a093ef00a2079cc2e8beb04a614344be82991396278c17987490fa6257c6a742998e6e11b43a4895f1a9e29345e742238012024409881230e961ddc07280d706f615c42b9806102da0eb4425820f824a088c404805f04ba3354107829909f91dde004813105b11d2e0b6839501ca212c34dc125125a34d2091c0910d360d6432a9215024504c609880908dbf204c578469b81220e5422ad6e101ca1ac434d80d700e601d42b985711d4e63321d0c95902da36ca048c3a10e962764953946901221154004816d0dbe34d44968c710c0e1ddc0928c03243e505c46e43a1adc202420c6c349067e2e12048c45500121d2ca3492a713b25f8c0cc806314ba024426585730ae20e8419d818d2f5a53120c6c16d0c0a04940c643a182da36bc302812516b224b4c1c4091801215cc3e592a728d215c40b6865914da0dec0488469129e1d3421e83a10c0e3032048c7cb0cb21cdc43085710ae602440b682d70c0a04945a88b5916ba2a345618adb16661c043f44a6d8cb21d3c367851308d246ecc024a5d801211542b9874b2fc61f2c4ec85710caa171c97a84690a261b3c9dd47cd8aba1d4a3e5c16d06b235423a5c45500120b6222ad89d08aa480c30b4455b13a00240b68c6b001262741ca84550ab906365a88b5d15b6063459944558ae2480c36a857306b2549439b86590826047408f948d0056008c03c83b308aa11443a48c4e8dbf0dec602446dab021d9a16cc16d0855088e342846f024a2022098c071023d0026111813106ee3154004920f0ece4b7498f838502da1a045dd816d2d1a17f45c58aa9151a2b6c5998b5116922c54581864d0406059423641318446002416c81308a03059459a41318262002224fc6cd2d010b66a3480dd06f62764602422385b2088c220c0dd27b90b66004836b0719088e536800982da15cc2b8800928d207b406e93dd2fc62764a8b96a928864bd42098025037606a439b8659244e088c1bd8d4d0c7a1a1446042238cb21cdc20993ad0d9a1b3c6c6863c83530d645ce8b751d3a3a6c9a8844b2d021a1463d40098ae215cc0b682d906b2568462a8dbf001206a4b2880a9014e5c6c012802301161cdc277845917761d243a58da314ba231c5c587cd088106a62b8857302da0d6439b8c552b4213bc22c8bbb0e925a346d188ed05ae2e3c679822303520b72111d0511eb65a4c3e540098ae60b641ac8dbf18aa05b4004855d1775002662a85710ae605b45dd835918aa56843a4968d088e0b5c1ac8009035314040038c0b16b22d443808d94801331246b381e7171e014416b88ed083e1cdc22c82fb001208a42fe849e80130b4c0d480090a12143411186de801300246794dbf8b8e4bd4b8d449f97160fa424f42d98ae215cc0b68395072236fc62a89d72d1a171c6e182d92535370e2fe8b8b125a30fa6dfc39502da2e747bb8c3e8fff214448c87fe9b7737ac71e81751c39045e08b88c09a8b157c62240ff825e00a407f95ee822f01dc08b4c099a8a30226d7c60729893036a628daf1181259e4968c0c8fa7259c3e94db38ac22e743fa4db1879e144a6d7c05f1a111f363e68b489b471434111814a9b2f11bc21a4d9596ba2aa4561895115b5363623a85129b17008c68447158dfe57a438a483787d620dc2994d3d870a10aa63bcb9d187d2ebe1a494ec93cf31dc69e89e7175d09d633c82752b213626bb393db2cc935ee37b894900261ca26bbd63b017135ce6b998b520a135ce0bc81851df935be854906702ee3c926b6c6b10d5e0fdc33983d29ad7516c2464d67a6ea42a26b0d7090171) (ReplayFast.packedGroup 6 0x35c072850d08fd11567a08d2920290e66004800106f60e141cc83cb8fe21424919439980120dec2b892dd070a0004a34920f05e60b1a10bc7d92ce9048e00289250ae6048c10b96810a0e0f2c53242178ae6048c4c997ec81df566cabf848281231174612406d88e619dc23896f70d5d017e036805e801300041ab92eb000208c40008091042e03bc00483570676323c1638398888f1b8c42c43998ae65bfc63595a10ae6365c1cc94950976178464b43bd8d3a329210bc0ef000202441ab8565042d0b761b483bc842f10bc6354101ae3631aa077cd830001024610b800106ae157c5dd938d2ece5a1c048400980020014004944300e203bc31c968881df0024a218071000203bc0808001058e03be004800101de18c431c86292ede306a077c0092b4218c431c8435288618a4bf6846d08f25a1c223976f11da00041ab833b053e0ddc6978c491ace01440f38399171e115416e8fc73212269407790c888f32eec236c0090c6218e4314968100020d44002956e80130004004823186ae157a10bc00106a20b62004cc6b00020d4431886290c7202540b480f73021000600082170db618d40048231066e5d9c31586232e1e16949c6807300ea180c35699050d9a4eb42d28e9b312e32041a680ce874301641d196652ece284a118c217000218d436d800904620d8c19c4231ab4218ac36d85a50b52070c194970f24ce043210bc009046253ec10b83530011085e10b83a088c32ef442743f1a2ce40540be9084865f0d24563421784620024a688009000208c410b80dd04b1085e11880090002085c06f8259a88649ea10bc00118aa09641f88217067600040048231065e110c1c992c924f6510c03a83bd2e7a2e2a1f8c32f0002085c11880091a5e49ea1d0c23129f6002210bc009000208c410b432f80120cbc11894d0842f029c10b927a865f00241188c7d00121cec0008231130215cc6cb8413089a0cb49538b672d510cb662a8bba84630004b698001001208c41a983632e1e0e42118c231000200241b38c2b25ba02249078303113a05aa118c23102ba0004004873b06c65994b87938d2ece0e4419d832d07320cbca8795990ae615c423680fd020a11d40038512873311845a0432fad0e5252118c0012dc25994b8792f50ae5000611886db0002002431a833706720dec14ecdcd1ca205dc71b423180020024a7d829d001209641c28231053a00041c3832f00120d4c1cc8385067651a495382590e764b2493d94d12a0618a43188a6f2fee4fbc1de868b074209947a78a7902222a021decb5916b62d74546985915510bee215920305f6540a198c0e305010cbe004800129f600040048259053a4a9ca348387070a49eca818a6f1a950a7600082fb00120964000842b0463480ca814127aca636d472081871bcd043668582e6812f025c0b540018012000436d863504b20cc41a9810c808f371c7254001801200040238231254e51a412c8127053a519430385730ae253148e291d7113a5582156c3bd069a0d3c5b84127a54e4a0c093931f0ae60eccc0341bb8376049a118c0090002011c11882ad238a00f491280b8855b09640008390853b157c023425986c60022118d73b25064cdc39d8123024e195c04a802f053a06ec198863b07222dbc98f85730952601cc6683f1076506ee39d8367065e5bfc2b9412792c2156a057c0e5243d021e1a6834f14f1011e0008d6b0f56000600483530abe08c41c380090652011cb6d84792c4a0cb412c82d308b2035cbf188a1130e5c541c29157235e1f647a3903f234a465c0668000808f021c1188385070e51a495380090652011c96e8605015e049c5e98b5922ae46bc38791b4824f0e1c1c280af28d24a9ca2d8a6f19e206fc2b687fe815f0024194832b024d011e1188385070e51a4953945b00120ca4195916f22ae049c8d781bb028a014480d8f4722863e5c8d28033135e079c11f83eb257e02bc5ec883908b2123c023852e837729bc0df87d9207e406c1569102824f59fc173408780120ca419683530e76049c043855a824f08c41c39469254e049cb8a89872c4a17fcc9341278d0e08c41c2838728d20024194973b037621440934491a8d611fa236cac316662d6c3cd8b5c88c32cfc5a18caf168908c6004963b06a608c222ac4e52109112e0b28adc87d31a743518094875b30fc6108d5d1f8d0e865568a77155e614c555437d95960d7454c4277a61a09dc3cb42fb9eee10aa179c14901fd0a661a68c1884ef0d74bab834d1561083e39593a883531abc35886730c0504763c8846081235254679405f901a2cfa023c4ef0ae900260b68009008e0e241c181310012011c1be805f263e483c3d84087adfe0bca02fc00901be011c1c1838902da15cc05194430152009400d802327d2275c225805f0e6e4eb43668c8319761a143d8405f82da31da023c0090122011ca3480e313b2301404380470012038cbf189d9070e4a9ca34805f041e05b42b985711aa229b430397051b5e34d49f7892d180627ec24a8944810f011c00480e313b251a404380911809022e2808adc810f011c00480e3070e51a402f820f02da15cc051944301520a04012808d0d0a5c840d48737275a1964366863c808f017c0b6842b01220e3c02f820f00124e44bbc8027011a0d6439b8659008e021cb22976f0d061a041388a1b2a65)))) (q (q (ReplayFast.packedGroup 6 0x1644a43405f8082164402f80892d1e0f92044c04100be02242c8970f08e5022602f80410b2218ac3119591072a011c2d285fd2e4a1b343a786350db60e841688e9b23ae324202fc0410b06011c36c85a50b4e017c0a98c8f2b4259a424080751bda19ea02fc6350db6017cb6597792e1e0de41c182cf0ab22fa202fc0410b06164436d85a900be0e4c0538d8901120ca462d82cf06b1029e02085830b220f5202fc04100be5c9431586232b22394c2c18591008e1b6431a85a50b52169c1bb95a1090209740f880a703864e3403a847b0cf5029e31a86db067220247218df102ea388a02fc0470c56188c2d286af0bf9010608380410c461b34126874e8083041c02084cb0831010608386230d9a1d3c0208249151501062ac842f2cca5de402380a900e601d4418839900be5684093857900b200dc2d285a705765c945c98dbb09ca010405382db1cce1284455845907a639146f981751c49029e31186cd0e9e029c05497790c561b6c2d285a906ee02c4086410789760544b38863505821b6c08381c3066e1b640a881490b0e16942d485a72d5256840118481025e143c1e9807b03720b445ce8e9a820f0b040a8862b0b0e1d940e286d90c6a1b6c28881071ec2319c023805907461b6c1bf82cd05765b2c632410782a2161cb38810685830544126c385070e0aea083c6d90a221b6c2d285a7020e322c24083d90362127c02c83a31c0e343a0a8c151097507de4fd8cfe82a311b4647846d1ec207dc160815104990f967288e9b02f238da0a8c1f708da3d8416080df02a259a2160c6350db60cdc023862b0c46169435782bb0bfa0b04b9280470b4a17f45468b4905ba0f92236c1f708da18d48eb816c88db11cc0fbc4bb03ee2f9420ccc8f049a0aee023862b0c46169435785fd309107de023862b0c4616942b181f72e1e517435787670bfa0714b92841883ef18d436d81f72d960e0c16782ba83ef107c02f81270af2011c02c83a30c56188c2d286af0bfa5c945ac962d03ee11b416d884908f201145288d9d1ce511e602385a50c56188c35785fd2e4a0e6402c803700ba20742518eb488db107c19d81270af21b6436d810719162d6c58a8a8d16922ccc2728b930c921b244e18084883316945a88b5b10aa2d221f2c0591cb216ac74b400d80b20e8c2d28bb90019004e29c801285770d641bc833883ef1b6436986cd03ee0aec3c343a18b52554a1ccc5eb1c8e034c71e412780b20f941f38eae80bf59ac724404788da11e40238157275211e4023815708da529c31586230d5e011c23c846d0b4a1b34a34963f25e5011e23c8047024e0e64093804700be11e4b46968f09f9049e23c804702a6017c1ff846d0026151a023c05f008e049c23997091d26392c0c18dfc808f10641d080468833106425884191516517423c846d002618ac4bf4419ad1a017a1ccd68f0875017e1cc805f201614021eace4f1c6238021cccec508f211b43118399002625242af8938873311b43158399024e0f5454543998d9a017c393847908da0e6423c846d02da15bc2b892951c4210621ccc4732b421064315857506ee1d9a02fcec500be11e4391846d00b20e8c31986230a0e11442898d7b002615941cc8a4e8a2711e402f8153080611b42a3450788f2054c201872308da18ac36d86230b4a1b34280830b0a8e2f8400986af059607e4b1f4501aa4a11e202fc47908da18ac02f81271516004c1ead45d12fd017e23c92b90e4611b436c862307aa140c6bd936900be157c5b9405f88f2100c236862b0c461b34b28950d17c2106435797412ac6017c5c943d588f211b431586230b4a0a8cb1f86af2ef20f542b744fd9d72392a272cdd11ba605d46e744cb8c461b34b5f44bb80b20e8c319862308a2158a1d0c3a11889127e7588ddc88db11b476244798d9a4bf2239cc412cb238640be8de688db1b3475f858325f910ee6de8bf51b6a05fc70c43998d9a5a3cbc387288297019c03084ca80ef01dc0048001000a0e6439d8c8f029626f21ccc077001210ec2368399001201dc0008005191e052c57e446d81fa264221dc16d191e08f203bd6e100ed0c2e00e8063023101de185800900ee0e6639b855f0731048e06f8bf7015101de0048001000a4b142af80771392002418589d7000215cc21786570952048a1cccc9d1c990c2e03b816d09d61cecad08001051e001418597090ae215cc2ae850708766332185c009127101de00096d9001201dc09842dd86860d3c56f41bb82a20c2c7c3407780ee00244d34077837605b2004c0090b52169403b82dd13b205249539469275203740719927037211b216ec07706f6000416e839888db16942fe805907460e1c5dc975115110e660048077000251a41c288b685bb0af4919429d80ce0194418407780121b6c00082dd00ee0e0cb658cb280ef002431595d500ee00041a8835700120cec1cc8ebf2d1a05b414e43998b4a17f40e29725312e2d645a880cf176e1bfc4d642dd80025b6403b800106ae002419d836b0b4a625c4ba82dc80ef002403b89db0c56188c35583931bae1aba03bc00100121b6c311862b06f21aac35795571372100403b8399191e153c51643998012219c1bb86db0c4618ac1bc86ab00021abcaab89b9028e556a004c001053e00241cc862d0c6e1ce41c38385144238e473e8e8b108a385c4ec88710ae6) (ReplayFast.packedGroup 6 0x42348b583512c751116396835128f25c1c1ca4219852a0d8c3d1839305ca0b9c09589ba8247117c10c8123166e16742b4856b161a1bb422296e12be62cd457d8b1d16664ffc598445f8246088e1b8822287d305945664219824616742b5856904322c1c48b8b292be60dac2068b55044602ac56f4219824616742b596e106d6088c22282190dda0fa4566845f1605086658b8acf04322c5222fc347179111161b5947b08fd088ebad822287d34d344f7928f0c8622c4c058ada84470a541b895f9241e534496e8893021a28a40ea42198c861b8c127412384322cdc1f482190446048c2ce856708632d7c2188669160d10c658c934d160d0fa610c8b3702461eb4a44821916322b1c583934d10864c64183872d15221734a618b4c87b304b446642198432088c1ec83e9166a2bec214c3bb069e2a1210fc85d166a2ccc56988f711f62c3457d86ff132a190c330821f068e22d40ed835b115e22b45508b3110da216c2ff92d12e9a0f3421443e9a65a048a1ecc123044608642ce856707b222e492a873f069e2a021ecc3d90dfe4fb4a178af687b32c14a088b4a849b0f6445c92890ee20934581934d16290936c46824c87b30f6432198a5251a2c121eccb5927da2c0a19bd4810e860d1c5bf42198446048c10c85628643229c8dc88af10d2570c187d29d11060d6c22f4219a9121eb419b81930cae62dcb0a821915762b4c5508d311661086614c830f0432059490883211536111454a4219959a086456b430f95ee2b3c588830f1539064e14c83070e5a1ca42e686e107b2064c5998193160608645a443d9962a2b3c1a38193941a0f640c94337801a1eb4a44873b010e0c1cb6e8363066e1cb41c9812d07d205aa043c30706c61cb41c980870b9a098c447819316062ccc4e18b14832719840c9422384462d8a213c6572c29093e1a3843084472ce4091859d0ace088c1278b1b16124d3494788b129022a4a111c22302450f9604b950f08a1088ea4487ad16722c6c5648b0928ee491c9a641238ac6088c0914377912e2412167c3e510ba2ccc59a8b0d163a06ec928851d115a216cafb8b2e82470ddc1678b37001a16741bb82cf0aee109c5af8b5b26424bd433b98b704fe11e40b28adf0e76048c37c980688f32ab45948b19292e287c42097571046623447c8ac6884f19845af8b1916521b9cc52851d099e628445d97d521910b3e1f282cf16662cd4c5b8a8515420d3cc2c43e5837650bc5859437162d0dde5b18b390af216742bb83e516c22d745958b1b25ea62dc1318a9306ee2abca7c865104061b2445788ad02ba1f0441195c9084d0f961278459083e247c49183e516c22cac58d91a321921c0c4d9873f01a2179c2f4889912965db2127c6e30dda356a111c00d0ac616742bb824f0cae4bb497a86772c2a2fdc111424f8ac611e41278b3728f62d8c18387290902127c33786610cce309c5d38d9e893f2b7c4f98b2889030d6c23fc359296511e623c847f28f62ccc5d28643060e1cb439485cd0dc21d04457886d1672198450683d90d2911fe23f947b19222d745928707162a182c56d8285158511fe321947b060e1ca4370847f090211ac0b28ad089034c342bf8cc318de34dc90888770c3a005a23fc64309aa11fc986857f2bae1d0223fc66108f7647c0b38ace88f3158c127c59d0aee0c1c43d83630e5a0e4c2e1975b049e48dc6c04473a4a2226c3768c5c88db1ad4928406d801a19dc314863b00d906b60b281ac88cb2bc456e8b3519ca2c9a197c087065e2a4222dc09d11fd0dde1bb8b6280db01b423f4419869e106221dc39307220bfc1ac44278a3a5274084818087cb0f945b04419868e29ea1f2cb1b0a3a2caa1ecc26325dd0f561b4845a87430a341744399966209845504377869e2a4a19bc87b060e0d8c964872d0bc62e0a194caf715fe29fc9058ab485b74b3459842d18cc2498c72a42cf966a250c59c42c199f6122c69142bb9fa22f7a06cd25b001a036428b42a9a7364e8c571429d8cbe62a210fce55043e4942022c04512f629aa12ecac5162e1b7ca66424d8f92494201fc707007d087e1a3846483ef10bc09841f199d6344c93a8ba2838b2a5454f88f91539070e656848b194506ee37f8707164d06e617f8afc83630034a9341518da21ca2093c1bb1eed041e1a08a1481e30d0c15440b1821208f2053c1a701e102262ac893a80bf184c3ed405987fe1fe2023cc8513ad0106328821e801b3afc0208063001a0184023859103310036020800d00be018400d80a300b1011e0209745008e0a74027804d0096169475d8e151cea2204756405f808e0a74027804b0db2169496a854d036228bc5128a270ba23b0a02cc00d0082011c0049337087500360238041053a013c026804b0db2169400692d500b2163c0d8986a80b3010400686d925aa018c0338047112100362c2804700820a742c1806709fe0164b92804f009a5b2c0064059ae8a011c14e804f009616945158a5314c656a464440419d8a188c36680590e9e01042af40598082011c0044041808216147624041808e016431586230b4a010402f8861011202c473486a9014e3b22058c6cd10c218ac72981c50b22011c31185a52b2217f4b928b5901621d3c7648bb70722033c4b1865106b651cc9508d92816354941ab8562814f3ad46e68963084e07da044c05f0082)) (q (ReplayFast.packedGroup 6 0xd8c14a8ca105f5000e2b1841f0cf6163c2c1857902da0f540a9966f1306152c01183db000602dc8d48f9b211a4fec0424003a7fa000c9e143d582da160c035433782da01aa192c63f0dc61734b0042fd80be15042a185390b1e1cf417e830706c65b7443d839329ba04bc4dd927b0056037cb3186970ac50bf602f858302da3b1c25d806a859f1bb4a2442c18afe2a4c58d886315c10aee49482e88553133ca25835d158a24846b296e6841b19c427d41f18b9a2bfcc638974838b199468d40e7821210aa02fc08700be07c4b7080e70ab2071464c8ce30e6a00b467c84d92be636b46238cf5041a33b20e2c0e7166600b459a93a12be636b457d8b31038a2c7210fc20517dd0716203896a81cf156426c81c501ce2b2c5598ae502ca081443b87ef251e525a0e2c0e70ab229f2073c4d9241e4e8420487330ab200b4af98dad05523bc44208847251e208c96c80e70c8a0bf40e282bb041221dc10f8ac085772ac447c8ad085532adc58b8af7159e13cc585425d805a2a3a0f8c22300bf021c02f82a903e215645748a85161a529455d920b165d07c62ac81f1294a00b415d84cf04ba2b2c559868915e20594a4b86ff19dd0976a52802d0576133c16081652f62210c423880f0f520b3c19f85b90dfe0972167c40914f2299c55f42c194f62ac49058ad685772b3c55b8a811a1a2c5a0f8cb1b0afe2bd4bc188411046133ca52802d2a7a0aec08884e903e221043eb8b87178a17642dc42bba94a5e0c421880f08122dec5338c868553021c02f85592c260d4c96286d1320a35dc09842538ca61cc455f8a950b42299c337820323f9087e2d1866b0f0507c604e8bae81e30a1408896408163177c4e6405f810e156402f80f102da00b4058825315e102c60588b5d166600b45ac86ff03e20d5c58a8adb12da2b0a0f8c16d043d02c60b6802d03e2198412980b11669094e016821f06ae5a342158b47059e047c6b7870f2f5a094a10fd71b026102c6016844b2e3602c419d8357043e5e0c42387a904b9087e65b81ad174102c6225816d01622c5cbc188411046273c5a541f1967219140b68487005a15fc20481f12e3604c41ab953d043e133cbc188431082203c41187d7085a02745c38b7b12da04442f9421f98962e8a0f8c02d16c103c602f89a101e20d4c0e1cd61075903c61a9963b1eee047c9578c0e80bf16742ac821f02da0aec078805f15d200b40f88b5919ce327c37f896d189a0da40e141f1805a2bc4c5284c70551017e07882bb0b3a017c59981a3314a22f498c854c834700b459a405f805a068c5ac85650dfe2104947882f117e017c0b28b1512da2a345618343013a348202fc02d16b21bfc65a86e7099e07c4336866700be329c56c82830ace0f5465e41f1805a4e5c5ac41a3805a19840f881a3035a2a3a0f8c6610dfe629426384b8834700b465b84cf170a068c654856712b632fa078c0f115e9070e1ab88a481e32d742ce83250c8a03c469f8cc90e6a5e8c239856717620b0469182051c4e49cc331840723f903c6192857f08121554421880f01e25dd40e182b71511070e267844319862e1c2b381c3114503c665c81f11746159c0788d36864b00b45ac8d871ab6337415b8bc4857716741928465066e2bbcc5288b925122ba4154c2bb05521354267856719c10cde37f83370cde156c24c926911724a24599856588123bc469d85548ab719bc37f98a5117a22e498c92890972153658697b5165d12e620492850aaa12d60b28ace866f1bfc19b849917fe60bc6084337b14a22e494483371541119657a832516ba119459c44739ac6637428e93bf1af911962bf8b1b2eea2d3a221d41b19ad0c960168b5916c22bc4330802d0c8a2aac59a8b1715ba10240b2835d064a1af49ec42a995ca133c15443379de22a7210fc3530ab253fc1b192912cca087a043c123010e1614b7142fd96a611945558add0b46210c1048bfd10e9087eab580b8810f087c0438b36843f048c10f84b70ac50b3e2158be50261087e0918585010e0b3c2b1844305fa12d425c84a71672217410c8337114e46e410f42fd897212d417e8129094e0c4cb76872d1aaa04ac2fa83d3250610aa167c0870246158c25c84b516720b3c189872d0b9a2ccc24386430cc21a4c43f877128f611ca073cb15164a2d6447c8ac2810f048c2c2808701ce05b41e5908c81cf048c2b184b7096a12e4253808706c61e8c1c98b6308620d8c43d872d1cf6039a1e5c16515bd003600683ca877b00341de4077801a01da1f6c00d07d914be0068d388a2f00345fc4439801a10e221ac00d08690d5600683548a2700343f84507801a61f2280c00d2b09031600680c489ff0034b4b44fd801a1dca0d9c00d036502ee00680ba89cb00344f444cb801a24aa25dc00d0ec112c6006976e81f3003407c44a3801a4ab204ac00d012912860069814893f0034b7a42c3801a0b0a240c00d2dfd11fe006968485ab003416a4479801a5a0a029c00d00a5117e00695a6888b003491d424d801a48b20c9c00d1335049e006863c810f048c2438563094e12e425a84b70886117c043816d0856049c0c98d73168e35bc5cf826f115e2c14581886d0e1e190cc644193a8f6064a043c45f0246158c25b84b50972129c1268313088a021a22fc1230ac6161422f816d0afe423222fc44321a218947a48177030a) (q (ReplayFast.packedGroup 6 0x84c1e68c9317f604b4a7041058c9e30f2068c349069e2af4a528b4280a7014c17640adad0e004c8ff400f801e4284056902b020a44fc09c804301a204747f0814f03da62749d48f1f017e035c89d80311ee20fac0b0912d070a44940ba945b0236418401580eb04be281c62984590fba1e748a395bd08c236e20bac29f058a085a0b0c00f2142034408e8fe1313a07b478f817f2d72418208ec161225a04740c38f1e823b0584896800f21420344082913f015a40ac2209125055603b450382b90f322f5408e4161801e42841c280ad205603b48928a070f3e1f949ab90e1001e42840688385015a0deca348b7d05cd041600790a1015a40ac0688e7d02ae058489293a903324a9c89d80d701ba3dc478f84cb1fc203b4503879d0f1a5a64082914482c3034400790a102ae4a9c183854e827b35a42e2410581a21164b8087dc801f0584830813d227e5a3c082800e82c304f489f819101a239f40ae8c3b171259bc0118977099504f68a28519032203448a181611e3e30ec09e8185225a00249b880c482c3450c8a280d1020a41845c48179191e44b481580092d1a44ec1b084ef09e244dc73e851902c22f94396416182c2145c038847882c316fc23a9582820b450c068950f09d604147f08183225a031606287490abd04f678f90a1001e30ec0c29221225902ee23880ba815b03440a480ad275244ea07ad1bb2dd903360098160815b03d47f0814901a25e8478f80ad224a0e140c3912c815b052406897a11e3e276406b8f7100fe4a9c0ba80cd027a1e2c056413d81ea3f8417780d128d21f849ab90e1027a44b41bd914304622baa09ec13d06760bbc155838d05c60bd20bac4590fba4514b64850d261d04ee20080e881a3450c13a902b0af20c1489f85910b1e323c850913b1fc2034409d831505d23dc40ba8505226e0f7c00587ae862b0c1489f859104ea40ac64784ef2cfa31220bad0a104ea40ac0a6817529ba4182182c2752056012c28c830500bd09d68a18275227616148a2427586aa0c5413a91430616017a1aac3151cfa12ea18ac2752142003c18a913f2286160c8a243159fc209d485080d1228614641f595a100be3dc402791370fba0722189c07b03ae0f441cb8888860b161c8a242e9991e568400742e385c6118213ad1450b0e450a0ffc1ff144508e60cb819500f907ee29c823926361b3cb6f872d04ea0ba429c82390e5a07ec98d86cf2dbe0c5402f8a7109e50ba629c82390e5a0e2429c82390e5a1ac425e84bf0b1a119c18942758d6212f425f8312847300b40a185630a720b5411c85f90bf617bc5049489024612fc5388313025609d216ac4af318909d66ab815b2ee20f4a11cc1430b9a238c47888fd126a240a0c0c6570cee12c497a4143828608e422b85f90bf612dc21386572dde4bb429d853f024601c429c871d0e4612ec4cb84ff0b0609d446085d728ba0ed20a1c307028608e429b8591132d050e031804d0042012c11c8457096e195c0a1853705d2265cb58871d052a0a3408f858306aa175a0a1c049047212dc44692c1003a008402584570cae107c97686870af21c2c391871f0602167407c96b107ca050c16a84ef030220dc38d423984720c1429e42d58e3e007401084dd05aa4c7c2bb430584724b04026804b08ae12dc21396ef0a3214e4b5684b305d20d6c1418295051a237c48e87d1068e26dc41688e9121623c469688f48473115cb7784b70a7617ec29f81230a725ab403892ed08f21c7406f84ff072a5b74182922b04720ba2091c1230b3d14feb778a49148e048a29dca090a76613422b84b7004214f42c896b12eed14f618385368a77115c2fc85fb0a76291429e85392d5a0e04259453dabc214ee22b871d0e3e282429bc04b009a2e0222bc4b7315e307422b84530a76282429b453b80c601940338e8e8a6f62bc25b84570b3e150460e84530cae11341d98027272113ee62c8c79138631a222bc457096e13ea22bc4b70cae1aa4c5785430a821acc13e80211d1e0ecc22b44fbb15e13ecb77812289f70e249e244f38e5a0e242cf44c78d061d9a25cc3f51605128e02f859888e74dac27f40878b0e160c043422b8ca24f54b8b822a88cf012c889446586a661c2163c01328f50696163836b2baa61a414682ff028e06921e2d4c72562119c251428f868e4844102874706464a3c1e242878bbe1bfc143828f06b626a44ca444b805a136400096e284db133c1364443a59a2d4221dc559096e61344cb97770d6219ccb5883fd004e180c03980a2880f09e495883690bfe567c0e9821310d6095a1eac6550e6e1564c2684b1132d0bee5388a330d5d0bde29e80130a7e28e2160c48f10790ae609b96c505ed0aa6383927909aa4b1a123c701146d0866002830d28f61c9c29f8d7e8017031c22e800a810b000c042805f014314dc29d8a32810b017c2c78d4b000614dc04282fd0e7a0bec2b1984d0ce60284c26862d097619cc32e85190e7a10ec1ad821905de0bfc3e482c10e2a2cd458b8aab05522b7210cc395060a0d6415c8929048e144a050c29506c60864bad927b021a4a0c9f180fd014200ba182c39513da0d6217dd2f50ac50216995827906060c1453880850d62564c02f425b9a96096a05bc58300bd021613c92b106d2074c660400385fa017c39e867b0b06000ca5b9525010a4e343124085a96e) (ReplayFast.packedGroup 6 0x296c23388e90a320b0202cc039033e013c00e801b003e012402c800914b6119c00393fb13e90166031801d02320fb4031806100ca019c74680b88073018c0308059033200e40cf805902961964030806709921cdc00e801b020e11bc0b5830b07ca14043f941078072067c02c814b0cb2041c4ab801d0036119c489800704621d5202cc10700720e2c10380590b1e119a103c1070072067c030804f0096019c2c48567129e4f2c26241078072110c0cf82070786041c2c68315064e1d4a083c063003a0464083801b003a05ac1e182070fe632c4b2884a70aed0f0e103801d0036164cb2e858502d60c2c2eb420780c6018400e801b0332081c118c16b07c9081e0cf806100ce00e410388f51226018c03281072d220044c8888bb1046110cabb88d9128e23c2103c8f5033e244c031806500c2019c0839691322222e494488df270e23f2083c8fd08861da447a844330ba4eac485819f122600e4243806100ce15ac26288e92dde102c40a8914807300e408388c304620ae447a8207275615ac1c8c90b11d223f405582bf11bd081e01c810704620ae410388d10886013402483c307210ae648e864300c6018403280670ad2159cb4888fd251a23a2103c231123a041c01c806300c2019403388fd040e15a42b39691297a23a2103c01b003a110c024804d04ae098c0b588fd007208c42c4858511ea0e4415c820702ca237a118c91d020e018c032806100ce08c4b4886610072006c024804b11fa52f447484a7014a238c467830b0ac6106a1c8c06300ca0184033969111ea1c1c083891d0c86121c1e9423188861da2083c19f122500e60cf8913033e018403384c9020e08c4221848700c601340248065123a5a4446f86430cc20d1c40d803914622342118c19f046215b4489891d11be23f447a8643270e491cadc4107833e121c08382071226247446882171191041e0308067033e132424383910676067c0318061009201940338913123a5a444648661042e00e44688263020d0e460cf806100ce13241f681c30886067c0318061009e00740248065023650f4a3c82812e165e141c841c3838624e2221c01d0886006c50e44438886018c030819908860e2e027804b0715076e33181da87cb006cb2e83e48887018400d80a307c90a3e0b2828e884f013c0258d1f233d0ae6027804b210641ec2789020833f110c15c81fb033e115c2ca8593084d115e221819f009e012422e858b08ad117629e82b98886067c027804b05720e2e2ca858d0a2a0e2c47a42b98572110c0cf804d0092012c22e858706fe0e046a4445d8886013c0248457a69224fa213c36111e90ae615c84268887067c1f6c06300c20662193c38509650c1625d82cc833f4cdc0cf42e9809e01249fd42c5869e23220cfc19f24f60b140cf8295064e4c0a162d4fb033f0b14b70830500c60184032806707da0cecb48890b11be109c38282e911b230c4377828506b6067a1f6c3ed084f0b14b70830500c6018403280672d22242c46f89150cce0d1cc2988c887db018c030801d00ca019c174811b1d1a08f21f2c30b08550c16182891d06a64b14368836326050c16182802d12390c1648e8305294a5b8446f88d111b22454031806100ca019c4ea9690860b0da418243d38cc21a621e6d91108850e8632098008497092c2be438b809e012c8d8925d23350dce8fc8758862b018403384ad0cb2131202cc59900c20e2c18a874d095a0162103c373040d0c5603180670b120c521c5c06100ce39e4c8696ef095a13121b0c04f009628120f2c56703c90d562b688e88643013c02585692e25081e6e0820709410c762b581e4862b50342a5425b8cf2096a188c04f009212442b74305809a0124c2d42ed809e01248cc8f9908ba469a174c04d00960c041d042e38c820e2a162c04f009a19cc2e542bf86ce0ae614a93028537198cc6541699582531455a410382060a6c0b442ab95f62b8c57b8cf715fd09d66cc8b5a84bf2ccc59a85df165d08c6024804f03ca4fc40a54217869e07120f6c789117501b68dd806c839f161c05b4173908622f4743855082cf08246c741078d0a4dea068c1e703d61a52020c3ed0a0d004667980d10e72004418e8ad5165a01040168307241e0dac5a19915154600341a39211041221dc55e40d180220c7459680d1168a00b42358b42808301045518a551686004456a834701a2190c40d8b4506d6004456a8a5516860d1c068864300822a8c40d87691689010652a8b4300222b540688643150e08140208abd063a041a020c0d114aa2d0c1b68b45150e004456a866100820d6c0b38ccd1679059e0688a5516860db45a28661150e004456a834705fe01041ad8cf302e62c7c0b38b2c82e754a419080131345004652a8b43150e00445a08173154607b40e78abc83db336464796dc839f0344b9b8b3a82e7034452a8b43150e51e455e889b115e4c640688b3b13a2098459e416188e60c42068cb3f310633cc59f8b3b150e0344016816115aa05cc45788ad2632208c3eb8b0f005a2d0c375988d157a06d4a6181110b760afc2e682ef0d8e0616bef872c82e74d745a1416199e605840b9817593ba51ec97684ba82e733cc5438a55168619441a18b3b24561baca4c935b06b64a7c59e4161957a29545438b430ca22cec0b995b281274a94049411da5a2074c2ff867f039e))))) (q (q (q (ReplayFast.packedGroup 6 0x73410a802d038e04440e58a8f14fe1a3454241cd8caa00b439b98c10cee12bc99288db04fa127c1e4860283970d247e48edb013a2bb20e3c655078a085453c8abb1566102412941b7876a089c2c88195032e0e2413e850f144649120d0cb1515862d240888fc9151906761a989a113fa58ecb32848c82770d4c09d84652c264b144b0813d039e1b44c82916b203a061c7a4416b8dce1ba43728c5e827b5494b21805e82770d4cba1836329fe0a548e291d7311a0a94afa8629037a1f343a881cf076a224cc208227151902ce37f83530cc20d8ca7f91d7027631fc59786e50bbe57b417780b32ac203f4b6b413b86a62cbc2ef83630dfe098c09d889f2d9e1c4a09dc353165e177c3728c7f23ae0804a7f83630cc21cc498c886d107616b4c6484210746121c5f386972da60b8a095c6e50dfe133c136939917ae0ddc12540df831a41ba062c2850a3a0312066c1111f6d031626685a30e121bc2056c545123246c204cc6cf078e143a04ad1d91176333c1b9407b802a19cc0b5807303bd005633984bd0029019e1a282050455013e6d681a4809b352c0e394f280970674a9b92cc806b159c049402fadba21ec1838363005e00d4025839303de0afc3969707009e1a9c0e98f50809703940a4813b21fe0ffc2ca80cc806b00bc43d830706c647141c6970703de012a017c30706c600bc01a819701c60e3405683070e5a21ec03380352e5e17040e8836325ba00bc2e1802d032e5b7464780dd01ae157c02696ed2fd2058a026c57311aa04b40db403580ce5b74017814910f60c1c3858295311a323c169807b27ce4b240e583872da62764bf48021006a013427783db0e5a357c2e18b79039e159c9e388511a0a031404c8094818b5d4c891850b227902568ab901b136a490203dc87b060e5b746478067005e05241b1829530820e3404a807b03e643fc00997e90a8e32842c8858b02c50256b6e802f029221ec1838363052a025419c85e30c6207540d0813d21fd02560a489d9009a1cb40d094da80cf0c1c1b196dd005e0a5403397e904165b9443d80a513b251a413f80d71c06536a038c32915c5019e19c8333070e352a017d6dd10f60c1c1b1838f072607bc038802f21fe004c033932b04fe35a441080fe80cf00bc1b18307071e43fc00980712dba52dc901887b072607bc033804d01be5374215406786c60c1c1c7802f21fe004c43d839303de5b748ff82812cfa4b22017c071060e0d8c1c796dd0e7600bc009845f025d00be1838363072621ec03880672dba07bc016873b024603145bc8281259209440e680fd271a157c227865b012a4a0c01740c5860e0d8c1c996dd296e0e3c901802d01be10ac0919371018a5254008406784fe019a038c87b060e0d8c1c996dd005a01e4038814d02561cb409182c12dc215c421b8010858307bc14081d30c010afe0a6807c809743fc18383ff00960e3a15cc66f3269091619e8424847346e4c524235860a51ea081c6e30c1901b624084a9030201b434b401b8036040a0e7c01b039d047600d811c816f006c05b42318036128a10cc01b0471021e00d8086810b006c042420b80360bda103c01b0431028600d80a083cb006c17e41df80360bea001c01b0005017e00d805e838f006c3ad41b7803627920d0c01b0be9067e00d85f682d7006c105414b803613f2083c01b0955029600d8a0880fb006c5054067803635fa032c01b036d018e00d86b280c3006c5394059803629c2027c01b14c1013600d8a468097006c51f4049803628ea01cc01b146500be00d802e8043006c03e401f8dc6190c92788ad10b622bc43688690b46197c2ea897b109a1c0422497c7003e03443498145080a5c7443a87b5046a06840e3401f8cbe175414e95ff0d250076c3489291965006e024804f0072006c23e88e9003600e4174401b8042007c2b8802100224eac485801b00b223a200dc01f004200440318061033200e40cf891307ea012c438804f003a006c02489530d020c440b587cd014a238c004849529560b0c38d404b8042004448e804d2756242c02c88e90d02012a02cc01f11ea067c4898039009e0912026c01f11ea067c489806300c201940339691058a1f0a025c04b0042007c01c83110ac1012e00f8021033e244c47a8039124a0fd41b040218096162c2c1803900c2006c010806706160ecc50c981080974cdc00f8039033e018c030806500ce012c48988c311ea5a449d5831d0721012e02588e911e223f40cf89130cc2007c47a804d119e238a026c01f11ea067c489803911fa647c48e804f00925bbc26d8915121617543db404b803e23d40cf8913009e01340258915314a22f445d886910b6630c48588f1238e17342e4404b803e23d40cf891311e2012cb77891d059e6442025c30b003e23d40cf89130072018400d80a511c6122c21385870e35007e0cf806300c2013c025806500ce007c48980592d22041c474814b0a2a0ae447e88f1269a4a3c45f98a5005a24520a5d337003e0c2c08388e90072013c0248bdd27f5041e00f803903c901660cf8913003e00e4031806100ca019c9d585690642242418e890b122a23a42ea82ec803f007c02c82bf0072041a00fc0590072007c083c1df1249007e9d5819f1226004448588fd11be23c432f8165099e007c1aa939b0816149c464401f8072007400d801f0092) (ReplayFast.packedGroup 6 0x3d4c1148141138a412c682907b01860242097c895039e263a091c0b1002e12dc0a58049261a15fc0b6812306b23eaa036c16d028600b42af92ed00da421a091cb1b02222b22024c12f042a005c058801f096e01240cb81950246060c3188d4b0d2e58341fe80388307060c1c0838723a1060e25b819702461ac413d96b1250649ea091d6d304b1012600b80b1042a04bc00f98b7096e1bf458d873b099e125c2d081230a3201240428087178e30b4a8e89310c9a080c2748d3312d22092024c4b70e76195c4c78997315a15dc12680a100921ac429a844d00e654c4b58414baa4a590c091401f8ef6005c058855f0002263c00f412f842a1cec00b80b1028601b42af88950ef6007e00f96432c763154655401f9636405ca33951d0c9213ea00bc14b025e007c016801703065f846d44183825e2b240a58b1b099e125c0c240179592052c326801f03062c6c0ce834b23a622bc3e0937904021874101801710222a5a0cec12f005a2b240a5864d003e060c58d8cdf1b5230b4332819d1b22068c6d396772efa27420d1c02d0b4219346d486650406068c69981a70f7e21049bc833b301253ea0d3c02d099e200441794c30b9a5b74bf394c502420ee46b8851b09e9068e39984e0833b04bc05896ef02962b240c18b1b099e125c0c2802f19bd061608881b51d66474c2dd85cd115a0bbc4118184829704bc0c1802f170d04be5ae8b1b1592007c0938b610bbe04bc6168eb316d904be2ef812f178e1decaec412f8cca177c39984cf0c82125c4fb94452aaa63fc6c288af115a09a4133931910da208c3eb885b05421a4c29489552d821f8c1a686c1025e138c38682b2825f33f49ab8718824f060c022c21515c1007e00f80950afe060c66d80b1003e196439b8ac9170e06d40228cad08261a1409381a7005a33742ef8369014e17f40b69056814f55d4ba7883f254a5eb46688445025d01160c18b1b1592007c66d8b87008a210cbcc4045a632340c0168cdc803f060c5708b1b003e2d8c3248b0908164b248e2815d0676005a00fc02f0d0a2b2458d819d03464b241b781d90bfa052c2ef801f178e06d4053951d2c763f4a00fc5df0e66267c02289b31d662efc5d48567003d052e5e28dab02963aca0d1cbc31b522d6475985d1034506766a1819d1b522d6461481a383b236820cec1d90bfa157c8da85df0295060e58d8ac913fe2a4a0b9c559211505c695491fb2f6e036a0a5d5a91b49036e26797ea81632b240a5817101622e444ff8ca28163052c0b88ac92416052c0b883a90c96133c56480db02962e1c56480b102e205cc3998183005a2f120c1c64b0b9a177c2e88bc3177e19543399575264a24bc5b68b97090e082410641738b9a060c5da817304822e5c0d194c5033a5d920d1c7851751067637b85cd298a2efc2e78bc312e2004c3924183836a645a0b9cba328b22f1a0a5cac9042a2bd43258b1b099e0ea490580dba8422f1a058cb1b15ea133c56483a92646217c41387a4812b00b41a98215012a02c458680db029615e493b89a115ca552458b86610dfe177c4ad8ab7150223bc47581b512ca27c430d814505e2124a0a5c21501622c340168cf3012a036c0a58659162e107c32085a10cc21cc437f93970dca177c5d587e7117a22e46a985210a5a14ac1d1931910d221b494480d10b5e1a4cbd38fbb090e126c402829d02e610142078451111256844f58a0105ae283a0b9c8750aa2086c26b893d1111052e679864115ca12542048173101e21b421695cf0bbe33a206dcb11016300b405889a1169602c41a9802d01b6528493b809513ce31fc10a8661029608541a9802d151e060c1018aab28f24abc562815d1bd1060e20485a10e622614437815d10ae541c6ed8ac4829700b41a9927715e102c604a821506a631fc33086870dfe1b9c0c185df0162003c0a595b72bda0a0c1ad82ef27ce0e3c059d84105c902c61a98215012a00b406d94a124ee31fc0c182870b4202cc3308731239e067453b8a951532340c20480b1043a215a0cec5a10cc21cc41328a7d30561024bda82370f01060e04a8a89030609948e78aa4830702cc10a80950dce1bfc016835318fe19840c193e7255e0a0c0ae86193142502c43f81f10d29060e04a800f06a61a1c01e836329fe0a548eb970f2ad6558407e82e7071202e2059c215012a473c059414b8dfe1cc42ef87170561036e04a821506a662340a580db238a0254059821481b715e45ea86e70dfe198439884cf272e036c5d588bb0d8a513c55f414b842a0254330814b0eb222e4944819d0345052e0168095166a0d4c8e282150d7a1afc330868706a600b4a7f91d718fe05741008a03130a102c09d8b050efa06ec94d94c5079e504c42584a5131104ee0168af0812b00b409d894119e604ec32c841f06a60854016818316b206f422c814b162a148c37386ff038e290451e8c110cde02543ac41c78a461b9c37f8731099e036c414826d04962f5c14182ef103e225c1ba84e9120a042408882cd133906f658a8b330d1a2c0a0c1c94106a600b4a528001030606de00080ac830704a48b5901d02fa060c0c3908d21a25b4c7a4406d80da15ca0ced80929fd04ee508819d039e268409e83532e8606f409d802d03424b1436786d1320a071c5728a81013a06dc7728f2d1e2a0abc56241c786a619541e292c50d9e)) (q (ReplayFast.packedGroup 6 0x42cbbc892d026e20fc1df818712ea407a0c2c01501c60e240998381070e627457e9503173a01720b1cab106ba2a52099c149002a529a089d4a52c85042e016971e81672b740168ade8133510c21c407b870e4b14198402584ee02ca00ac02500f6026400a40b3a0f205f47ff4099804a044c1c3977924ee05ea03dc10b07120e040528331308207f49aa82e4804b042c1c48381052a02cc1c391d70c520e0414a8195071209f403d960705c900560ca8113023e0e1c0998039030a05b400a838702260e0408581cf0b220e2403f8b9d258a1b44367827d032a00e446080ff0132073417281d5004a06ac1c38389181216440898b9d026e1cdc93b841d077a058a00ac0150caa05ea0c2c13302260e1cc38817b973a01fa099c11302160e1c1c48381026605ec8ea86d1016505ee1c383890216044c0ca811f0b2205b4604833103fa01fc09b816398061c3c1f84133832a047c09996e3039e2e740b687f48267017413b8f33030e3ffa089c38707120e044d1410b832a044c1398389070e042a098c2dd1521044e13c8273032a0e1c0718389026249dc0169517022604cc04a816d023e302409b84550e1e300c51185ff0bf902c6c788cd7016233220a7d517091904de0c68ac4826706541c38131023e49dca8b80e30702060c2c5875102da058a098c387022647145ce4113870e01fa085c2c9023200a40fa819c81df0d6403f40ed86ae3152075c6ff06ba3494a8440c9ab4200de8458c6b006e278c06b83692cc202d2060c5b1166502ee53d8165150900de4f18c6b1e8e05fc01b80bb053e0af4647838717e102ee0bf80370062053c06b92030236627481f802301d60e1c1c28043016a003c8ab81e7019604dc503879d257e0f6c1ce8218816f004c39440af880603a2047c3cb166d01fe00c805d019242c202ec019011e3dec0608f2f018e4594b469168803302dc0e580af270202ec8a485790712003c8b380190a3601747bd81bd205e00dc7fa80ed08820dfc797915d00fe08fcc798068817700dc0e58019016e459c28d80af22ca0fac0de902f1fea03b401982ef03a100660e59167016e02bc8b283eb037a40bc01b8ff501da04cc02180190a4202ec089810b229203bc4ae410b816e072c05793810af245ac00c84ef06fe2352077c03705de03ba05dc1bd205e00dc7fa887d0f1d00660de902f006e3fd45cc81bd205e00dc7fa813301da072c8b380b70af202bc8b283eb22d6044c14f80010e16006429840afa2d600dc0e180b70af204c408580bb22c60fcc0e59167037a40bc01b8ff501da04cc02180e50986107c05784ef0a3e50741e89161072e0c4c44483ab00421fdc0aa87952292044c077c1eb053e07749a840af816e15e405d9163015e039408581cb22ce06f481780371fea03b40998043030a05ec9ee914903ce07ac89686a722d902ee09880b70af2072c8b381bd205e00dc7fa80ed0266010c1f084f122d6042c0bd81a301ca02ec8b0820f083e120c07787fd053e20d4000870b0a61068e01b81c28217121c0e59167006e3fd4c0d84e322d210f4085413180ba3dec0e59167037a40bc01b8ff508b2061409881c922c505ee01994e70e16077a098c46922d5017602e916a81770fe405d405d816e072c098916300ba4e04047c17b0037023cb12816d2506006c9f3417ba0e656840bd8f2e8177075c0d18155004101760e59167037a40bc2bc80371d3a11c4aae80bb1e5e0fe4200981b00b904c609880b682f700dc0bd8ff48263072c0989381006e3fd423b898703b104c6b8a8130816f00dc8b580b70022073c5ba96d3091902de01b8939016e00420e8c1a3105506160e59167006e0fac1f383ef030a45948b0916d0762240421e848c839707440e580371272073c8b541cb839607420efc033257e00043c996b683a307448b441ddabb645b2005c3df001507468b581a70abe001437b8000826341cc01b8ff503a22dd207dc0fb0a25020e2c993a8806f00dc74e959501f6144cb21403783ba459c8b590b1037a40bc02181312f0e45240ef8579016e167c4d388b3087e458401b83e72e1e020c00741df826258ec0029169034f13b42af413183ba04c48b4968d22d2017c9c08010819303240d38f2e83bb3a7425d41bd837a45aa0eccc0720e50746b468c06839716448b441c7956a044457b41bd837a03f44ef816c837b06f46478ff520e62dd460380dd13a5068e8a481e3034643ba0decc8f075a30dc05c405d827213c48b0916d07c600c402181bd225a072c1d782e10ff61fdc401826b0f6616d42db85dd08b2443c0e3805c8397010c8b6916109e204e40de912d0a320f8c01881cb100620cc29898390bca1dbc06483892161072e0de912d07c600c413587b30b6a16dc2e885d308b2443ca7381c79da203047bd41bd87c600c406581e90ef21dbca7387fd10060ebc2e8826a834f030cad08f7a834745240ee922b221d067614982ca830b0f841f39163073645820c1c5912fc5050e0a7923128f614ba0a0cc8f09761442093c3010019048e2e687c6821f139c44388c481ab22bc45e846d256502460e796e280db164c02f4049821e1494274401f959206d45494017802e02c4024857f00da0244093801e812302c400b80490afe01b40b68687083e12dc091855907aa49dc21d899720fa5ddc06a939f07061a741c38c552376) (q (ReplayFast.packedGroup 6 0x22c562908b027a033458b407b812a2d7c377834d04de51dca1c8b05114e2c9c03bd1b9006a4b345a94075958a000403a8b5f0dde0d34137943924aa4b345828b2701262d4a03ac09502da022c846406b8e7a02540168001034601540358ac5162e02cc4ff8a8e80d701844698ab711ae1a345ea8bab025501860b68061096a4232030c6ff099e2f540888c9480b3000403581290159015656b8abf1696155c588401b82aa006a026c5670111011e45688bb286500e614b9854804b0fac3bf81112ce9008636e82e680370094b69801b002a01341bf8025070a47440b6401b860e0094a2d8385003600040e7848c803700940b6802100360094a2d8385012a475cb85807f055a123404193fa80430084072802528b60e1400a804700aa058401c4055808e0e14496807e808f0e14023807f012a2f02023c38500420394012945b002a0c1c01cc07f109600e2010c303004a00540108a2307e6516c1c28047007206fc0d0401b804a0e1400d4025804a03741c2837f066a05ec0128441070a009493b9516804b0e1403f8025070a53ec183830306fe005402a80592dc22e74c388655022606fc03a819924ee161c05882210d22038c0b18fb3055e415202ccf77070a53ec5ce8303032201649d4808300c201da02cc303070a53ec5ce81bf125a0c1c01280150322049442581ff033249dc02c8077814a1a2202cc58708fa003c3ea93fb14fd015600a805504ae2e743a981d30106590c7018077125900961c294fb060e0c0c1bf801501ae06640238025173a49dc08f807b3086084cacf807d00b219e4442407d973a00540c8892d0bfa04946018083014a27ea03dcb9d0e6e041c2e3892d014e01de2fe8124804b0dfc06b819900ee011c1c294fb002a02d4a8a802302360094c608b9c804b0c0c08394fb060e0bbc0129277026e24b40b581250b9a354c0584077a41e5e5ca8a4047870a01fa020c59103c900e65f981871795009e13c827d0216005407b804100720de41c1817700ee0284013815309ca051c08c9525000a3b046314027804e03dc00a9810804f09fc07b80411a025c3c00a8cb104fe5de405184170cae03dc00a8041004e042c03b85892cc6113201cc04101ee09f400a804702a600e403e83fb0806307404b807b2ef1025e020801501ee04bc023404181ee09f4085801502ee01dc2cf86a5096e5c6c34f8059008205e408a817d04fa0054085817700ee03dc2cf80590d4a12dcb8d869f008205e408a8351037a31aa020c015008e1fcc1c18a2102b603f404b804082fb297c510819282f30054085817700ee03dc2cf84b72e3658ec635417781ee46ca097d68f14bd03de09780f7002a042c0f8817706f20e0c0bc8c2b00d505e60bb835301ee005416c417781ee00540bb970f017105de07b8015021607c48b5908d02fa05e47e140f783ea0054a92805f0022042c0f88437002a042c0f880f72d1a3d24846817721a107d6a52812f8abe09e4085801500be02840018b29155a2a441018b4d0c9a04ba07bc0152d1e017c43c80152d1e017c0088015021607c4b4784370d4a1a7c07b819283e3073c03b41ef812a06a42cb9829076e10fc683408d805a00040e79643011a5b4c124848c811b00b400081cf2c86162c2c68015001e2dd48d28353070a034c4f195a12a2e5aa402886590876009c046844d2d622f4c0608999210a423c17c9066839b46cc04a813d0ab205b4a8b86208317062c0e7813d012a0cda0c5c1ef039a05b40c58bba83df03bc55941eb802a1ac20f1c05f0b3d00a6011802907b1077e001859a83bb1c1c4d541d983025e520eac6e3117622e442d877123ba24120c6c26704d24afa097cb4d0b422cdc0978b070ce20632097cb37169a2c645af812f28362bca0e8cb07294a025457b8ab512da2b320e6c659257906a604a8b0d02da12d4845418b98aa31aa077c41f31c202940c880ef014a0644c0880a5032231acc70963a82eb63840ba87ab14bd05d6c708c3281df599419640bfb1c254942cf40a5814a433c05f809b31c22e52071c095017502fe86780a5013a6384a2d8a81303e29e2052c41f0316433a03ac07500e6039407181a8803305d40e680ef021600bc183802d00321cb42e68359072a02fc0528c1516d2305c7598bcc803305d4017802d06b200620bac1cd000a57c40ba41cda5da00bc183802d06d2067c1ac947b097628d2077c02d005e03bc0e18359017d06166a3918707ba4652077c10b2dc21a1c0178307005a07342f786732dca402cc7a8519030a074454b834101dd074660f8c2d16d630045f684d312de1c1ca1541cd805e05d401681c986b205ea0c2c02f152e00b45e88b65068a03ba0bad2ed060e51ec1468305058e05d205fc1c303090066183810b072a0294017802d2fc602fc5ce801883874bb418681c3000a4bcc16382330bde05d6186800525da0a340ba84730575070e146823482871ce40a140498dea01220b8c16502e106f6510850683570dacc3441a382d62632036c58f00d9067e1c68015071d06760cf8d5e831b1ccc68b4133868e346204fc33f013d042e13f810b06f204cc0c2c02f02c300b40bd4133a5da001410381608217290c1838015071e00bc16f407b8cae113202ec017169d00560718015313a5f8ca3492a702660e1c02e838907025b5c57e950325fa06149d692c500f6) (ReplayFast.packedGroup 6 0x2cdc2b38b070ad22d8c0438b19269a4a3c45f991d06b6005c58c8ec128f62b1c088901b01f2480c7bb96d680434944457886d102e190c247960508c61b0c4b44017802e0082029c14d09fd01365ae8ac30e720dacb718127034901162478926805b4a6c09194c4802f00b40268073008a0254053801700aa014c0c5808d0399014e26786ff12da2f7c420928f104622fcc52805319a501560268045012a05b457284b501664232029c11112da273c64f402d809a01cc00b80a70dfe011404a8053005a1cf432a92b1004e1ac499f85cd03a2015403a84cf126a0df4c104075956e2b3c62b8a9c809b01140398017005a0132039d8e531c201cc02f95170322011404a8017002a52941ab816d0136020c04a809b014e01d404e80e3012e108c2d8409daf06210c423880f0f5202a404e845b09c60622054ca892eea2a3203ac0a900ea026a054ca89012e089204dc68900fd020e58a8acf150219840d64075899e1f3c9df85b080e763842c898e506ae01cc0fb83ac80e75994b4780b8808b02545698b2f002e00b4022807306b60d745428aa131362aec05686b7316e097a039c017008a029c029807500e6026c04a816d0fe608f42ac8357015901ce029802d014e011400b8075012a05b405a80ed016201cc04180ef0cfa2e340548bac816b49dc0ba842f00e501d603a9738816302540b6802d00a6026c03998e113ae03bc33e8c75188e02a61bc843a80e7025401680530ab2017c0549779161a01cc05a80b106ae06e205ac6550a69026e05f813d294a2cca041c64d0686081437281b5050a57343f687eb0f821f5c11782b50136039a022c04506b6029c04a801706f602d493b8b0d01062cbc0568ae93056529406040b586b602541bd8cc516fe49dc5868c993056482c66394a51869020e1ad837b24ee2c3405a94a501062a245c6982b175902d60c8808316ee0cfc0784045b1362a1400a8017014e00b405a8abb008a2cba05ac0ad08762cca056cb0d237a2aea029c0530b1a01b404a816d015a49dc5dd80ed18d502c66bc8cc7018202d2056c16d0201014e036809502da63840298bbb0b2a07ba03ac51903c5001e0278007001200040538b5f00fe0d1cc904007adc6029c5af8b6101aa21b43308643000e2aac1b48a8f069e1f0c2a48b270e0a01d2003ca8f16c2013c0538b4116be0d3c10b82650f8601fc243800f164e001c00a843680eb04745a9404f80ea2b14c46804f16c2198403a8ac5015a2b745af8a8f051e2cd2056d8e5151e2bc44d08b35035a2b7203ac29f009e2d8403a8b34809f2cd40538b5f0c86013c562889b069a229c95480b12bf615a405640b196be2b143778b3502662b72056cb270ad636dc5824091a7c60322035c2ff0121018e17f828d06d25eca030d7e90219016603181f304b500ee3a187450d721aec307803b0645014ea92813d2c861662025c55f00430254025868723d600b400080a7002e29540108053091e01649538cf1235101668f5816d005a0162029cacd15f602b453f4021804247ac01681b6804301ac8f5816d00961a1c016800114aa001c049812900a6005400d9469254e0dec3028021029229bc30f812480a715ec215404b94aa029c00b806b23d600b4000806102da310c37f8737211a02ec0608abb0982091432a80270dd20d6c55091b3317a4ac420387490b9a5a345988621220a012ca92920317360b4c58e80530a2901868f58ad31562029c37491eb005a0004030801680d702c452a801723d601aa058d1eb157602c456940ad8686295cc52409186d2067a022cd030472215a00bc045002e024410a8ae116722a4c15b8b1a808b02b40488044815b02445ae80ad002e03bc048806d083e085405394a50caa009c35798f10cba19cc2bf80cd17622c3463c8937043d03360d68b7b177e34ac5d140b3839e03ba056ca55002e15e420f855d01dd024600b809101dd005e10a8017015a2bb4225816d1ab205ca048c091089502c619f807e815b2bd40228b39042a02b40b2816d02e502b60228b39015a029cc78953b16362b242678bd5050a04440b892e8815b2c6c1ab80a717aa133c37397a303720424274881f2552154a00bc215002e0114565844b2b9602b405392770ab20cec0b6920f152e02c484585b114f60c6455840b1998e30d418c8b7e802f0854053802d002e5b8405895cb089615640b6920f0166030484540b598ea16cc5d640b382da177caf985fd211e059405d8aa10d422aea058c4d91566112c05396e30ad22b9c5728703050a1cd4266896d05222e32056d4a5005a63bc00088a8802f02b4a528017167102b65ae80ad3126005a056c0a70bbe2ec41a180ad06ae06e417f84f9191e06bc0878a4b06d2304a056cc792f460a146818205067a61b2053c02d014e572c04a80ad24ee00040b6808b01be2b12056c0a7012a00b4ae5873d011609740598205166a0cec562828506461fbc9479497162d029e04a80a70e7a02ca053c25d027600b40538ac5162e482c5a540a786860d5c03f40a5860e067a051d16f047e3e5a04bc16515ad022600a800e81070d0c03f407d98463d9411d8f6c80f70e145ba404d80ea1bfc04a855924ee0cec02a81a9009a05b4a0583e902e501360b6855901921cdc3ab84a70826271c0ec804d074646ecb8887e710122b6c0b78b2480eb01d4562807b02da)))) (q (q (ReplayFast.packedGroup 6 0x2a6c0068b0909ee29fa006c00d15ee02f400880b32dc22c0cbaa88ad10461bb457c9519034a071a006c0b315ee5b845819755114e47ec5668a9b0412003455a887715f500361b5873905fe003400e40bd95ee02cc37680bd1606190c57d80fd0016093c2bb8223159903f605980fd15f2647cb718b0881fb02cc05e8dad1612034c09481c72039034ea4480f4817b02cc57b80bd15f2034c5719409114e4aa40058afb00e6349cbd8815d159a0394c46812881a702ccb7080d3161102f605996e116122bdc07e8ae3096e62dc01380bc81fb00645828af70166514457f40fb8c8622bc453886d23724b343af991105722c041ad8af9023a2a6a069c027316e12dc57b80bd953622d4566988d06c60a540e380d3017a3d3a07ac0fb0cc2017c37f86e324a2229c8dc926906b603d207dc05f0dfe2ccca178b1481f32a7c1308b2281ef2a8454e8105153100ee0b29939248e00ea07ad869051a0bfc1738c8f18c103cea4480e081e30c1c1b4819f1486025a070c00528f60c041468013060a069c76040aba93a24cc84e40a386f2003a00ed58f05fe0a3400e96d8812319d42bb407b86d60092034d2890ee210ca030c6e324a2229c954806102662cc42238afa80c32b642238acc80bf001c5ac4025a41e4c7c0128b330ed2073c01292dd1a2a5e5c5548b5116062c94048916f1f2e090c1e0990080a30e4c396840126bd00ce18390ff25fa054417381e103e60bca012cd1507ea00cc028823100be00946354051a9a2005400797971a2a0fd402892dd00c2028c0e7876880c32a5c54f8aa71542232c0558a9a806700cc07840259a2a0fd403481e3004a00ce030816c804b34541fa806903c603740e7801500660384072807b17a6345439c81950ece0e94bbb80250365038696e8d15028e039c08b403396ea050c01940699a2a0fd42c680f11a2a4b74b2480e12f2e25340c2858d039e15e424291af211640fc502806930f503c668a83f501e2017c2cf9767302103c668a83f500be4b740a384eb02da5d6c4d3832b0219018696e8d152eb60a5403094d080a30144a8a805e817b02f49f183388083010497e402b82da15fc84540238056008c0968be281df012c8d940ed8b2246ca073c2bd003503964f19517177502f610880bc81ab106406a40e383361ee41af40df8016165a00bc0170391035e00b832e811f005c04740d5802e04c2069c0170295033e00b8274819b005c63940c9802e10c2063c0171765031600b8b9c8187005cbab40bf802e033a05dc01713c102e600b840c816b005c59440b3802e2c1a058c01716bd02be00b8b36815b005c58c40a9802e2d8a053c01715bd027600b8b548137005c5ad4097802e0d6204ac017158d023600b8af28117005c5484089802e2d32043c0170df9020e0f485ec80eb243c5984073802e158a02bc157015d013e00b8aac806700cc02b804f16b1015e6d6801700ae2c2c0198b151632190c37196e30ad62c342f88af680af00cc02b96e300d3005c2bc85692dd22c745928e331651015eb718033039e147427786e700ae01541fa91ae80af1474277836725ba5e5cafd81cf235e12e427791af07ea0f5ca028b5080ab005c5ad872f162a2b6c9d08dad2be606945818b2516a203145614033806619d4c2698cf00aa015c5858ae5276a2c3202bc055115219d4c2698cf039e015c57394591639015e28e8703235e162435883250d5d015633a984d319e2c9c58b8af10dda4e9459a4033802e633c5948b1916be19d4c268af3166e506c5a64031802e158c013800b0b2e1ac428c85cd055600c4afc8017001600c468a835b28765d2cc67816d211a023c0608643006605944f78ace8067005c04788fb11ee2b4c5508b31068e25cc0ed807f15760b1c0454031802e002c018816d211a023c2bf866d00662b4c1a383bb011607ec060864305a2395440d835b115e229c550886d2372047416d4033802e023c1378299068e522456e868d159d00c600b8459006200cc02a8431082a4a3202acb1b002e2d8c4f78651152500ce00b85390e1600c439d800b09de15e411891b3236201b42b191a900e6107c1f5901d027e14cc41c808901a620dc3478033297a27bc58d4033802e04fc019891b163206340888aad28f22b1a018c73b001600c429c8231236601b45868073231603d4180801a80632cd40188b3880a34ebca8a859e804b2de40f0400b801605b42b48567004a2ce457d8031005e2cd2018c01708522cda012c017001605742b48567004a2d8c583805514b22d7a012c5690ace214c012927f08d64a3c45894450ace2d2457f81fb27da2d2a012cb090816155494788b12a562a4a005c017004a15a42b3808709de15e484580c91f2e40fc02880f3006201a42c5800b235e015c47b891f11ca61ec346897880d3005c2778087004a40fc84580f301923e5c2bc90cf018658c409a92fe8017422c0798ec109de15e42c6858b01ba46948d780c707d601a409c963d0f3a4f4400581d7232e01ccc14819511c101ce00b814b01f65652018c017010e422c07980c900a231ac4f18f470b1a162c018817f135e46948d7801500fe0fac09c800f27a2079c5f29156804b005c04384850b1a005400785030a1213bc2bc80732406006c8d280d3235e455c064901b03ce05140288033004901ce760851280ab07ec00b853916b6) (q (ReplayFast.packedGroup 6 0x481c0788498806b026c29c800b04620644060809e80675224592829f01362b6c54694f9114e46e402680f10e0e5ef45544031805e00441118b5d16b262345618a8d01360d34a3a88ad104623e459288af26322ccc346800d006a2d446fd8b48804b0dac00440138026067a00fc0310161004e1b1837901aa01fa004c01f002600940298307033e00241c9401f803e004c26392dd0065007e01280090149004e00996d1014a0c1c36880b680271da4012804b0a0602940128011263e4b740099495060e0142009c013070a4a9ca3493cc802b078417580b708e5002601380150676002402f803d003e015c321805900ce21fc3b8874480cf00545ab8159007a190c13186950b9e2d3a02cc00900be00f419d8015003e015c321838304c6016445788a710da46e47dd83cd259a173459180130e59016668e803c80af2d445ae92cd11721dc44c5401f8012017c01e888f003e002402f803d0022098c19d805700b21d1445788a710da46e414d8fbb322200342e694c5005e2b4202cc02f15b5015e18b800900be00540778097058e15c200fc00900be00f400a80ef04c62d3c375802f15c22a4c033801f01c215c2004c00901dd0056077801500131c2c004401586f2131cb70805f06f24b741c1801500ae004c30b92dd029a0a8c07f40578e5a07f4b97828080a7548c021c58b01d9007600e80a8806f1b8c00c80030dfe50e48d9942f00162c2a007c015001e189c317922f2365003e7608043001e114c02b8019001e2bc43718037000601fc1bd802515ea50e41378ae705aa0032021c037002a010c25b88b3085e0392021c0dd0b2e037ca8b809925ea024201bc58b2365003e00c800300a6010c00a85950d6212240ab833b083e003c0cb837b006e0864074916f03f2447c881823b01c6059407b4053883e053c20f8053085e3d1a029c07f02fe5cd484540438032000c8d78015001e0644343833b29be22bc458880f0f4e366cb7d80530212323c81f80e72a3e063c021806f22ae032c9bf40538032000ca6f88a72552107c9c4815d01c900c65b08031164e000cc8f8b16806307ec59a8b6116961924a22928d114e01dc006400380622cd40578003161a2c74a288b2e8063000c0578b350dc600c401a93b9161a2cc4457931902be2cba018cb0d015e000ca0488af101e107c01880531509000e0578ae900f6000c02c8567112901660018b3516721bfc25b86e3001a0164042859f0a320284c578c8d27d9016600684b70cae016400a984d04f619e4bbb955d1542161c58693fb116a35b45698087073e06c202cc059002a613202cc00d096e19e433995152472002c9fd4003967212dc32b8b3500b2000c0068577283a3b1c0ef93fb01b21eeca8a400387462c7459a86ff096e1b8c99085cd000601e42cf85190e222c3444f8897263246e440392cd0eb23c0459886090cde0ee4a0185ff154901e600a92f48007073c0018591161a01e44984059963a0164c03888b000616440c08b0d00f3147475e4059963a2ce425b800d0aee4e3c0ef88bb10b601642e681ea80b3471c5864057869e29f2029c487095e47d4006404595622b5c7598a7a806f09e424486b1316e4ac40ca81972a2e08640c1805700b2330401b836502d900f603c8045039600f419f802f014d011601e805300f2004c05a801901160d6c00e80a90136644405188b9019e472c1b280b2807b014c04a8081009e070c01e80cf014500f604a8045007a3142022c0950102013c0e18015019e003a01ec26301720074040804f0386026c008805306b601e4054808b007a09c432385472016173466580450e0a0034016809c817301e4029835b003a02a429c80b5005e029c066816f015d02061b48053805e029c03c801d01520c1c0cf833b002602d438380810da21b5c141935500a6173417580b92ab2013a05cc1c100f20c1c0cf8013016a006404d801d0152074c04e888324c222ecc88408180f20c1c0cf801305ce051c0408a350129020600e80a900f20c1c0cf801305ca070405a8707067600641428425009e074c044809d003a02a4383809b0e621684379928110ca54bc0564079803a02a4040809d0e0a01e41ad830702a2022400c82e501360704940926111764aca03cd0ff017a0ff42e68079003a02a4040809d0e0a168c398802f060e51ec97e80a7012a02b436586e1050a11fc08880b91fee3fe40f084df038221ca05ec01d0152020404e8705003200bc183947b21fe029c0a880950c0207cc18480b986d2013c00e8951015102ceae680a6810300bc044947b012a007405480a7060e4bf4045808106b63344061403386d60c1c0198392803b0dac03d8011016621b400e809b25ba0a9c04e800d091e0e8404440b38166029c42180ad015e4d346ba800c8167210c05780b3270e02d2059c0af108602cc2b698eb001902ce18b808f09a1011ebe9809c803b1a1c05c400d808e007400680bd01662bdc07d8b0913622be4c468ab50ae604a4025946681f702f40068367311a00bc038c0010ed1011e02380191605011e57b8b0516060034023960b1611011e05e8bd5002202cc00e800d062e239c47286ff287e1ef402381d510b61d64482866f083e0c6c038401d81661bb457b400d95ee003490780b3159a2c2400e8b0500322c0cc5580fb2ea9007605986ff285e2bea006c0b3159a) (ReplayFast.packedGroup 6 0x4003c05d16710006008801d06d601240048007000200842ea803d008a2ae40818aba808b0124010836b0012001c008801d2d4a111c006403d80420074024836b0012001c0d581c112f5008601082a70019009655c8a9f00c62c8a010c01d00920dac00480070dc6009492888af10da0004008864308b20a6c12a85cd004200ec3e283b92ffa018201dcabb1662018c5504021803a09940108a8480030074024836b0012001c37180110c86009401d800d007a000492888af10da09542ea8ad916622a9c1a0816680030a7c1b5800900020db201ec29f06d60024000958e80770a7c1b5800900021daa01bc01d15a20d0455c403180c62c4a00bc017311a00c456980d5003a62340ee826f00d22b4443f88b9259a2b64c4f80630b9a2a5c337939715ba00644628a7a8063007401880cd00762a84075881b008a2cd2018c01d068e00c400c80370bb600743ae94fd166900de00b8063003a00ec5984031802e007401883470f8600ec0798b1c8063005c00e800700d61b8c37f833b14d1005e00e80170dde00c401b803d018e2b4c3a18a17115e2a8498c9575150a1734a618b2e808b190c00c403d807a007400b86ef006203142ed8742807b2cc401bc031003a005c3779439006e03143a18069114e22e495492cd24fe00f403a801d0dde03143a188af26320034aba85cd254a2a0ca618b20807b007437780c50e8622bc98c803d142e29dcc5385cd29862a9201ec01d15a2627c2e680448063005c008801d007a0034018866d003a1bbc542865106963a14b4a8705166a0e6400c848f038900f600e801728ee229c8dc8047009e00f416d404f803a005ca3b88a723722c7496692790cde0e62023c01d002e51dc45391b925520d34377943924fe4b340ae92c9008e00f407c8a830cde152401781ba808f4b34553877d293d00f6049802f000100de00e8031869a09ba00bc0d7157600740088abf26ba229c8dc86eb002e2b14018943904de4b3455c800d254a2b02018ca9500322afc00e86430cde1bac9ae88f3115e2ae44368a7904ca231414d85cd0b9e05a200bc017003a1bfc53c8031152a19bc2a44031803a1bfc13089ad158100b63e8801d803a00f405886ff00a21d6401680a700ce00dc45e93190116009c02380310b9a530c0444047808e013c005806d2365013e02b8037007a014c027808b004e00b40538363053e0a5439d88bf0eea011c00080590daa050202cc011090e1cec02c83390c6210d42de858080b30a7c63697671a2201f202bc29f007a015c000802d014e0d8c8b84057805a029c1b18047001645c2029c08b005a029c130809d117a4c6401e80b1311a02546fd8088806f00b405382951176216c45e8869007a02c401b836f04c20274be581c105ca0bbcc4697c70dd2025201bc8bd10da011c01e801d009e022c46285cd00a6531401b402d9172472c45e886d003a00f405886ff062e0164057805f00ae013c06189c10d8e1c84006808b008e00f4462802d00a5017e0578059062e22e48e59289003a00f405886ff00ae013c06189c10d8e1c8400680ad003a5e0c18f808d006a004202bc05700b20c5c45c91cb117a21a401e80b1003a0da4038809500c661a404e81c1301a022202cc317011d0146023801d0cde19b4333804f001a4a9404e4047815a00740288667013a19bc02795750b9a011c0ae92c9014e184405a803d01621cc48e39543112e46e40324051803a014400680b5271e22e49449901015d0146028808d003a02d446780ae80a302d401e80b1015a147400e80af24f20aa445d83b910b6471c2e697e700a60142023c05f014e011c45c91cb00de0a1419f805880df011c45d885b016a00f4058809500de02d402388bb1046216c02f8077013a00f405885d1011101de14680a7003a00f405886ff015a471c2e69575009e30bc19d80aa80e30a1405d832280df471c0564067b11a025202fc363008e00f405880b5117602b442d882f213a51f417781212a05011e00e803d01621bfc02380a7259a1d6404e866f04c2013a023c065008e0c5c02f80c480cb0a1404a805f803a00f405886ff2f7a013c96680630139011e02387eb00b30c8c02bc2050115011e05a801d007a02c437f9559009e02b442d803d0162007439886e7099a471ca548046806f03240574035804e00d40264023806e008a007c00f0045015634380d28007000c01140198032008a013c0270045014e34380be80a34c84011404db09a008a025d8b700450126b708022807324c401140358cee008a019c673004500c63588022804b00941b88008804b0094111836700e100961b394f52879007e00f805e80472c54012809b0dda008c37d8a8c804700c45ae80250136229c8fd80330e0e1c1437f8b2516a22d6418380f31586248455483690bfe55d40e9867f0072008c1fb8a7504260192019c03116ba026ca178b32804b2b6c0188b5d121a2444012809b311a2a34561865123a60d2c45788ad114e22c498c87c1104646e43ba92cd16a20984554866f0406615c3ac822d0d7e01245a48bdb074e530c041937880632ccc04d86ed054e00349a6928f11625204546401380260e52012c01101361bb4018802516b201545ae803301ea2b0a019c09b15b600943768b5900aa2d7437f896d1665009604d8adb068e00cc5618285022200d4592802516ba))) (q (ReplayFast.packedGroup 4 0x2adcb4a834b150100260008005003e002c004400f8002004400e400b80020074005833b001e000c137800d006a00460398022801f32bc00e400bb11a1bfc14f801d0dc600040dc8109001e0154005880b115e22b44538869104646e4a4e926b15a20d6c1ae986930060092007c1b9311a0bfc000801d0006004c03f94390086003caca8347039e00a4568400bb11a2b3c00e8a8109ee0d1454e82470061002600e988d15c20d1cc468ae105fe2c6c00e8b39099e247c491829f000215e4a5888af114e05b4bd1802b15261f0443692a901b65f64bc081711c72419c0e7806d00e6194410286150822103c006828b051200e4840876d01a2326c3ef881905ea016c24e4005805e000400e800b000a0024020802a8013002c0b68005053e002400e801900222cbc5698b0d288a22d445788a7007621a48dc85cf061d004600e80190cc211ec000801d15a20594020908a8017002400e80190c86002c0038011003a2cbc5698b0d163a168401f4011805a007400c8011006e2b4458587a1050a05c445340118cc20074383991f09aa49e456781ed1621002e00e8ac9156e2ae4c8f8aba80130004a448539003a002c14c823100fe06540cb801b06f6067405b872d03e61b2c00a40018002005c59c8009311a000400b8a9315c20a3c00e4009802e) (q (ReplayFast.packedGroup 2 0xe000801d000a007c00480270006001c37f800b001e012c01a804d153a003432e80332e52102c58988b90b4627e4540400f8002001400f8009001e001a005c6ff285e0072004c00b000f0024003400b8016002455d8001000a007c00e86610c860d34b4a400b8cc20004002801f0dfe00743218009285e) (ReplayFast.packedGroup 0 0x1807b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35076 : (runProg 6 (evenMask 217) (s35076,get4 s35076 0) p35076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h114 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35076 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7147,(R u1 Z5 1)⟩,⟨Z1023,(R Z4555 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R Z5275 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2715 u114 114),(R Z6158 u47 47),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3828,(R (R Z7387 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1231 u86 86),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2027,(R Z5403 u114 114),Z2027,Z2027⟩,⟨(R u117 Z2846 117),Z6498,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z7562 u46 46),(R u65 Z428 65)⟩,⟨(R u91 Z1424 91),(R (R Z5007 u15 15) u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2220,(R Z5695 u114 114),Z2220,Z2220⟩,⟨(R u57 Z3001 57),Z6785,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4274 u106 106),(R (R Z7807 u64 64) u128 128),(R u14 Z663 14)⟩,⟨(R u96 Z1640 96),(R Z5108 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5830 u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3357,Z7009,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7184 u46 46),(R u65 Z27 65)⟩,⟨Z1087,(R Z4590 u109 109),Z1087,Z1087⟩,⟨Z1925,(R Z5302 u114 114),Z1925,Z1925⟩,⟨(R u117 Z2737 117),Z6254,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z258,Z3863,(R (R Z7433 u64 64) u128 128),Z258⟩,⟨Z1290,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1290,Z1290⟩,⟨Z2055,Z5529,Z2055,Z2055⟩,⟨Z2897,Z6578,Z2897,Z2897⟩⟩,⟨⟨Z493,(R (R Z4118 u15 15) u79 79),(R (R Z7632 u64 64) u128 128),Z493⟩,⟨Z1471,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1471,Z1471⟩,⟨Z2248,(R Z5730 u109 109),Z2248,Z2248⟩,⟨Z3094,Z6829,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z823 1),Z4302,Z7835,(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5154 u86 86) u106 106),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5865,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,Z7048,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1141,(R Z4635 u109 109),Z1141,Z1141⟩,⟨Z1964,Z5352,Z1964,Z1964⟩,⟨(R u53 Z2754 53),Z6310,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,Z7474,(R u4 Z335 4)⟩,⟨Z1328,(R (R Z4947 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2077,Z5557,Z2077,Z2077⟩,⟨(R u57 Z2922 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4157 u86 86) u109 109),(R Z7683 u46 46),(R u4 Z563 4)⟩,⟨Z1507,(R (R Z5039 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2285,(R Z5770 u106 106),Z2285,Z2285⟩,⟨(R Z3180 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z917,Z4410,Z917,Z917⟩,⟨Z1788,(R Z5188 u86 86),Z1788,Z1788⟩,⟨Z2646,Z6002,Z2646,Z2646⟩,⟨Z3531,(R Z7078 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3783,(R (R Z7342 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1181,Z4694,Z1181,Z1181⟩,⟨Z2000,(R Z5377 u106 106),Z2000,Z2000⟩,⟨(R u53 Z2808 53),(R Z6390 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4074 u15 15) u79 79),(R (R Z7511 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u91 Z1381 91),(R (R Z4978 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2145,(R Z5663 u106 106),Z2145,Z2145⟩,⟨Z2946,Z6743,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z607 14),(R Z4214 u106 106),(R (R Z7747 u64 64) u128 128),(R u14 Z607 14)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z5055 u15 15) u79 79),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5792 u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3237 u47 47),(R (R Z6958 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z982 4),Z4500,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5232,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,(R (R Z6098 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3583,(R (R Z7117 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R (R Z7157 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),(R (R Z4565 u106 106) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5282,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3833,(R Z7393 u46 46),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2032,Z5408,Z2032,Z2032⟩,⟨Z2865,(R (R Z6530 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z440,(R (R Z4103 u15 15) u79 79),(R Z7575 u47 47),Z440⟩,⟨(R u91 Z1429 91),(R (R Z5011 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2228,Z5701,Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R Z6790 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z4282 u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R u14 Z674 14) u46 46)⟩,⟨(R u96 Z1649 96),(R (R Z5128 u86 86) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2485,(R Z5838 u114 114),Z2485,Z2485⟩,⟨Z3384,Z7017,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7235 u47 47),(R u65 Z31 65)⟩,⟨Z1097,Z4606,Z1097,Z1097⟩,⟨(R Z1945 u46 46),Z5309,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),Z6270,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3874,(R (R Z7443 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1299,(R (R Z4933 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2059,Z5539,Z2059,Z2059⟩,⟨(R Z2906 u128 128),(R Z6642 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z523,(R Z4125 u86 86),(R Z7649 u47 47),Z523⟩,⟨Z1476,(R (R Z5027 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2258,Z5745,Z2258,Z2258⟩,⟨(R (R Z3101 u123 123) u128 128),Z6840,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4374,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1729,(R Z5164 u86 86),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5871,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3458,Z7057,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,Z7302,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,(R Z4674 u114 114),Z1156,Z1156⟩,⟨Z1969,Z5356,Z1969,Z1969⟩,⟨(R u53 Z2758 53),Z6330,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4052 u15 15) u79 79) u86 86),(R (R Z7482 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1335,(R (R Z4951 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2081,(R Z5565 u109 109),Z2081,Z2081⟩,⟨(R u57 Z2929 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4170 u86 86),(R (R Z7696 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u14 Z1517 14),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2291 u106 106),(R (R Z5778 u106 106) u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3203,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z940,Z4470,Z940,Z940⟩,⟨Z1796,Z5194,Z1796,Z1796⟩,⟨(R Z2663 u123 123),(R Z6018 u47 47),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3540,Z7085,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,Z7353,(R u68 Z164 68)⟩,⟨Z1192,Z4706,Z1192,Z1192⟩,⟨Z2008,(R Z5381 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2818 53),Z6410,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,(R (R Z4080 u15 15) u79 79),Z7523,Z384⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z4994 u15 15) u79 79) u109 109),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2159 u46 46),(R Z5669 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2950 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4238,(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5066 u86 86),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2433,Z5810,Z2433,Z2433⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4514 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z5254,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z6114,Z2684,Z2684⟩,⟨Z3591,(R Z7125 u47 47),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7163 u46 46),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),(R Z4573 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1891 53),(R Z5288 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),(R Z6222 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,Z7401,(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2040,Z5413,Z2040,Z2040⟩,⟨Z2878,Z6550,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4107 u15 15) u79 79),(R Z7602 u47 47),(R u14 Z459 14)⟩,⟨Z1436,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1436,Z1436⟩,⟨(R Z2238 u123 123),(R (R Z5711 u106 106) u114 114),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3073 u64 64),Z6801,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z758,(R Z4289 u114 114),Z7821,Z758⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5137 u86 86),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2493,Z5852,Z2493,Z2493⟩,⟨Z3413,(R Z7024 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3721,(R Z7262 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,Z4619,Z1102,Z1102⟩,⟨(R Z1950 u46 46),(R Z5330 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2745 117),(R Z6282 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z310,Z3878,(R (R Z7452 u64 64) u128 128),Z310⟩,⟨Z1310,(R (R Z4938 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2065,(R (R Z5543 u106 106) u109 109),Z2065,Z2065⟩,⟨(R Z2910 u128 128),(R Z6662 u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,(R Z4134 u86 86),(R Z7663 u46 46),Z546⟩,⟨Z1495,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1495,Z1495⟩,⟨Z2266,Z5750,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6853 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z873,(R Z4389 u109 109),(R (R (R Z7847 u47 47) u64 64) u128 128),Z873⟩,⟨(R Z1760 u106 106),(R (R Z5171 u86 86) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2583,Z5962,Z2583,Z2583⟩,⟨Z3486,(R Z7064 u46 46),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3761,(R (R Z7306 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1162,(R Z4679 u114 114),Z1162,Z1162⟩,⟨Z1973,(R Z5363 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2762 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4056 u15 15) u79 79),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1339,(R (R Z4970 u15 15) u79 79),Z1339,Z1339⟩,⟨(R u57 Z2091 57),(R Z5572 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2934 121),Z6732,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4182 u86 86),(R Z7723 u46 46),(R u68 Z586 68)⟩,⟨(R u96 Z1527 96),(R (R Z5047 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5782 u106 106),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3207 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4481 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,Z5206,Z1813,Z1813⟩,⟨Z2668,Z6038,Z2668,Z2668⟩,⟨Z3548,(R Z7092 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3803,Z7360,(R u68 Z168 68)⟩,⟨(R Z1208 u32 32),Z4718,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2012,(R Z5390 u109 109),Z2012,Z2012⟩,⟨(R u53 Z2822 53),(R Z6438 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7536 u47 47),(R u1 Z395 1)⟩,⟨Z1409,(R (R Z4999 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2198,(R Z5680 u109 109),Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z6769,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4246,(R (R (R Z7795 u47 47) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1592 91),(R Z5077 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2450 u79 79) u109 109),Z5816,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3331,(R (R Z6981 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1004 68),Z4534,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R Z5262 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,Z6134,Z2698,Z2698⟩,⟨Z3596,(R Z7134 u47 47),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7168 u46 46),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),(R Z4578 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1909 117),(R Z5298 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z6234,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z3859,(R (R Z7422 u64 64) u128 128),Z225⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4925 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2047,(R Z5524 u109 109),Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R (R Z6565 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4114 u15 15) u79 79),(R Z7615 u47 47),(R (R Z488 u78 78) u106 106)⟩,⟨Z1448,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1448,Z1448⟩,⟨Z2242,Z5721,Z2242,Z2242⟩,⟨(R Z3077 u64 64),Z6821,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4297,(R Z7830 u47 47),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5148 u86 86) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R Z5860 u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3424,(R Z7034 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3729,(R (R Z7282 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,(R (R Z4627 u109 109) u114 114),Z1132,Z1132⟩,⟨Z1957,(R Z5334 u114 114),Z1957,Z1957⟩,⟨(R u117 Z2750 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z330,Z3882,Z7462,Z330⟩,⟨Z1319,(R (R Z4943 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2071,(R Z5550 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2917 57),Z6682,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4149 u86 86) u106 106),(R Z7674 u46 46),(R u4 Z555 4)⟩,⟨Z1499,(R (R (R Z5035 u15 15) u79 79) u109 109),Z1499,Z1499⟩,⟨Z2274,(R (R (R Z5762 u106 106) u109 109) u114 114),Z2274,Z2274⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6866 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z4397 u114 114),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1765,(R (R Z5182 u86 86) u114 114),Z1765,Z1765⟩,⟨Z2634,Z5978,Z2634,Z2634⟩,⟨Z3503,Z7071,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R (R Z7319 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1177,(R Z4683 u114 114),Z1177,Z1177⟩,⟨Z1977,Z5372,Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6362,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4060 u15 15) u79 79),Z7502,(R u68 Z366 68)⟩,⟨(R u91 Z1372 91),(R (R Z4974 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2123 121),Z5582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z6737,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4190,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5051 u15 15) u79 79),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2388,(R Z5786 u106 106),Z2388,Z2388⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6943 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4490 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z5226,Z1817,Z1817⟩,⟨Z2673,Z6077,Z2673,Z2673⟩,⟨Z3568,(R (R Z7106 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3809,(R (R Z7369 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1217 96),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2023,(R Z5396 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2836 117),Z6486,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4090 u15 15) u79 79) u109 109),(R Z7549 u47 47),(R u65 Z421 65)⟩,⟨(R Z1418 u27 27),(R (R Z5003 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2213,(R Z5684 u109 109),Z2213,Z2213⟩,⟨(R u121 Z2976 121),(R Z6776 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z655 14),Z4265,Z7803,(R u14 Z655 14)⟩,⟨(R u96 Z1634 96),(R Z5084 u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2454,(R (R Z5824 u109 109) u114 114),Z2454,Z2454⟩,⟨Z3351,Z6999,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z1012 68),Z4550,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z5266,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2709,Z6150,Z2709,Z2709⟩,⟨Z3620,Z7140,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7148 u46 46),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R (R Z4557 u106 106) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z5276 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2716 u114 114),Z6162,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3829,(R Z7388 u46 46),(R u1 Z182 1)⟩,⟨Z1235,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1235,Z1235⟩,⟨Z2028,(R Z5404 u114 114),Z2028,Z2028⟩,⟨(R u117 Z2847 117),Z6509,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4100 u15 15) u79 79) u114 114),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5008 u15 15) u79 79),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2222,(R Z5697 u114 114),Z2222,Z2222⟩,⟨(R u57 Z3002 57),Z6787,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4275 u106 106),(R Z7808 u46 46),(R u14 Z664 14)⟩,⟨(R u96 Z1643 96),(R Z5111 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2481,(R Z5831 u109 109),Z2481,Z2481⟩,⟨Z3359,(R Z7013 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7197,(R u65 Z28 65)⟩,⟨Z1088,(R Z4598 u114 114),Z1088,Z1088⟩,⟨Z1928,Z5304,Z1928,Z1928⟩,⟨(R u117 Z2738 117),Z6258,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3866,Z7439,(R (R Z275 u78 78) u86 86)⟩,⟨Z1291,(R (R Z4930 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2056,Z5531,Z2056,Z2056⟩,⟨Z2898,Z6594,Z2898,Z2898⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4119 u15 15) u79 79),(R Z7639 u46 46),(R (R Z514 u15 15) u27 27)⟩,⟨Z1472,(R (R Z5024 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2254,(R Z5731 u109 109),Z2254,Z2254⟩,⟨Z3098,(R Z6836 u47 47),Z3098,Z3098⟩⟩,⟨⟨Z833,Z4306,(R (R Z7836 u64 64) u128 128),Z833⟩,⟨Z1712,(R (R Z5156 u86 86) u106 106),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5866,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,(R Z7050 u47 47),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R Z4637 u109 109),Z1146,Z1146⟩,⟨Z1965,(R Z5353 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2755 53),Z6314,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3898 u15 15) u79 79),(R Z7476 u47 47),(R u4 Z339 4)⟩,⟨Z1330,(R (R Z4948 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2078,Z5558,Z2078,Z2078⟩,⟨(R u57 Z2926 57),(R Z6702 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4158 u86 86) u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u14 Z1508 14),(R (R Z5040 u15 15) u79 79),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2287,(R Z5773 u106 106),Z2287,Z2287⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6878 u46 46) u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z924,Z4414,Z924,Z924⟩,⟨Z1789,(R Z5189 u86 86),Z1789,Z1789⟩,⟨Z2649,Z6006,Z2649,Z2649⟩,⟨Z3533,(R Z7079 u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,Z7343,(R u68 Z161 68)⟩,⟨Z1182,Z4696,Z1182,Z1182⟩,⟨(R Z2001 u47 47),(R Z5378 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2809 53),Z6394,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4076 u15 15) u79 79),(R Z7518 u46 46),(R u68 Z377 68)⟩,⟨(R u91 Z1384 91),(R (R Z4991 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2151,(R (R Z5664 u106 106) u109 109),Z2151,Z2151⟩,⟨(R u57 Z2947 57),(R Z6744 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z608 14),(R Z4222 u109 109),(R (R Z7753 u64 64) u128 128),(R u14 Z608 14)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5056 u15 15) u79 79),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5795 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3257,Z6965,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z984 4),Z4501,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z5233,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,(R (R Z6100 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3585,Z7118,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R Z7159 u46 46),(R u1 Z14 1)⟩,⟨(R u53 Z1041 53),(R (R Z4566 u106 106) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z5283,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6178,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3835,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2033,Z5409,Z2033,Z2033⟩,⟨Z2869,(R (R Z6532 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4104 u15 15) u79 79),(R (R Z7577 u64 64) u128 128),(R u14 Z447 14)⟩,⟨(R u96 Z1431 96),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2230,Z5702,Z2230,Z2230⟩,⟨Z3052,(R (R Z6792 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4284 u109 109),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1653 96),(R Z5129 u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2487,(R Z5839 u114 114),Z2487,Z2487⟩,⟨Z3385,(R Z7018 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R (R Z7237 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1098,Z4608,Z1098,Z1098⟩,⟨(R Z1946 u46 46),Z5310,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2742 117),Z6274,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3875,(R Z7449 u46 46),(R Z302 u15 15)⟩,⟨Z1300,(R (R Z4934 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2061,Z5540,Z2061,Z2061⟩,⟨(R Z2907 u128 128),Z6646,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4126 u86 86),Z7650,(R u91 Z529 91)⟩,⟨Z1479,(R (R Z5028 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2259,Z5746,Z2259,Z2259⟩,⟨(R Z3102 u123 123),(R Z6844 u46 46),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u65 Z849 65),Z4377,(R (R Z7842 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1734,(R (R (R Z5166 u86 86) u109 109) u114 114),Z1734,Z1734⟩,⟨Z2576,Z5872,Z2576,Z2576⟩,⟨Z3469,Z7058,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z7303 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R Z4676 u114 114),Z1158,Z1158⟩,⟨Z1970,(R Z5357 u114 114),Z1970,Z1970⟩,⟨(R u53 Z2759 53),(R Z6334 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4053 u15 15) u79 79),(R (R Z7483 u46 46) u47 47),(R u4 Z346 4)⟩,⟨Z1336,(R (R Z4967 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2082,(R Z5566 u114 114),Z2082,Z2082⟩,⟨(R u121 Z2931 121),Z6716,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4174 u86 86),(R Z7702 u47 47),(R u68 Z580 68)⟩,⟨Z1518,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1518,Z1518⟩,⟨(R Z2292 u106 106),(R Z5779 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3204,(R (R Z6883 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z948 91),(R Z4473 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1802,(R Z5200 u109 109),Z1802,Z1802⟩,⟨(R Z2665 u123 123),Z6022,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3545,Z7087,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,Z7357,(R u68 Z165 68)⟩,⟨Z1195,Z4707,Z1195,Z1195⟩,⟨Z2009,(R Z5382 u109 109),Z2009,Z2009⟩,⟨(R u53 Z2819 53),Z6418,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R (R (R Z4081 u15 15) u79 79) u106 106),(R Z7527 u46 46),Z387⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z4995 u15 15) u79 79),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2161 u46 46),(R Z5671 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4239,(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5071 u86 86),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2435,Z5812,Z2435,Z2435⟩,⟨(R Z3263 u123 123),Z6976,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4515 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5255,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,Z6122,Z2690,Z2690⟩,⟨Z3593,(R (R Z7127 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7165,(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R Z4574 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R Z5291 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2727 53),Z6226,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3841,(R Z7408 u47 47),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,Z5416,Z2042,Z2042⟩,⟨(R Z2880 u64 64),(R Z6554 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z464,(R (R Z4108 u15 15) u79 79),(R (R Z7604 u64 64) u128 128),Z464⟩,⟨(R u96 Z1438 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2239 u123 123),(R Z5716 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3074 u64 64),(R Z6802 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4290 u114 114),(R (R Z7822 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5138 u86 86) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2495,(R Z5853 u114 114),Z2495,Z2495⟩,⟨Z3417,(R (R Z7026 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,(R Z7269 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z4622 u109 109),Z1129,Z1129⟩,⟨Z1952,Z5331,Z1952,Z1952⟩,⟨(R u117 Z2747 117),Z6286,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z323,Z3879,(R Z7457 u46 46),Z323⟩,⟨Z1311,(R (R Z4940 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2066,(R (R Z5545 u106 106) u114 114),Z2066,Z2066⟩,⟨(R Z2911 u128 128),Z6666,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4141 u86 86),Z7665,(R u4 Z548 4)⟩,⟨Z1496,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1496,Z1496⟩,⟨Z2267,Z5752,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6855 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z875,Z4393,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z875⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5174 u86 86),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2585,Z5966,Z2585,Z2585⟩,⟨Z3495,(R Z7065 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3762,Z7310,(R u4 Z145 4)⟩,⟨Z1165,(R Z4680 u114 114),Z1165,Z1165⟩,⟨Z1974,Z5366,Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z6350,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4057 u15 15) u79 79),(R (R Z7488 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1340,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1340,Z1340⟩,⟨(R u57 Z2093 57),(R Z5573 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2939 121),Z6733,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4186 u86 86),(R (R Z7726 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5783 u106 106),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3208 u128 128),(R Z6928 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4482 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,Z5207,Z1814,Z1814⟩,⟨Z2670,Z6042,Z2670,Z2670⟩,⟨Z3550,Z7093,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3805,(R (R Z7361 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 Z1213 96),Z4726,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2018,(R (R Z5391 u109 109) u114 114),Z2018,Z2018⟩,⟨(R u117 Z2833 117),Z6442,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4086 u15 15) u79 79),(R (R Z7538 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1410,(R (R Z5000 u15 15) u79 79),Z1410,Z1410⟩,⟨(R Z2210 u47 47),(R (R Z5681 u109 109) u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2955 57),Z6773,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4250,(R (R Z7796 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨Z1594,(R (R Z5078 u86 86) u106 106),Z1594,Z1594⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z5817 u109 109) u114 114),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3333,Z6985,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1006 68),Z4538,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z5263,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,Z6142,Z2699,Z2699⟩,⟨Z3606,Z7135,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1077,(R Z4579 u106 106),Z1077,Z1077⟩,⟨(R u117 Z1913 117),(R Z5299 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6238,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3860,Z7428,Z228⟩,⟨(R u121 Z1279 121),(R (R Z4926 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2050,Z5525,Z2050,Z2050⟩,⟨Z2891,(R (R Z6566 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4115 u15 15) u79 79),(R (R Z7622 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1453,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1453,Z1453⟩,⟨Z2243,Z5722,Z2243,Z2243⟩,⟨(R Z3078 u64 64),(R Z6826 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4298,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u128 128),(R Z5861 u114 114),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3425,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3730,(R Z7283 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,(R Z4630 u109 109),Z1134,Z1134⟩,⟨Z1959,Z5336,Z1959,Z1959⟩,⟨(R u117 Z2751 117),Z6294,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3883,Z7463,(R Z332 u79 79)⟩,⟨Z1325,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1325,Z1325⟩,⟨Z2072,Z5552,Z2072,Z2072⟩,⟨(R u57 Z2918 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4150 u86 86) u106 106),(R (R Z7677 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1500,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1500,Z1500⟩,⟨Z2275,(R (R Z5764 u106 106) u109 109),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4398 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1771,(R Z5183 u86 86),Z1771,Z1771⟩,⟨Z2635,Z5986,Z2635,Z2635⟩,⟨Z3505,Z7072,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,Z7338,(R u4 Z156 4)⟩,⟨Z1178,(R Z4686 u114 114),Z1178,Z1178⟩,⟨Z1978,(R Z5373 u106 106),Z1978,Z1978⟩,⟨(R (R Z2805 u86 86) u114 114),Z6366,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4065 u15 15) u79 79),(R Z7508 u46 46),(R u68 Z367 68)⟩,⟨(R u91 Z1375 91),(R (R Z4975 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2125 121),Z5583,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z6738,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,Z4197,(R (R Z7732 u64 64) u128 128),Z595⟩,⟨Z1553,(R (R Z5052 u15 15) u79 79),Z1553,Z1553⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5787 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3233 u64 64),(R (R Z6945 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5227 u109 109),Z1818,Z1818⟩,⟨Z2674,Z6078,Z2674,Z2674⟩,⟨Z3569,Z7108,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3823,(R Z7379 u46 46),(R u68 Z173 68)⟩,⟨Z1218,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1218,Z1218⟩,⟨Z2024,(R Z5397 u114 114),Z2024,Z2024⟩,⟨(R u117 Z2843 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4091 u15 15) u79 79) u109 109),(R (R Z7556 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z5004 u15 15) u79 79) u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2215 u47 47),(R Z5686 u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2979 121),Z6777,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4266,(R Z7804 u46 46),(R u14 Z657 14)⟩,⟨(R u96 Z1635 96),(R Z5087 u86 86),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2472,(R (R Z5825 u109 109) u114 114),Z2472,Z2472⟩,⟨Z3352,(R (R Z7000 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1013 68),Z4551,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5267,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2710,(R Z6153 u46 46),Z2710,Z2710⟩,⟨Z3632,(R Z7141 u46 46),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7150,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R (R Z4558 u106 106) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5279 u114 114),Z1871,Z1871⟩,⟨Z2717,(R (R Z6165 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R (R Z7391 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4913 u15 15) u79 79) u86 86) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2029,(R Z5405 u114 114),Z2029,Z2029⟩,⟨(R u117 Z2848 117),Z6514,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4101 u15 15) u79 79),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5009 u15 15) u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2224,Z5698,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z6788,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4278,Z7810,(R u14 Z666 14)⟩,⟨(R u96 Z1644 96),(R Z5112 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2482,(R Z5834 u109 109),Z2482,Z2482⟩,⟨Z3373,Z7014,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R Z7199 u47 47),(R u65 Z29 65)⟩,⟨Z1090,(R Z4600 u114 114),Z1090,Z1090⟩,⟨Z1931,Z5306,Z1931,Z1931⟩,⟨(R u117 Z2739 117),Z6266,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3868,(R Z7440 u46 46),(R Z277 u86 86)⟩,⟨Z1293,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1293,Z1293⟩,⟨Z2057,Z5535,Z2057,Z2057⟩,⟨Z2901,Z6623,Z2901,Z2901⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4120 u15 15) u79 79),(R (R Z7642 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1473,(R (R Z5025 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2255,Z5734,Z2255,Z2255⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4310,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1720,(R (R Z5157 u86 86) u109 109),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5867,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3454,(R (R Z7052 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,Z7297,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R Z4638 u109 109),Z1151,Z1151⟩,⟨Z1966,Z5354,Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z6322,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4049 u15 15) u79 79) u86 86),Z7477,(R u4 Z340 4)⟩,⟨Z1331,(R (R Z4949 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2079,(R (R Z5560 u109 109) u114 114),Z2079,Z2079⟩,⟨(R u57 Z2927 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4165 u86 86) u114 114),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1509,(R (R Z5041 u15 15) u79 79),Z1509,Z1509⟩,⟨(R Z2289 u106 106),(R (R Z5774 u106 106) u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6879 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z930,Z4417,Z930,Z930⟩,⟨Z1790,(R Z5191 u86 86),Z1790,Z1790⟩,⟨(R Z2660 u123 123),Z6010,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3534,Z7080,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R Z7350 u47 47),(R u68 Z162 68)⟩,⟨Z1186,Z4698,Z1186,Z1186⟩,⟨(R Z2003 u47 47),(R Z5379 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2810 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4077 u15 15) u79 79),(R Z7519 u47 47),(R u68 Z378 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z4992 u15 15) u79 79) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2157 u46 46),(R (R Z5666 u106 106) u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2948 57),(R Z6745 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4230 u114 114),(R (R Z7758 u64 64) u128 128),(R u14 Z609 14)⟩,⟨(R u96 Z1581 96),(R Z5057 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5802 u114 114),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6968 u47 47),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z986 4),Z4502,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5234,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z6106,Z2681,Z2681⟩,⟨Z3586,Z7123,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,(R Z7160 u47 47),(R u1 Z15 1)⟩,⟨(R u53 Z1043 53),(R Z4570 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1887 53),Z5284,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2724 53),Z6206,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2036,Z5411,Z2036,Z2036⟩,⟨Z2871,Z6542,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4105 u15 15) u79 79),(R (R Z7587 u64 64) u128 128),(R u14 Z453 14)⟩,⟨(R u96 Z1433 96),(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2233,Z5704,Z2233,Z2233⟩,⟨Z3062,Z6796,Z3062,Z3062⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4285,(R (R Z7817 u64 64) u128 128),(R (R u14 Z677 14) u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5130 u86 86) u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2489,(R Z5842 u114 114),Z2489,Z2489⟩,⟨Z3386,Z7020,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R (R Z7247 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1100,Z4609,Z1100,Z1100⟩,⟨(R Z1948 u46 46),Z5312,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2743 117),(R Z6278 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3876,(R Z7450 u47 47),(R Z303 u15 15)⟩,⟨Z1302,(R (R Z4935 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2062,Z5541,Z2062,Z2062⟩,⟨Z2908,(R (R Z6650 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u91 Z535 91),(R Z4128 u86 86),(R (R Z7651 u64 64) u128 128),(R u91 Z535 91)⟩,⟨Z1481,(R (R (R Z5029 u15 15) u79 79) u109 109),Z1481,Z1481⟩,⟨Z2261,Z5748,Z2261,Z2261⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6845 u47 47),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z859,(R Z4381 u106 106),(R Z7844 u46 46),Z859⟩,⟨Z1735,(R (R Z5168 u86 86) u109 109),Z1735,Z1735⟩,⟨Z2581,Z5954,Z2581,Z2581⟩,⟨Z3471,Z7062,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,(R Z7304 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,(R Z4677 u114 114),Z1160,Z1160⟩,⟨Z1971,Z5359,Z1971,Z1971⟩,⟨(R u53 Z2760 53),(R Z6336 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4054 u15 15) u79 79),(R Z7484 u46 46),(R u4 Z347 4)⟩,⟨Z1337,(R (R Z4968 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u57 Z2086 57),Z5568,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z6725,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4177 u86 86),(R (R Z7711 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u14 Z1519 14),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2293,(R Z5780 u106 106),Z2293,Z2293⟩,⟨(R Z3205 u128 128),Z6899,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4474 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,Z5201,Z1805,Z1805⟩,⟨Z2666,(R (R Z6026 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3546,Z7090,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,(R Z7358 u46 46),(R u68 Z166 68)⟩,⟨Z1198,Z4708,Z1198,Z1198⟩,⟨Z2010,(R Z5384 u114 114),Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z6422,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7528 u47 47),(R u1 Z389 1)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z4996 u15 15) u79 79) u114 114),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2162 u46 46),(R Z5672 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2952 57),Z6764,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4242,(R (R Z7768 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1588 96),(R Z5072 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2444,Z5813,Z2444,Z2444⟩,⟨Z3317,(R Z6979 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z999 68),(R Z4522 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z5256,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2691,Z6126,Z2691,Z2691⟩,⟨Z3594,Z7128,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R Z7166 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z4576 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5292 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3854,(R (R Z7410 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4921 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2044,Z5417,Z2044,Z2044⟩,⟨(R Z2881 u64 64),(R Z6556 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z469,(R (R Z4112 u15 15) u79 79),(R Z7609 u47 47),Z469⟩,⟨(R u96 Z1439 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2240 u123 123),(R Z5719 u114 114),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3075 u64 64),(R Z6803 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4291 u114 114),(R (R Z7826 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5146 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2498,(R Z5854 u114 114),Z2498,Z2498⟩,⟨Z3420,(R (R Z7030 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3726,(R Z7275 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R (R Z4625 u109 109) u114 114),Z1130,Z1130⟩,⟨Z1954,(R Z5332 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2748 117),(R (R Z6289 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3880,(R Z7458 u47 47),(R Z328 u79 79)⟩,⟨Z1313,(R (R Z4941 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2067,(R Z5547 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2914 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4142 u86 86),(R (R Z7666 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1497,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1497,Z1497⟩,⟨Z2268,(R (R Z5755 u106 106) u114 114),Z2268,Z2268⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6861,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,Z4394,(R (R (R Z7851 u46 46) u64 64) u128 128),Z882⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5177 u86 86),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2613,Z5970,Z2613,Z2613⟩,⟨Z3498,Z7066,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3763,(R Z7317 u47 47),(R u4 Z146 4)⟩,⟨Z1167,(R Z4681 u114 114),Z1167,Z1167⟩,⟨Z1975,Z5369,Z1975,Z1975⟩,⟨(R u117 Z2781 117),Z6354,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4058 u15 15) u79 79),(R Z7498 u47 47),(R u68 Z361 68)⟩,⟨(R u91 Z1368 91),(R (R Z4972 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2095 57),(R Z5574 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z6734,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4187 u86 86),(R Z7728 u46 46),(R u68 Z589 68)⟩,⟨Z1533,(R (R Z5049 u15 15) u79 79),Z1533,Z1533⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5784 u106 106),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3209,Z6934,Z3209,Z3209⟩⟩,⟨⟨Z966,Z4486,Z966,Z966⟩,⟨Z1815,Z5224,Z1815,Z1815⟩,⟨Z2671,Z6046,Z2671,Z2671⟩,⟨Z3563,(R (R Z7094 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R Z7366 u46 46),(R u68 Z170 68)⟩,⟨Z1215,Z4730,Z1215,Z1215⟩,⟨Z2020,(R Z5393 u109 109),Z2020,Z2020⟩,⟨(R u117 Z2834 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4088 u15 15) u79 79),(R Z7543 u47 47),(R u65 Z415 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5001 u15 15) u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2211 u47 47),(R Z5682 u109 109),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u57 Z2956 57),Z6774,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4257,(R Z7800 u47 47),(R u14 Z653 14)⟩,⟨(R u91 Z1597 91),(R Z5079 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2452 u79 79),(R Z5819 u109 109),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3337,Z6990,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1008 68),Z4540,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z5264,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,Z6145,Z2700,Z2700⟩,⟨Z3610,(R (R Z7136 u64 64) u128 128),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1079,(R Z4582 u106 106),Z1079,Z1079⟩,⟨(R Z1919 u109 109),(R Z5300 u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),Z6246,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z248 14),Z3861,(R Z7430 u46 46),(R u14 Z248 14)⟩,⟨(R u121 Z1280 121),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R Z5526 u114 114),Z2052,Z2052⟩,⟨Z2892,(R (R Z6568 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4116 u15 15) u79 79),(R (R Z7626 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1469,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1469,Z1469⟩,⟨Z2245,(R (R Z5726 u109 109) u114 114),Z2245,Z2245⟩,⟨Z3092,Z6827,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z817 1),Z4299,(R (R Z7832 u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R (R Z5152 u86 86) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u128 128),(R Z5862 u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3427,(R (R Z7036 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R Z4633 u109 109),Z1135,Z1135⟩,⟨Z1961,Z5337,Z1961,Z1961⟩,⟨(R u117 Z2752 117),Z6302,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3884,(R Z7465 u47 47),(R Z333 u79 79)⟩,⟨Z1326,(R (R Z4945 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2073,Z5555,Z2073,Z2073⟩,⟨(R u57 Z2920 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4151 u86 86) u106 106),(R Z7678 u46 46),(R u4 Z560 4)⟩,⟨Z1505,(R (R Z5037 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2276,(R (R Z5765 u106 106) u109 109),Z2276,Z2276⟩,⟨Z3158,(R Z6871 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z4406,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1782,(R Z5184 u86 86),Z1782,Z1782⟩,⟨Z2639,Z5990,Z2639,Z2639⟩,⟨Z3527,Z7076,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R Z7339 u46 46),(R u4 Z158 4)⟩,⟨Z1179,(R Z4690 u114 114),Z1179,Z1179⟩,⟨Z1984,(R (R Z5374 u106 106) u109 109),Z1984,Z1984⟩,⟨Z2806,Z6370,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4066 u15 15) u79 79),(R Z7509 u47 47),(R u68 Z371 68)⟩,⟨(R u91 Z1378 91),(R (R Z4976 u15 15) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5585,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2944 121),Z6740,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,Z4198,(R (R Z7740 u64 64) u128 128),Z599⟩,⟨Z1568,(R (R Z5053 u15 15) u79 79),Z1568,Z1568⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5788 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6952,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z978 4),Z4497,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5229 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R Z6090 u47 47),Z2675,Z2675⟩,⟨Z3570,(R Z7114 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3826,(R Z7384 u46 46),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2025,Z5399,Z2025,Z2025⟩,⟨(R u117 Z2844 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4092 u15 15) u79 79) u109 109),(R Z7557 u46 46),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R (R Z5005 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2216,(R Z5693 u114 114),Z2216,Z2216⟩,⟨(R (R Z2998 u106 106) u114 114),(R (R Z6778 u64 64) u128 128),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u14 Z658 14),Z4270,(R Z7805 u47 47),(R u14 Z658 14)⟩,⟨(R u96 Z1637 96),(R Z5103 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5827 u109 109) u114 114),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3353,Z7007,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4553 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z5270 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2713 u114 114),(R Z6154 u46 46),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3633,(R Z7142 u47 47),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R (R Z7151 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u53 Z1036 53),(R Z4562 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),Z5281,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2718 u114 114),(R (R Z6166 u64 64) u128 128),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3832,(R (R Z7392 u46 46) u47 47),(R u65 Z202 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,(R Z5407 u114 114),Z2030,Z2030⟩,⟨Z2859,Z6526,Z2859,Z2859⟩⟩,⟨⟨Z436,(R (R Z4102 u15 15) u79 79),(R (R Z7566 u64 64) u128 128),Z436⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5010 u15 15) u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2226,Z5699,Z2226,Z2226⟩,⟨(R u57 Z3011 57),(R Z6789 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4281 u109 109),(R (R Z7811 u64 64) u128 128),(R u14 Z669 14)⟩,⟨(R u96 Z1646 96),(R Z5114 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2484,(R Z5836 u109 109),Z2484,Z2484⟩,⟨Z3382,(R (R Z7015 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R (R Z7201 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1093,Z4604,Z1093,Z1093⟩,⟨Z1937,Z5308,Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z6269,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3873,(R Z7441 u47 47),(R (R Z279 u78 78) u86 86)⟩,⟨Z1296,(R (R Z4932 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2058,Z5538,Z2058,Z2058⟩,⟨Z2904,(R (R Z6626 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4122 u86 86),Z7644,(R (R Z518 u15 15) u27 27)⟩,⟨Z1475,(R (R Z5026 u15 15) u79 79),Z1475,Z1475⟩,⟨Z2256,(R Z5738 u114 114),Z2256,Z2256⟩,⟨(R (R Z3100 u123 123) u128 128),Z6839,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4373,(R Z7840 u47 47),(R u65 Z843 65)⟩,⟨Z1726,(R (R Z5159 u86 86) u114 114),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5868,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,Z7053,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,Z7301,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1152,(R Z4646 u109 109),Z1152,Z1152⟩,⟨Z1968,(R Z5355 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2757 53),Z6326,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4050 u15 15) u79 79) u86 86),(R (R Z7478 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1334,(R (R Z4950 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2080,(R Z5562 u109 109),Z2080,Z2080⟩,⟨(R u57 Z2928 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4166 u86 86) u114 114),(R (R Z7687 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u14 Z1510 14),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2290 u106 106),(R (R Z5776 u106 106) u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3183 u46 46),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z938 u27 27),Z4418,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1793,(R Z5192 u86 86),Z1793,Z1793⟩,⟨(R Z2661 u123 123),(R Z6014 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3536,(R (R Z7081 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R (R Z7352 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1189,Z4702,Z1189,Z1189⟩,⟨Z2007,(R Z5380 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2817 53),Z6402,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4079 u15 15) u79 79),(R (R Z7521 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z4993 u15 15) u79 79),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2158 u46 46),(R Z5668 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2949 57),Z6746,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4237,(R (R Z7762 u64 64) u128 128),Z618⟩,⟨(R u96 Z1583 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2432,Z5809,Z2432,Z2432⟩,⟨(R (R Z3259 u123 123) u128 128),Z6969,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4510,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5250 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z6110,Z2683,Z2683⟩,⟨Z3589,(R Z7124 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R (R Z7162 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),(R Z4571 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),(R (R Z5286 u109 109) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),Z6214,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R (R Z7397 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4918 u15 15) u79 79) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,Z5412,Z2038,Z2038⟩,⟨Z2875,Z6546,Z2875,Z2875⟩⟩,⟨⟨Z456,(R (R Z4106 u15 15) u79 79),(R (R Z7596 u64 64) u128 128),Z456⟩,⟨Z1435,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1435,Z1435⟩,⟨(R Z2236 u123 123),(R Z5708 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3072,Z6798,Z3072,Z3072⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4286,(R Z7819 u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5133 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2491,Z5849,Z2491,Z2491⟩,⟨Z3412,(R (R Z7021 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7256 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1101,Z4612,Z1101,Z1101⟩,⟨(R Z1949 u46 46),Z5328,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),(R Z6280 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,Z3877,Z7451,Z304⟩,⟨Z1305,(R (R Z4936 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2064,(R Z5542 u106 106),Z2064,Z2064⟩,⟨(R Z2909 u128 128),Z6654,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4133 u86 86),(R Z7657 u47 47),(R Z541 u79 79)⟩,⟨Z1487,(R (R (R (R Z5030 u15 15) u79 79) u109 109) u114 114),Z1487,Z1487⟩,⟨Z2264,Z5749,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z864,(R Z4382 u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),Z864⟩,⟨Z1736,(R (R Z5169 u86 86) u109 109),Z1736,Z1736⟩,⟨Z2582,Z5958,Z2582,Z2582⟩,⟨Z3472,Z7063,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3760,Z7305,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R Z4678 u114 114),Z1161,Z1161⟩,⟨Z1972,Z5362,Z1972,Z1972⟩,⟨(R u53 Z2761 53),(R Z6338 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4055 u15 15) u79 79),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1338,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1338,Z1338⟩,⟨(R u57 Z2089 57),Z5571,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),(R Z6727 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4178 u86 86),(R (R Z7722 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u14 Z1520 14),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2294 u106 106),(R Z5781 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3206 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z956,Z4478,Z956,Z956⟩,⟨Z1808,Z5204,Z1808,Z1808⟩,⟨Z2667,Z6030,Z2667,Z2667⟩,⟨Z3547,(R Z7091 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R Z7359 u47 47),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),Z4714,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2011,Z5389,Z2011,Z2011⟩,⟨(R u53 Z2821 53),Z6425,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4083 u15 15) u79 79) u106 106),(R (R Z7530 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1394,(R (R Z4998 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2189,Z5676,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6768,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4243,(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1590 91),(R Z5076 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5814,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3319,Z6980,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4530 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z5259,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,Z6130,Z2697,Z2697⟩,⟨Z3595,(R Z7133 u46 46),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7167 u46 46) u47 47),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),(R Z4577 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5296,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3858,(R Z7420 u47 47),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4923 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2046,(R Z5522 u106 106),Z2046,Z2046⟩,⟨Z2882,Z6562,Z2882,Z2882⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4113 u15 15) u79 79),Z7610,(R Z487 u78 78)⟩,⟨Z1447,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨(R Z2241 u123 123),Z5720,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3076,(R (R Z6805 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u96 Z804 96),Z4294,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1659,(R Z5147 u86 86),Z1659,Z1659⟩,⟨(R Z2501 u128 128),(R Z5856 u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3422,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,(R Z7279 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1131,(R (R Z4626 u109 109) u114 114),Z1131,Z1131⟩,⟨Z1955,Z5333,Z1955,Z1955⟩,⟨(R u117 Z2749 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3881,(R (R Z7460 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1314,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1314,Z1314⟩,⟨Z2070,(R Z5548 u106 106),Z2070,Z2070⟩,⟨(R u57 Z2916 57),(R Z6678 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4144 u86 86),(R (R Z7672 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1498,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1498,Z1498⟩,⟨Z2273,(R Z5760 u106 106),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,Z4395,(R (R (R Z7852 u47 47) u64 64) u128 128),Z885⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5179 u86 86) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2623,Z5974,Z2623,Z2623⟩,⟨Z3501,(R (R Z7067 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3775,Z7318,(R u4 Z151 4)⟩,⟨Z1176,(R Z4682 u114 114),Z1176,Z1176⟩,⟨Z1976,Z5371,Z1976,Z1976⟩,⟨(R u117 Z2782 117),Z6358,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4059 u15 15) u79 79),(R (R Z7500 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u91 Z1370 91),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2100 57),(R Z5576 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z6736,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4188 u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u96 Z1539 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2320 u46 46),(R Z5785 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,Z6940,Z3211,Z3211⟩⟩,⟨⟨Z970,(R Z4489 u114 114),Z970,Z970⟩,⟨Z1816,(R Z5225 u106 106),Z1816,Z1816⟩,⟨Z2672,Z6062,Z2672,Z2672⟩,⟨Z3566,(R Z7104 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3808,(R Z7367 u47 47),(R u68 Z171 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2021,(R Z5394 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2835 117),Z6453,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4089 u15 15) u79 79) u109 109),(R (R Z7545 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R (R Z5002 u15 15) u79 79) u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2212 u47 47),(R Z5683 u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2973 121),(R Z6775 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4258,(R (R Z7802 u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R u96 Z1633 96),(R (R Z5080 u86 86) u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z5823 u109 109) u114 114),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3341,(R (R Z6991 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1010 68),Z4542,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z5265,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6146,Z2701,Z2701⟩,⟨Z3613,Z7137,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R (R Z7172 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1082,(R Z4586 u106 106),Z1082,Z1082⟩,⟨Z1924,(R Z5301 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6250,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z3862,(R Z7431 u47 47),Z251⟩,⟨Z1288,(R (R Z4928 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2053,Z5528,Z2053,Z2053⟩,⟨Z2895,Z6577,Z2895,Z2895⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4117 u15 15) u79 79),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1470,(R (R Z5022 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2247,(R Z5727 u109 109),Z2247,Z2247⟩,⟨Z3093,(R (R Z6828 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z819 1),Z4301,(R Z7833 u46 46),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R (R Z5153 u86 86) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u128 128),Z5864,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3428,Z7038,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,(R Z4634 u109 109),Z1137,Z1137⟩,⟨Z1963,Z5339,Z1963,Z1963⟩,⟨Z2753,Z6306,Z2753,Z2753⟩⟩,⟨⟨Z334,Z3885,(R (R Z7467 u64 64) u128 128),Z334⟩,⟨Z1327,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1327,Z1327⟩,⟨Z2076,Z5556,Z2076,Z2076⟩,⟨(R u57 Z2921 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4154 u86 86),(R (R Z7681 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u14 Z1506 14),(R (R Z5038 u15 15) u79 79),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2278,(R (R Z5767 u106 106) u109 109),Z2278,Z2278⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z916 u86 86) u114 114),Z4409,(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨Z1787,(R Z5186 u86 86),Z1787,Z1787⟩,⟨Z2645,Z5998,Z2645,Z2645⟩,⟨Z3530,Z7077,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3782,(R Z7340 u47 47),(R u68 Z159 68)⟩,⟨Z1180,(R Z4692 u114 114),Z1180,Z1180⟩,⟨(R Z1998 u47 47),(R (R Z5376 u106 106) u114 114),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2807 53),Z6377,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4068 u15 15) u79 79),Z7510,(R u68 Z372 68)⟩,⟨(R u91 Z1379 91),(R (R Z4977 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2138,Z5586,Z2138,Z2138⟩,⟨(R (R u121 Z2945 121) u123 123),Z6742,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u14 Z606 14),Z4206,Z7746,(R u14 Z606 14)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z5054 u15 15) u79 79),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5790 u109 109) u114 114),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6957,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z980 4),Z4498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5231,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6094,Z2677,Z2677⟩,⟨Z3581,Z7116,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3827,Z7386,(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2026,Z5402,Z2026,Z2026⟩,⟨(R u117 Z2845 117),Z6494,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4097 u15 15) u79 79) u114 114),(R (R Z7560 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2219,(R Z5694 u114 114),Z2219,Z2219⟩,⟨(R u57 Z3000 57),Z6783,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4273 u106 106),Z7806,(R u14 Z660 14)⟩,⟨(R u96 Z1638 96),(R (R Z5107 u86 86) u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5829 u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3355,(R (R Z7008 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4554 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R Z5273 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2714 u114 114),(R Z6157 u47 47),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3637,(R (R Z7144 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35076 ok35076)
