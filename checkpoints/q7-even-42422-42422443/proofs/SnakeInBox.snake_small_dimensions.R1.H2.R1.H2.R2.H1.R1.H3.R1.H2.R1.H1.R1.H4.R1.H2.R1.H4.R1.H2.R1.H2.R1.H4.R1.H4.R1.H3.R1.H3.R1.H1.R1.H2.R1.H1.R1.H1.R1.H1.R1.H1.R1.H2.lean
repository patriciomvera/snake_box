import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36099 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227961) (lf 16845553686) (lf 90117)) (node (lf 3825541159) (lf 12483354682) (lf 118757188632596) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1080950779504132126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056429) (lf 1117005965339246644) (lf 2056429) (lf 2056429))) (node (node (lf 1646745) (lf 3228009) (lf 1859806) (lf 1646745)) (node (lf 1450033) (lf 16107044869) (lf 990899680496353306) (lf 1450033)) (node (lf 5704933443) (lf 918829986595848236) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856689) (lf 1035945568885194806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 1105948) (lf 107761535320076) (lf 1812127763)) (node (lf 103916399648923) (lf 139646432804892) (lf 101166210285606) (lf 103916399648923)) (node (lf 136903762043033) (lf 15435874348) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 123158993305676) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025421) (lf 1035923580733145134) (lf 990910674807488526) (lf 33537051025421)) (node (lf 127008023060679) (lf 139646433132572) (lf 12616974396) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 1035923578652622894) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 9372026971011221946454) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3342661) (lf 138003608813606) (lf 1204359)) (node (lf 15637815465) (lf 1026932874152804428) (lf 8560036930209727168534) (lf 15637815465)) (node (lf 131405666967751) (lf 7600896314765679738910) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194637) (lf 1144031961552699444) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 666609714825691148) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 1080989263820882020) (lf 7674638258362913259556) (lf 3959873587)) (node (lf 1761367) (lf 123151745187884) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1135043453861691446) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 963857187447488517) (lf 81373390077966) (lf 83418980732527781374738436)) (node (lf 68723570810909) (lf 125351036878876) (lf 14765309990) (lf 68723570810909)) (node (lf 123710025162959) (lf 837765192095268910) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905641107641) (lf 117661569302606) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14966579355) (lf 117653515960325) (lf 7231862348601457147924) (lf 14966579355)) (node (lf 7047028805) (lf 1026943867054456860) (lf 1044957171957956668) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 8486511175887282241582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178773) (lf 138553901154406) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3391829) (lf 12617277500) (lf 1351813)) (node (lf 26941055082509) (lf 1144027564110495822) (lf 122055857520662) (lf 26941055082509)) (node (lf 53331750412365) (lf 963857187447930910) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 1080990361923141684) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 6789140486433576091660) (lf 81605370723237347941498886)) (node (lf 93091568025196665124454420) (lf 1135043454465704056) (lf 999902482375606308) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 1026922976333217836) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 1008908577555513402) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 112159112134700) (lf 990883187016384526) (lf 963857191810515078)) (node (lf 1548473) (lf 102260219002908) (lf 7674728336952530599984) (lf 1548473)) (node (lf 193520556769360) (lf 963865983540707374) (lf 193520556769360) (lf 193520556769360)) (node (lf 14020088513050675347516) (lf 15033172052) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2617548835) (lf 138547525812276) (lf 999895884231999508) (lf 2617548835)) (node (lf 13893214411) (lf 1144050653250650140) (lf 990900782826569796) (lf 13893214411)) (node (lf 136904835916005) (lf 442420) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490077) (lf 9372081021903331885156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598041) (lf 3473761) (lf 13959454800) (lf 598041)) (node (lf 34637770711055) (lf 139646903238740) (lf 90170288537626) (lf 34637770711055)) (node (lf 132505178595473) (lf 138549069316126) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911023) (lf 927853678659469366) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 2953019397) (lf 6936804511016068513804) (lf 3288473613)) (node (lf 66524279136309) (lf 1116979577059786780) (lf 14899511332) (lf 66524279136309)) (node (lf 53332287348809) (lf 117653516222508) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114405) (lf 9371954898024021098554) (lf 16712114405) (lf 16712114405))) (node (node (lf 1777817) (lf 139646432804871) (lf 103363622961166) (lf 1777817)) (node (lf 125907840311491) (lf 13825064988) (lf 936849882932035640) (lf 125907840311491)) (node (lf 843875) (lf 9297996778346138517550) (lf 843875) (lf 843875)) (node (lf 1720444884832075838) (lf 1117019159478976596) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1026913085091496068) (lf 125353251864630) (lf 120956211675156) (lf 1026913085091496068)) (node (lf 114912724082885) (lf 783713202218582046) (lf 127556637229126) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 927853678659469364) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457327) (lf 16845488142) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 124809334964250) (lf 548871)) (node (lf 7046766629) (lf 1035930177937129530) (lf 14899380244) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 918821190502891550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056431) (lf 688180) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 3391851) (lf 5460875833932270125068) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 16912449541) (lf 999917874867535898) (lf 11216124826914795094032)) (node (lf 117661905731730) (lf 1035923578652311596) (lf 117661905731730) (lf 117661905731730)) (node (lf 1085498367919587504) (lf 15301640246) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 126452763508764) (lf 118756651761676) (lf 12013707411)) (node (lf 1126003273486385306) (lf 1008901980485435420) (lf 103365233573926) (lf 1126003273486385306)) (node (lf 1008925627905540248) (lf 17046683692) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050661371723990) (lf 138552156323916) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1279055281468424204) (lf 1135002772535476270) (lf 14899331086) (lf 1279055281468424204)) (node (lf 7896134315035445444742) (lf 1035945568885194780) (lf 107764756545596) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 1144009971320127534) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 126458870415456) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3342663) (lf 936845486160740400) (lf 1335435)) (node (lf 3959791659) (lf 1144026463994478597) (lf 96767089967126) (lf 3959791659)) (node (lf 122609439695047) (lf 8264979101420431556638) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693613) (lf 16107044916) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 81373255860236) (lf 80999653353768227677749252)) (node (lf 31339638579221) (lf 1144039658134208517) (lf 96768029491236) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 138546787024940) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023669) (lf 7896125300132025040954) (lf 2023669) (lf 2023669))) (node (node (lf 10000416900) (lf 1026907583170199557) (lf 7969687072256372719630) (lf 10000416900)) (node (lf 34638576148527) (lf 113254932594716) (lf 7231952435987167510576) (lf 34638576148527)) (node (lf 140202833862815) (lf 963865983540690990) (lf 140202833862815) (lf 140202833862815)) (node (lf 1121531563521802424) (lf 9150548944137946316878) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 122606218076311) (lf 1105972) (lf 8560027921910960783380) (lf 122606218076311)) (node (lf 13490512069) (lf 1035953265466703900) (lf 13153894462) (lf 13490512069)) (node (lf 1908841) (lf 9298185929530488422446) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 139654083887216) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3359063) (lf 118753900298302) (lf 319495)) (node (lf 90673421238059478307651620) (lf 688135) (lf 108861718052886) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 1080950779504394270) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735143) (lf 1117024657037197364) (lf 8523735143) (lf 8523735143))) (node (node (lf 113810124972175) (lf 3506557) (lf 90169349013516) (lf 113810124972175)) (node (lf 34638441930775) (lf 86864371630108) (lf 120957285416996) (lf 34638441930775)) (node (lf 122609976533143) (lf 1144016568389681196) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8265105217603160948794) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 360453) (lf 7674638246268285353998) (lf 5972893719)) (node (lf 1597507) (lf 1080966172666970140) (lf 114361021104176) (lf 1597507)) (node (lf 123710025212121) (lf 1035923578652377134) (lf 123710025212121) (lf 123710025212121)) (node (lf 139104664527069) (lf 16643981396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11476983971) (lf 112159112134710) (lf 7231952420594004721684) (lf 11476983971)) (node (lf 13893197963) (lf 86865042833438) (lf 114362363281476) (lf 13893197963)) (node (lf 132506789404841) (lf 138546787041332) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260709) (lf 9372081028500401651824) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3391845) (lf 120960775381080) (lf 1187975)) (node (lf 97318524510375) (lf 1008923973335646294) (lf 96767358402586) (lf 97318524510375)) (node (lf 123709085556881) (lf 8855464062964560855070) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762097385646) (lf 1035940071326974006) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187983) (lf 8925904924) (lf 101164465455116) (lf 1187983)) (node (lf 11511308765289616048152) (lf 3490021404) (lf 792724798043455526) (lf 11511308765289616048152)) (node (lf 53332287332377) (lf 131948912214060) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523817079) (lf 9372026955618059157562) (lf 8523817079) (lf 8523817079))) (node (node (lf 32437539397651) (lf 95666437537838) (lf 1044913185855356942) (lf 32437539397651)) (node (lf 1026930679425286276) (lf 1080977167783411740) (lf 114361557975096) (lf 1026930679425286276)) (node (lf 1859779) (lf 8265060175009817395246) (lf 1859779) (lf 1859779)) (node (lf 140204511772910) (lf 123159664394326) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 56628540203047) (lf 131950321729590) (lf 7969876226739257507860) (lf 56628540203047)) (node (lf 112713566560397) (lf 9150368773764572102686) (lf 14765654096) (lf 112713566560397)) (node (lf 909421) (lf 1026932871938015284) (lf 909421) (lf 909421)) (node (lf 3309873) (lf 1022420479438716948) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 1022418281489170468) (lf 286739)) (node (lf 11342766245) (lf 1144016568860000314) (lf 6125057705276382412822) (lf 11342766245)) (node (lf 100949364581849158054887438) (lf 10603642910) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859755) (lf 138546787287092) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 3285391) (lf 7674485122781442850828) (lf 10403029131)) (node (lf 16174686383) (lf 17046757502) (lf 1044957169676255258) (lf 16174686383)) (node (lf 48933972254741) (lf 1144009971319816236) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 16912449590) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161207443) (lf 138547525812252) (lf 14899314700) (lf 14161207443)) (node (lf 33539064504365) (lf 3624304668) (lf 1044926379994890278) (lf 33539064504365)) (node (lf 1117015867454455960) (lf 1080990361923141676) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164280) (lf 9371972922318135263308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 17044242358287) (lf 1144009971924451374) (lf 6789095454835348815892) (lf 17044242358287)) (node (lf 8486466157489704943750) (lf 1144031961552699420) (lf 999913479102660668) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 123156980039726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 139653010145376) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3490125) (lf 16845766704) (lf 1597603)) (node (lf 11745452195) (lf 963883579015348302) (lf 990893083158052886) (lf 11745452195)) (node (lf 131406606491791) (lf 9371783745845017919518) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177957) (lf 1026943867054456884) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174300680324) (lf 3424633) (lf 999881590043754508) (lf 79174300680324)) (node (lf 33538930286629) (lf 1117019160351539302) (lf 7969822192339821985828) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 117653515976748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 9371864826031473524794) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 1144001175831429150) (lf 6936714440123032567822) (lf 84023517438318590189256710)) (node (lf 69823216705583) (lf 125351036895260) (lf 101166881374256) (lf 69823216705583)) (node (lf 140202699514015) (lf 1035923578652360750) (lf 140202699514015) (lf 140202699514015)) (node (lf 1024123) (lf 126457662455886) (lf 1024123) (lf 1024123))) (node (node (lf 1302681) (lf 125351036878855) (lf 7231871355800711905300) (lf 1302681)) (node (lf 14027399365) (lf 1080990361923141660) (lf 122060286918718) (lf 14027399365)) (node (lf 66528037642343) (lf 9371981913024715604014) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277079) (lf 8486529217773582450784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3490135) (lf 16845930564) (lf 1368199)) (node (lf 1433647) (lf 125353251864660) (lf 118757322850326) (lf 1433647)) (node (lf 101553901350691461164236816) (lf 117658348077086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735087) (lf 1144052852273938484) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 91268860657676) (lf 7600770206283894702214)) (node (lf 30239992635415) (lf 837756396002066460) (lf 990899681167441956) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 1008918473160097836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131061) (lf 125356808634426) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 125353251864620) (lf 96766553096206) (lf 10268893333)) (node (lf 13624713411) (lf 13690830876) (lf 14765391920) (lf 13624713411)) (node (lf 15101321433) (lf 1144009971319881774) (lf 15101321433) (lf 15101321433)) (node (lf 1139548161054703804) (lf 1080987063388209236) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29140078370853) (lf 8926167094) (lf 846758097967349780) (lf 29140078370853)) (node (lf 44535388872717) (lf 10603560990) (lf 14899773508) (lf 44535388872717)) (node (lf 132506789388489) (lf 963872580610506804) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 124809334849548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3539301) (lf 122060287205464) (lf 1187973)) (node (lf 96218744414351) (lf 1117010363385823239) (lf 990895282449776666) (lf 96218744414351)) (node (lf 8855446076609906966728) (lf 9150620975343705309214) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992464) (lf 13825065014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 102263641554972) (lf 103363488743436) (lf 11879456909)) (node (lf 1531963) (lf 5637505052) (lf 96768163708966) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 14362001452) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 8412643151291691417676) (lf 8523800679) (lf 8523800679))) (node (node (lf 102815008776331) (lf 963865983540641797) (lf 8560172033800502018062) (lf 102815008776331)) (node (lf 56630687948871) (lf 117653516222492) (lf 14765457464) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 8265069182209072152622) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162371) (lf 136353804124246) (lf 3162371) (lf 3162371))) (node (node (lf 783718705347707014) (lf 139647037456438) (lf 107762072190996) (lf 783718705347707014)) (node (lf 114912724033677) (lf 837756396002246686) (lf 1044956074325377112) (lf 114912724033677)) (node (lf 909411) (lf 1135019264605519924) (lf 909411) (lf 909411)) (node (lf 3473717) (lf 9932922900) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 936838889090973732) (lf 1204357)) (node (lf 11879653541) (lf 112159112200268) (lf 6936723451720333836310) (lf 11879653541)) (node (lf 114912858300615) (lf 1116979577059983390) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023323630321834) (lf 1035945568885194804) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 3457393) (lf 6051198665889813790732) (lf 11476787339)) (node (lf 1466419) (lf 1135030260460388448) (lf 6936723459416915230756) (lf 1466419)) (node (lf 12544308436063486623764) (lf 113254932578348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958515) (lf 1080987063388209206) (lf 958515) (lf 958515))) (node (node (lf 46731190509587) (lf 86870478733342) (lf 7969660050658608447502) (lf 46731190509587)) (node (lf 68723570860077) (lf 5637570588) (lf 108862791794726) (lf 68723570860077)) (node (lf 16913268957) (lf 1135039055815114796) (lf 16913268957) (lf 16913268957)) (node (lf 136905775456441) (lf 13825114190) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1288063580369010702) (lf 112159112134708) (lf 84672327663636) (lf 1288063580369010702)) (node (lf 5973286983) (lf 16107044892) (lf 118759872987196) (lf 5973286983)) (node (lf 135805324288167) (lf 136351119769646) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211535) (lf 138553766936676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3490127) (lf 138003608961080) (lf 303109)) (node (lf 12550758539) (lf 1026933971449659397) (lf 999902481436082198) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 113260301500446) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676941) (lf 1080989262411497524) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 3539321) (lf 990876589812301836) (lf 1171471)) (node (lf 64324987297813) (lf 1144040758250029158) (lf 846766894060372004) (lf 64324987297813)) (node (lf 122610110881991) (lf 918836583665713196) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 8412643141396086767674) (lf 2023603) (lf 2023603))) (node (node (lf 711652314142883974) (lf 3624239109) (lf 8560027918612425900046) (lf 711652314142883974)) (node (lf 69823216672799) (lf 138546787041308) (lf 8560136023695180660784) (lf 69823216672799)) (node (lf 1144037465621381278) (lf 837765192095285294) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 2089211) (lf 9150621001731984375886) (lf 2089211) (lf 2089211))) (node (node (lf 1843353) (lf 131950321729588) (lf 6936768486617095995412) (lf 1843353)) (node (lf 15638077641) (lf 1117024657037197340) (lf 1802302) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 102258474139700) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277083) (lf 9298194966416557129828) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335877) (lf 3318163) (lf 16845946950) (lf 335877)) (node (lf 26941189316623) (lf 136348368306260) (lf 127553416003606) (lf 26941189316623)) (node (lf 114912858316945) (lf 125354929586206) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194319) (lf 1026922976333217846) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3539327) (lf 7969786150348663422988) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 963857187447488540) (lf 990910676283883556) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 963883575726948396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 138550948364346) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253525) (lf 136348368306220) (lf 101164599672846) (lf 1253525)) (node (lf 1613893) (lf 1135019264605519900) (lf 7231970454783723536440) (lf 1613893)) (node (lf 15101305041) (lf 8264979110216524578862) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 1117018059967332436) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 1089590) (lf 103364025614356) (lf 88255274414894044026257412)) (node (lf 100344827885064449117683724) (lf 783713200071098398) (lf 990910678565584966) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 1080966172666970164) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 936826794463068174) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253521) (lf 3457383) (lf 127558584336488) (lf 1253521)) (node (lf 8781442908838841073806) (lf 15301910628) (lf 120956614328346) (lf 8781442908838841073806)) (node (lf 8855446076609906933904) (lf 9372062969021915398174) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074449) (lf 139646433132598) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027202705) (lf 8926167068) (lf 9395748876) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 126450682658844) (lf 7674674288259443916838) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 1135024762163740716) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 13690896460) (lf 7986798647) (lf 7986798647))) (node (node (lf 102265185853578) (lf 11678048302) (lf 8560181040999756775438) (lf 102265185853578)) (node (lf 98531217821735768226848774) (lf 126450682986524) (lf 972880879511126076) (lf 98531217821735768226848774)) (node (lf 130307766132901) (lf 963865983540953134) (lf 130307766132901) (lf 130307766132901)) (node (lf 3416479) (lf 8855446079352376918102) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583015338118) (lf 963872583764852794) (lf 114359142055956) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 963857187447668766) (lf 127558248792168) (lf 121509793800333)) (node (lf 614443) (lf 1008919572671742004) (lf 614443) (lf 614443)) (node (lf 3424567) (lf 124809334931478) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 1022425977399590938) (lf 155653)) (node (lf 7046766631) (lf 1008908580038639674) (lf 122060555845652) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1134993975837884446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 1135020364117164084) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 3260777) (lf 2056414) (lf 1646761)) (node (lf 26941189365777) (lf 16107217008) (lf 108861986488346) (lf 26941189365777)) (node (lf 5704933395) (lf 95663149137964) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 1080981565829988406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570224147) (lf 123154228576284) (lf 108861046964236) (lf 5570224147)) (node (lf 103916399583387) (lf 95661001654300) (lf 846767993571999782) (lf 103916399583387)) (node (lf 136904298930377) (lf 16107044908) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783975) (lf 125358016593996) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 1080959575597105157) (lf 118756785979406) (lf 33537050976269)) (node (lf 118211393151171) (lf 14362001436) (lf 990899682778054716) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 1080959575597416494) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 9298276023513268551766) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3162439) (lf 11140882470) (lf 1335431)) (node (lf 15637881001) (lf 1035940073407561804) (lf 91269531746326) (lf 15637881001)) (node (lf 114912858267791) (lf 837756397747126302) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 15033172020) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 3424627) (lf 7674512144379207122956) (lf 1155085)) (node (lf 12550824099) (lf 1117018060839911524) (lf 990888686051000356) (lf 12550824099)) (node (lf 48934106587207) (lf 125351036878892) (lf 48934106587207) (lf 48934106587207)) (node (lf 811059) (lf 1144050653250650166) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 10603446277) (lf 6051207674188580175886) (lf 83418980840614172431630340)) (node (lf 68723570745373) (lf 131948911951900) (lf 14899527718) (lf 68723570745373)) (node (lf 140202833862871) (lf 918829986595897390) (lf 140202833862871) (lf 140202833862871)) (node (lf 136904835801273) (lf 8412679181188222074958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671546511) (lf 117656670355508) (lf 7969732111551181389844) (lf 10671546511)) (node (lf 5973352521) (lf 1035951066443415580) (lf 14899707964) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 8855446057362144362542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195157) (lf 139653412798566) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3424597) (lf 15235252284) (lf 1613957)) (node (lf 33538393350157) (lf 117656670355540) (lf 10066837526) (lf 33538393350157)) (node (lf 62127843434573) (lf 10603888670) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 1117019159478976564) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 6936714439023520940044) (lf 81605370723245044522893318)) (node (lf 31339772796967) (lf 1144050653720461432) (lf 103365099356196) (lf 31339772796967)) (node (lf 122609976631495) (lf 1080966172666970156) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 1080966172667183162) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 112155286667271) (lf 999890386271125518) (lf 1253401)) (node (lf 1548465) (lf 963872580610506780) (lf 107763951239216) (lf 1548465)) (node (lf 193520556769360) (lf 11677384750) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436586065756220) (lf 15301640276) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11208532131) (lf 139646903238708) (lf 96766955749396) (lf 11208532131)) (node (lf 13758980291) (lf 1144052852273938460) (lf 7969930296323065118788) (lf 13758980291)) (node (lf 128108608659657) (lf 123151745204276) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408159) (lf 9372026979807314968678) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598057) (lf 3490145) (lf 15235416144) (lf 598057)) (node (lf 91277957943850287122169894) (lf 14362001413) (lf 91269800181786) (lf 91277957943850287122169894)) (node (lf 123709085556937) (lf 139648580960286) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 963882476215304246) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 8925839388) (lf 7231952416195958210572) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 1134993975837704220) (lf 127554355527716) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 688172) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 8855464078357723643962) (lf 16980549861) (lf 16980549861))) (node (node (lf 14564139161) (lf 139647037456428) (lf 972855590743687182) (lf 14564139161)) (node (lf 125907840344261) (lf 1008919572671741980) (lf 120958627594296) (lf 125907840344261)) (node (lf 811075) (lf 9371783754641110941742) (lf 811075) (lf 811075)) (node (lf 14093884496544902529086) (lf 1135033558256894036) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125355399856260) (lf 126452763508790) (lf 122055723302932) (lf 125355399856260)) (node (lf 121510062301387) (lf 7895990176750040891422) (lf 8560262142076933308496) (lf 121510062301387)) (node (lf 9150634525732254580904) (lf 963882476215304244) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506479) (lf 675621314609987604) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 124809469181978) (lf 155659)) (node (lf 3825606697) (lf 1080966174076698682) (lf 127553281785876) (lf 3825606697)) (node (lf 1695823) (lf 927828389891850270) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 123151745450036) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3441003) (lf 5534662810227242549260) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 16912523388) (lf 118757591285786) (lf 11216124826914660876304)) (node (lf 48933972369477) (lf 1080959575597105196) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 15435874358) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 131950321729564) (lf 122060555780108) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 1035923578652311580) (lf 882796790993633318) (lf 9224218816401005428890)) (node (lf 1117015867454570648) (lf 1026943867054456876) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 139651667968076) (lf 2039929) (lf 2039929))) (node (node (lf 10478020865789331144716) (lf 1135002772669693998) (lf 127552879132686) (lf 10478020865789331144716)) (node (lf 8486430125394151096454) (lf 1080981565829988380) (lf 999907981544439868) (lf 8486430125394151096454)) (node (lf 1892455) (lf 117659421818926) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 131956428636256) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3375437) (lf 936845487771353136) (lf 1597579)) (node (lf 3959808043) (lf 1144026464464650316) (lf 6936804516513626652694) (lf 3959808043)) (node (lf 122609439694991) (lf 8855274911780210950174) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501005) (lf 16643981364) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 5682272791614206427148) (lf 81000833945388945089052676)) (node (lf 33538661834789) (lf 1144039658604183652) (lf 6936804524210208047140) (lf 33538661834789)) (node (lf 12618104419557713788950) (lf 139646432870444) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056437) (lf 112162668904506) (lf 2056437) (lf 2056437))) (node (node (lf 10201768068) (lf 1080950779503951877) (lf 990876589946519566) (lf 10201768068)) (node (lf 34638576148511) (lf 5637586972) (lf 990893084902883376) (lf 34638576148511)) (node (lf 140202699579599) (lf 11677368366) (lf 140202699579599) (lf 140202699579599)) (node (lf 1121531562716496056) (lf 9298122896727891165262) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 122606218076303) (lf 123154362794036) (lf 90169885884436) (lf 122606218076303)) (node (lf 14027399367) (lf 1080989262411497500) (lf 13288128574) (lf 14027399367)) (node (lf 62129454243941) (lf 9371972905825460846638) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162391) (lf 138555109113976) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3408215) (lf 1859646) (lf 581639)) (node (lf 90673421184014633310388236) (lf 123154228576340) (lf 990906277297782806) (lf 90673421184014633310388236)) (node (lf 62128917192777) (lf 1116979577060229150) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927759) (lf 1135039055815114804) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198713999) (lf 3539325) (lf 6936723446222775697420) (lf 113811198713999)) (node (lf 31339772698647) (lf 783713199668314140) (lf 122056797044772) (lf 31339772698647)) (node (lf 135804653068439) (lf 927853678659469356) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389599349) (lf 8855401027962940342330) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410069) (lf 1089580) (lf 990888684574605326) (lf 3825410069)) (node (lf 4765294659) (lf 1116994970222805020) (lf 990910677089189936) (lf 4765294659)) (node (lf 123710025212113) (lf 1080959575597170734) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664395965) (lf 16912449620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013854883) (lf 113254932594693) (lf 990893083023835156) (lf 12013854883)) (node (lf 1679437) (lf 837756396002181150) (lf 8560262135479863541828) (lf 1679437)) (node (lf 136904835915977) (lf 139646432886836) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 9372081032898448162936) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3424613) (lf 124809335472216) (lf 1253511)) (node (lf 97318524510351) (lf 1026938369496236037) (lf 6936804518712649908250) (lf 97318524510351)) (node (lf 132505178579089) (lf 9150611968144450551838) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 1080976068271767606) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 9060122652) (lf 846753699920838668) (lf 11879456911)) (node (lf 16711622825) (lf 3624239132) (lf 990888686185218086) (lf 16711622825)) (node (lf 66526426865737) (lf 136347495596076) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147495) (lf 9372062984415078187066) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397643) (lf 95666571755566) (lf 9529966606) (lf 32437539397643)) (node (lf 1026932878448541828) (lf 1117005965339246620) (lf 990910677626060856) (lf 1026932878448541828)) (node (lf 1859747) (lf 9371864819434403758126) (lf 1859747) (lf 1859747)) (node (lf 140204511772894) (lf 125358687682646) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 88858040197222780681601030) (lf 136348368306230) (lf 990899680093700116) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 9297942726354516951070) (lf 14899871824) (lf 121509793849485)) (node (lf 893027) (lf 1035940071326974004) (lf 893027) (lf 893027)) (node (lf 3375413) (lf 124804502372372) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 1022420480512458788) (lf 548883)) (node (lf 11879653543) (lf 1144016568994218042) (lf 6936714444521079078934) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 1008893184392478750) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056395) (lf 139646433132596) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3375473) (lf 7969633027961332547596) (lf 11476770955)) (node (lf 16174686377) (lf 1035951068658057312) (lf 14899429402) (lf 16174686377)) (node (lf 64327135043605) (lf 3624304684) (lf 64327135043605) (lf 64327135043605)) (node (lf 974965) (lf 17046683702) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 139646903238684) (lf 127552744914956) (lf 12013756563)) (node (lf 33539064504349) (lf 102258474123292) (lf 11140579366) (lf 33539064504349)) (node (lf 139103322218701) (lf 1117019159478976556) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496543863466033208) (lf 9150621000632472748108) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696870935) (lf 8925921332) (lf 693635710636474388) (lf 34636696870935)) (node (lf 1646665) (lf 15033171996) (lf 114361826410556) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 125356003328046) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293453) (lf 126459138850916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 1022420481854636088) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 13825064965) (lf 101165136543766) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 112160789856286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 1080987063388209204) (lf 16980517101) (lf 16980517101))) (node (node (lf 918813498284261508) (lf 3449251) (lf 82472767504396) (lf 918813498284261508)) (node (lf 33538930286613) (lf 1135033558861054054) (lf 990893084097576996) (lf 33538930286613)) (node (lf 122610110882003) (lf 442412) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 7896134307331279798330) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 95666437472300) (lf 7305649321597894688782) (lf 84023517546404981246148614)) (node (lf 69823216705567) (lf 126450682740764) (lf 846773491130138672) (lf 69823216705567)) (node (lf 1144037465621446862) (lf 1080959575597154350) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1040507) (lf 131955220676686) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 126452763508788) (lf 7305658332095684329492) (lf 1302673)) (node (lf 14564270277) (lf 1117019159478976540) (lf 1044953867785797694) (lf 14564270277)) (node (lf 66527500754985) (lf 9372026949020989390894) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293463) (lf 8855464099248444571744) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3178841) (lf 124809335324742) (lf 1630343)) (node (lf 26941189349415) (lf 125351037140999) (lf 122060555862038) (lf 26941189349415)) (node (lf 114912858317001) (lf 8855401012569777553438) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449731119) (lf 918836583665713206) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 6789194529629104635916) (lf 7600842263877932630150)) (node (lf 34638307581975) (lf 918821190502694940) (lf 107763145932836) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1035940071326973996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 126456320278586) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253527) (lf 126452763508780) (lf 7305739393590442262542) (lf 1253527)) (node (lf 14161584323) (lf 1008918473160097820) (lf 14899609648) (lf 14161584323)) (node (lf 15101321425) (lf 7600896323561772761134) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054572732) (lf 1144037459110920276) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 55528894341157) (lf 117653515976709) (lf 7969840197942238478356) (lf 55528894341157)) (node (lf 59928551661581) (lf 1080950779504066590) (lf 127556503011396) (lf 59928551661581)) (node (lf 132506789388457) (lf 12482723892) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 124809469067276) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3359079) (lf 14496325720) (lf 1253509)) (node (lf 131403384938639) (lf 15033171973) (lf 999902481704517658) (lf 131403384938639)) (node (lf 8265082710607389065360) (lf 9298239963929923944478) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 688182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 112159112134684) (lf 972854491232059404) (lf 14026940557)) (node (lf 34638710399003) (lf 117653515894812) (lf 6936804525309719674918) (lf 34638710399003)) (node (lf 103972048106303450790821912) (lf 1035945568885194796) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800663) (lf 8486430127586663841868) (lf 8523800663) (lf 8523800663))) (node (node (lf 837756402512576650) (lf 963865986829303854) (lf 107761669537806) (lf 837756402512576650)) (node (lf 98530627489893313900199942) (lf 688156) (lf 14899675192) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 8855364992568851546158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195139) (lf 138552827412566) (lf 3195139) (lf 3195139))) (node (node (lf 8486285992611741450374) (lf 918836587491065914) (lf 108861583835156) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 918821190502875166) (lf 14765719640) (lf 121510062301325)) (node (lf 909387) (lf 1144026463994478644) (lf 909387) (lf 909387)) (node (lf 3506485) (lf 15234924564) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 15235055652) (lf 1335429)) (node (lf 12416524453) (lf 963882479369502796) (lf 7305658333195195957270) (lf 12416524453)) (node (lf 122609573945547) (lf 1134993975837900830) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941613) (lf 1080981565829988404) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3482023) (lf 6493920523659648335884) (lf 13624270987)) (node (lf 3691421747) (lf 1144037459580928096) (lf 747687702258040868) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 5637570604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 1144037459110920246) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 837756401035460638) (lf 990873291411587086) (lf 46731190542357)) (node (lf 68723570860061) (lf 117653515960348) (lf 990906278371524646) (lf 68723570860061)) (node (lf 138553499295948) (lf 1144046255204073516) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775325369) (lf 1080977167783460942) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1288063580368977934) (lf 113254932578309) (lf 6125057704176870785044) (lf 1288063580368977934)) (node (lf 7047028807) (lf 16643981340) (lf 122060556173372) (lf 7047028807)) (node (lf 128108608413863) (lf 138550143057966) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 139653278580836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3244369) (lf 12348842040) (lf 565253)) (node (lf 837765199679471754) (lf 1080977167783411717) (lf 103364159832086) (lf 837765199679471754)) (node (lf 8781650092566125265038) (lf 8855364983772758523934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484301) (lf 1117018059967332404) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863667727) (lf 3187075) (lf 8559982881516640485388) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 1135039056419192944) (lf 7231970443788607258660) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 927843783054671916) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 8855364999165921312826) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 8925921324) (lf 90169483231246) (lf 7895918115861830975622)) (node (lf 69823216607263) (lf 139646432886812) (lf 103365904662576) (lf 69823216607263)) (node (lf 9371954918370892693662) (lf 918829986595913774) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2056379) (lf 9371981930616901648462) (lf 2056379) (lf 2056379))) (node (node (lf 1843345) (lf 136348368306228) (lf 7674638249566820237332) (lf 1843345)) (node (lf 15638143177) (lf 1135039055815114780) (lf 127558247841854) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 112155286749236) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375389) (lf 9371981942711529554020) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598021) (lf 3375457) (lf 120960238510160) (lf 598021)) (node (lf 34637904994319) (lf 136347495596039) (lf 6125057707475405668378) (lf 34637904994319)) (node (lf 123709085573321) (lf 126454441230366) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194287) (lf 1116994970222805046) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 9060384773) (lf 990888684440387596) (lf 1140973581)) (node (lf 1515577) (lf 10603446300) (lf 118758262374436) (lf 1515577)) (node (lf 1777753) (lf 13825065004) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 139650460008506) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 138547391594540) (lf 846754799432466446) (lf 12416393365)) (node (lf 55531042086981) (lf 1144026463994478620) (lf 7969840217733447778360) (lf 55531042086981)) (node (lf 15101272273) (lf 8412553062806469427246) (lf 15101272273) (lf 15101272273)) (node (lf 1720444884832141422) (lf 1135032458745249876) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88255274414894044227608580) (lf 1105974) (lf 891794094777942036) (lf 88255274414894044227608580)) (node (lf 12249124497688531386380) (lf 783713200205316126) (lf 118760544075846) (lf 12249124497688531386380)) (node (lf 136905372803241) (lf 1116994970222805044) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522861) (lf 124809334865934) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384593) (lf 3506535) (lf 1802339) (lf 1384593)) (node (lf 1071953480082866318) (lf 15301927012) (lf 122056125956122) (lf 1071953480082866318)) (node (lf 8855446076609772716176) (lf 95661001654316) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074417) (lf 14362001462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 117656670355484) (lf 7674728317161321299980) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 131948911886364) (lf 7969822193439333613606) (lf 94905178124558541550600218)) (node (lf 136904298930391) (lf 1144031961552699436) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 1135019264605585484) (lf 7986667575) (lf 7986667575))) (node (node (lf 102264984453258) (lf 1008901983103090734) (lf 108861181181966) (lf 102264984453258)) (node (lf 127007083520195) (lf 131948912214044) (lf 120958896029756) (lf 127007083520195)) (node (lf 128108474179749) (lf 11677630510) (lf 128108474179749) (lf 128108474179749)) (node (lf 3449251) (lf 8855464093750886432854) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 12482723845) (lf 990910675210141716) (lf 1384489)) (node (lf 130305886822541) (lf 10603626526) (lf 1818844) (lf 130305886822541)) (node (lf 109412288176133264657432618) (lf 1026933971449659444) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473719) (lf 124809469149206) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 1022431474957811738) (lf 548869)) (node (lf 3288670245) (lf 1026922978548154426) (lf 1044956069761974292) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1144001175226843166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941675) (lf 1144027563506122804) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 3309929) (lf 15571116136) (lf 7379454317793767374980)) (node (lf 62125695688749) (lf 16643981317) (lf 990906277566218266) (lf 62125695688749)) (node (lf 14430134467) (lf 11677319212) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 1117010363385823286) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 123154362794012) (lf 990906276626694156) (lf 10134659219)) (node (lf 1126003273486450858) (lf 95661135872028) (lf 7231970444888118886438) (lf 1126003273486450858)) (node (lf 136904298930329) (lf 16643981356) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783959) (lf 131955086458956) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279038238836817932) (lf 1080959577006932014) (lf 122060555796494) (lf 1279038238836817932)) (node (lf 127007486173379) (lf 1008923970718318620) (lf 999906882032795708) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1116988373153251374) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 9372062999808240975958) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3211591) (lf 15235072038) (lf 1597575)) (node (lf 8560118009301034123428) (lf 1080976069681348684) (lf 6936768487716607623190) (lf 8560118009301034123428)) (node (lf 131406606508239) (lf 7896044219945569435678) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389501029) (lf 15301640244) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957888523) (lf 3473779) (lf 990873291277369356) (lf 24740957888523)) (node (lf 12550824083) (lf 1117018059967332359) (lf 999895885305741348) (lf 12550824083)) (node (lf 48934106488855) (lf 131948911951916) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 1144052852273938486) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 10604290078) (lf 7969669057857863204878) (lf 83572884127876)) (node (lf 16980091067) (lf 139646432870428) (lf 127554489745446) (lf 16980091067)) (node (lf 123710025162911) (lf 927837185984856110) (lf 123710025162911) (lf 123710025162911)) (node (lf 1121531563521933528) (lf 8486466157483194499150) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14966579351) (lf 425989) (lf 990882087907393556) (lf 14966579351)) (node (lf 7047094345) (lf 1080987063388209180) (lf 127555966140476) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 9371954891426951331886) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 136355548954736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3490133) (lf 12617474108) (lf 122887)) (node (lf 59926672416781) (lf 688133) (lf 107762206408726) (lf 59926672416781)) (node (lf 62128917192783) (lf 1008893184392724510) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1135033558256894004) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387275) (lf 3441021) (lf 7674584201973245181964) (lf 96216999387275)) (node (lf 31339772796951) (lf 1144052852743716988) (lf 936838887815757860) (lf 31339772796951)) (node (lf 118211661586583) (lf 1116994970222805036) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 1144016568389894202) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 8926167084) (lf 8560036925811680657422) (lf 1677910037)) (node (lf 1515697) (lf 12482723868) (lf 108863462883376) (lf 1515697)) (node (lf 23623114840) (lf 1008901980485500974) (lf 23623114840) (lf 23623114840)) (node (lf 1711436586065690684) (lf 15435874388) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11476967587) (lf 139647037456436) (lf 6936804515414115024916) (lf 11476967587)) (node (lf 13758980235) (lf 783713199668428830) (lf 990906280384790596) (lf 13758980235)) (node (lf 136905372803303) (lf 125351036895284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 9372063008604333998182) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 13959651408) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 14362386518) (lf 7969786158045244817434) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 9371954882630858309662) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 13690830902) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 2953019399) (lf 7674674273965792755724) (lf 5436219409)) (node (lf 94300641405253634983526424) (lf 1144001175226662940) (lf 6789194543922755797030) (lf 94300641405253634983526424)) (node (lf 53332287332425) (lf 123151745450028) (lf 53332287332425) (lf 53332287332425)) (node (lf 138555110105316) (lf 9371972912422530613306) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1269787) (lf 95666437521454) (lf 120955809021966) (lf 1269787)) (node (lf 918844288368394372) (lf 1026933971449659420) (lf 12348538936) (lf 918844288368394372)) (node (lf 1876195) (lf 7600977388355065577518) (lf 1876195) (lf 1876195)) (node (lf 140204310388959) (lf 1144046255204073556) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 125355601207428) (lf 126452897726518) (lf 9932619796) (lf 125355601207428)) (node (lf 114912724082829) (lf 95668115193886) (lf 118761215164496) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 13690830900) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178801) (lf 1022407285298987028) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 1044959918455324698) (lf 286731)) (node (lf 7046832169) (lf 1116994971095728186) (lf 7969687076654419230742) (lf 7046832169)) (node (lf 44535523106831) (lf 86867056181278) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 131948912214068) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 3457387) (lf 6051171644292049518604) (lf 1812062219)) (node (lf 11879702697) (lf 17046683653) (lf 122060555894810) (lf 11879702697)) (node (lf 48933972369429) (lf 1116988373152940076) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919390896) (lf 16107044918) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403111059) (lf 136348368306204) (lf 1044956069225103372) (lf 10403111059)) (node (lf 1126002723126591642) (lf 1135002771930857500) (lf 936839987327385638) (lf 1126002723126591642)) (node (lf 1117012018962432152) (lf 1035951066443415596) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 8486529206778466173004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1279055281468375052) (lf 1144009971319816197) (lf 7969669061156398088212) (lf 1279055281468375052)) (node (lf 8486466154191170060422) (lf 1117010363385823260) (lf 108864268189756) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 8855401021365870575662) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 136354475212896) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3440973) (lf 138003608895536) (lf 1335443)) (node (lf 3959775267) (lf 113255335444485) (lf 828744798969462806) (lf 3959775267)) (node (lf 131406606491847) (lf 9150422816960100646942) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389500973) (lf 16912449588) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 6936651388628737638412) (lf 81000834017446539126980612)) (node (lf 33538661834773) (lf 1144039658738401380) (lf 828752495550857252) (lf 33538661834773)) (node (lf 103367511405016791359471638) (lf 102258474139692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 8265060181606887161914) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 1134993976442454046) (lf 84671925010446) (lf 47832447049751)) (node (lf 69823216705591) (lf 117653515976732) (lf 999900284157624368) (lf 69823216705591)) (node (lf 122609976598687) (lf 1008901980485484590) (lf 122609976598687) (lf 122609976598687)) (node (lf 1121530463204868280) (lf 123159127523406) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 122606218043535) (lf 125351036878853) (lf 6936723450620822208532) (lf 122606218043535)) (node (lf 14564270279) (lf 1117018059967332380) (lf 13959299134) (lf 14564270279)) (node (lf 66527500755045) (lf 8855473078959908634670) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211543) (lf 139654620758136) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3424599) (lf 1044942873944719428) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 123151745449991) (lf 114359276273686) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 1134993975838146590) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927727) (lf 1144046255204073524) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198828687) (lf 3359103) (lf 747674508118507532) (lf 113811198828687)) (node (lf 65424767508503) (lf 86864908501020) (lf 11006361636) (lf 65424767508503)) (node (lf 135804116066455) (lf 963882476215304236) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 9150548933142830039098) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 1105964) (lf 999895883829346318) (lf 5972893717)) (node (lf 5570601027) (lf 1144016568389681180) (lf 118759067680816) (lf 5570601027)) (node (lf 15101321437) (lf 1116988373153005614) (lf 15101321437) (lf 15101321437)) (node (lf 139104127525053) (lf 17046683732) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 113258623778870) (lf 999900282278576148) (lf 1351717)) (node (lf 44535388921869) (lf 918821190502809630) (lf 122060556238916) (lf 44535388921869)) (node (lf 136904835915945) (lf 918836583665713204) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 1022401787203895308) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384583) (lf 3457381) (lf 122060287008856) (lf 1384583)) (node (lf 97318524477583) (lf 1080981565829988357) (lf 990893083426488346) (lf 97318524477583)) (node (lf 132506252353737) (lf 9371972897029367824414) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 1144026463994478646) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14026940559) (lf 8925921308) (lf 990895281510252556) (lf 14026940559)) (node (lf 16711622809) (lf 102258474057756) (lf 999895885439959078) (lf 16711622809)) (node (lf 66526963769417) (lf 138546787287084) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 9372080998813587701818) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 918829990421299246) (lf 7305793436785970806798) (lf 85231410240267290920763402)) (node (lf 1026932878649892996) (lf 1135020364117164060) (lf 118759604551736) (lf 1026932878649892996)) (node (lf 1876069) (lf 7896134300734210031662) (lf 1876069) (lf 1876069)) (node (lf 140204511707358) (lf 126458199326806) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 127005338443943) (lf 138547391594550) (lf 999906879348441108) (lf 127005338443943)) (node (lf 121510062301381) (lf 9371729702649489375262) (lf 127557308317776) (lf 121510062301381)) (node (lf 893003) (lf 1080976068271767604) (lf 893003) (lf 893003)) (node (lf 3391797) (lf 124809334915092) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 124805576114212) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 927853682350473292) (lf 999889287296352278) (lf 12416524455)) (node (lf 12322920481182758518798) (lf 1026907583170396190) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056363) (lf 14362001460) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 3408241) (lf 990869992742436876) (lf 13624254603)) (node (lf 16174686353) (lf 1117015861816655968) (lf 127553684439066) (lf 16174686353)) (node (lf 12544308436063486623812) (lf 102258474123308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 1026943867054456886) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 139646432673799) (lf 666610814337318926) (lf 14161240211)) (node (lf 68723570860085) (lf 112155286732828) (lf 8560172046994641551398) (lf 68723570860085)) (node (lf 138553499295948) (lf 1135033558256893996) (lf 138553499295948) (lf 138553499295948)) (node (lf 113643491687329514818043960) (lf 9371981929517390020684) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 34636696870927) (lf 102263507337268) (lf 990876590349172756) (lf 34636696870927)) (node (lf 4899528773) (lf 15301640220) (lf 990910677894496316) (lf 4899528773)) (node (lf 131407277777095) (lf 126455514972206) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326221) (lf 131956697071716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3440975) (lf 124806918291512) (lf 106501)) (node (lf 11745452171) (lf 13825515598) (lf 846759197478977558) (lf 11745452171)) (node (lf 8191291231262545068174) (lf 8855355976573503766558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177933) (lf 1135030259721961524) (lf 16175177933) (lf 16175177933))) (node (node (lf 112159649513604) (lf 3473785) (lf 6789095450437302304780) (lf 112159649513604)) (node (lf 31339638464533) (lf 1135033558995271782) (lf 8560118002699601379364) (lf 31339638464533)) (node (lf 119311441748167) (lf 138546787041324) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 113262180548666) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 3490021381) (lf 7674584203072756809742) (lf 84023517546408279848181766)) (node (lf 34638307647519) (lf 131948911968284) (lf 990895283926171696) (lf 34638307647519)) (node (lf 1008928926440472734) (lf 1135002771930906670) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 1007675) (lf 136353267253326) (lf 1007675) (lf 1007675))) (node (node (lf 15100797073) (lf 126452897726516) (lf 990883187419037716) (lf 15100797073)) (node (lf 15638012101) (lf 1135033558256893980) (lf 14496235582) (lf 15638012101)) (node (lf 66528037642341) (lf 9372062977818008420398) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326231) (lf 9298240000213807661152) (lf 3326231) (lf 3326231)))) (node (node (node (lf 139269) (lf 3211609) (lf 124809469542470) (lf 139269)) (node (lf 26941189349391) (lf 126452763508820) (lf 14765178902) (lf 26941189349391)) (node (lf 123709085573325) (lf 9150548917749667250206) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 12482723894) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842271574581174406) (lf 3473791) (lf 7231916387398939181068) (lf 7600842271574581174406)) (node (lf 93696104730989123407855654) (lf 927828389891653660) (lf 999913477492047908) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1080976068271767596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 131953878499386) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 126452897726508) (lf 999900281875922958) (lf 12416393367)) (node (lf 13624729795) (lf 1026932871938015260) (lf 127555160834096) (lf 13624729795)) (node (lf 123709890961617) (lf 837765193840148526) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548160517701820) (lf 1035953265466703956) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88253503491431971867082756) (lf 117656670355510) (lf 990895282047123476) (lf 88253503491431971867082756)) (node (lf 12249124497688531386436) (lf 1134993975837818910) (lf 8560226107782356140102) (lf 12249124497688531386436)) (node (lf 136904835899593) (lf 1008908577555300404) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391789) (lf 15234859020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384581) (lf 3408231) (lf 15235481688) (lf 1384581)) (node (lf 792729753094504590) (lf 15033491552) (lf 103364428267546) (lf 792729753094504590)) (node (lf 8855378520966094717072) (lf 9372026940224896368670) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225344864161882050265136) (lf 123151745450038) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1450129) (lf 113258757996572) (lf 120955674804236) (lf 1450129)) (node (lf 33539064422427) (lf 360476) (lf 828753595062485030) (lf 33539064422427)) (node (lf 103972048137830297584074776) (lf 1080981565829988396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800631) (lf 8855365009061525962828) (lf 8523800631) (lf 8523800631))) (node (node (lf 86871821664394) (lf 11677319173) (lf 7969885230639977381902) (lf 86871821664394)) (node (lf 98531217785703672605851654) (lf 123151745450012) (lf 127555697705016) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 9150512897748741242926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260675) (lf 139652339056726) (lf 3260675) (lf 3260675))) (node (node (lf 1035920284480454790) (lf 102263507550266) (lf 990906277163565076) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 927828389891833886) (lf 14899937368) (lf 130306155323533)) (node (lf 909355) (lf 113255335444532) (lf 909355) (lf 909355)) (node (lf 3522869) (lf 16845537300) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 16845668388) (lf 1597573)) (node (lf 15637749925) (lf 13690830853) (lf 7674593214670058078230) (lf 15637749925)) (node (lf 114912858300559) (lf 1144001175226859550) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 1117010363385823284) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 3506545) (lf 6789068428839538032652) (lf 11476885643)) (node (lf 3959857203) (lf 1144037459715145824) (lf 91270471270436) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 117653515960364) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 1135032458745249846) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 918821194328277022) (lf 999880490666328078) (lf 46732801187861)) (node (lf 33538661785629) (lf 426012) (lf 114360350015526) (lf 33538661785629)) (node (lf 16913244364) (lf 1144052852273938476) (lf 16913244364) (lf 16913244364)) (node (lf 136905641238745) (lf 1117005965339295822) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671579287) (lf 5637570565) (lf 6936714443421567451156) (lf 10671579287)) (node (lf 5436416069) (lf 16912449564) (lf 1044956072446328892) (lf 5436416069)) (node (lf 131407143297191) (lf 139649654702126) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260687) (lf 131956831289446) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3342673) (lf 15235219512) (lf 1155205)) (node (lf 26941055131661) (lf 1135020364721520718) (lf 936831191234363414) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 9150512888952648220702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399366860) (lf 1135032458745249844) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 84671790792716) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 1144046255204073477) (lf 7969840206738331500580) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 12482723884) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 9150512904345811009594) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 102263507337260) (lf 6936723447322287325198) (lf 963853893275631750)) (node (lf 11732412989545260630046) (lf 918836583665713180) (lf 120958090723376) (lf 11732412989545260630046)) (node (lf 1144036915261587614) (lf 927837185984872494) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 2072701) (lf 14362001492) (lf 2072701) (lf 2072701))) (node (node (lf 123155906756752) (lf 136347495333895) (lf 7969786154746709934100) (lf 123155906756752)) (node (lf 1663051) (lf 1144046255204073500) (lf 1818686) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 113254932594740) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391773) (lf 9372026978707803340900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 335889) (lf 3408225) (lf 124809335406672) (lf 335889)) (node (lf 25841409253391) (lf 138547391594580) (lf 6936714446720102334490) (lf 25841409253391)) (node (lf 132506252353743) (lf 131951999451166) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 1135009369000722486) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 136348368306183) (lf 8560081960708442816524) (lf 3288473615)) (node (lf 31339772813353) (lf 1008893184392282140) (lf 122060555976740) (lf 31339772813353)) (node (lf 53332287348821) (lf 1080977167783411756) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 8855446063959214129210) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 139646432804869) (lf 990895281644470286) (lf 14563877013)) (node (lf 97926090784102505085681668) (lf 113255335444508) (lf 990895284463042616) (lf 97926090784102505085681668)) (node (lf 1013431976714764496) (lf 8855274920576303972398) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544902529086) (lf 1144039658134208596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 92370051022980) (lf 123154362794038) (lf 936830091722735636) (lf 92370051022980)) (node (lf 12249124496039062568972) (lf 6862972508620426952734) (lf 14765572166) (lf 12249124496039062568972)) (node (lf 9150666052579048063176) (lf 1135009369000722484) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408175) (lf 138003608616974) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646737) (lf 3178857) (lf 1859804) (lf 1646737)) (node (lf 1071953480082833550) (lf 15435874309) (lf 1044919782925123610) (lf 1071953480082833550)) (node (lf 1728595) (lf 95661135872044) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 1008923970718318646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 229381) (lf 990899679556829196) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 136347495268380) (lf 990893084231794726) (lf 94905178115550791936065562)) (node (lf 123709622509721) (lf 15033172012) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114800375) (lf 1144026463994544204) (lf 17114800375) (lf 17114800375))) (node (node (lf 15944730714125) (lf 1026916379263352837) (lf 990906276760911886) (lf 15944730714125)) (node (lf 118211393167559) (lf 136347495596060) (lf 122058407657532) (lf 118211393167559)) (node (lf 130307497435301) (lf 1008901980485746734) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 9150611998930776129622) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 12483338298) (lf 999917874464882708) (lf 2751782949)) (node (lf 130306960629901) (lf 1026907583170379806) (lf 15571058792) (lf 130306960629901)) (node (lf 1958125) (lf 1035941170838618164) (lf 1958125) (lf 1958125)) (node (lf 3178809) (lf 138003608682518) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 1022435873004388378) (lf 90119)) (node (lf 3825541157) (lf 1035930177802911802) (lf 14765162516) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 837756396002263070) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958115) (lf 117653516222516) (lf 1958115) (lf 1958115))) (node (node (lf 1138699) (lf 3359083) (lf 16846225512) (lf 1138699)) (node (lf 62125695672337) (lf 16644087928) (lf 114359544709146) (lf 62125695672337)) (node (lf 14430134419) (lf 1008901980485435436) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 15033172022) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094675) (lf 125353251864604) (lf 114358605185036) (lf 10403094675)) (node (lf 1126003273486450842) (lf 11677319196) (lf 990895283255083046) (lf 1126003273486450842)) (node (lf 1117015867454570696) (lf 16912449580) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 136353133035596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281468424212) (lf 1116988374025961518) (lf 14765113358) (lf 1279055281468424212)) (node (lf 127008023109831) (lf 1026938369496236060) (lf 8560172059089269456956) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 1135002771931168814) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 125359358771296) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3260743) (lf 16845684774) (lf 1204363)) (node (lf 3154485291) (lf 1135019265209892940) (lf 999895884366217238) (lf 3154485291)) (node (lf 122609573945487) (lf 102265185058846) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693645) (lf 15435874356) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 3506547) (lf 8559955859918876213260) (lf 42334217805837)) (node (lf 102266595197074) (lf 1135032459349426276) (lf 8560081973902582349860) (lf 102266595197074)) (node (lf 65426780905495) (lf 136347495333932) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395718072385586) (lf 7600977394952135344186) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83572884127876) (lf 10604306462) (lf 82472901722126) (lf 83572884127876)) (node (lf 16912982202) (lf 102258474139676) (lf 6936804530807277813808) (lf 16912982202)) (node (lf 140202833862863) (lf 95663149187118) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521933496) (lf 8855401038958056620110) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966579343) (lf 1089588) (lf 999889287162134548) (lf 14966579343)) (node (lf 7047159881) (lf 1135030259721961500) (lf 122058944577598) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 9150611976940543574062) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293461) (lf 138554572243056) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3539285) (lf 16845865020) (lf 188423)) (node (lf 33538124849165) (lf 1089620) (lf 990900779739562006) (lf 33538124849165)) (node (lf 53331750395977) (lf 1035914782559600670) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 1144040757645852724) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 3473789) (lf 990882087370522636) (lf 96217938927759)) (node (lf 34638441930791) (lf 1144052852877934716) (lf 972867685371592740) (lf 34638441930791)) (node (lf 135804653068487) (lf 1135009369000722476) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056518695862450) (lf 117660227125306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410071) (lf 117653515894791) (lf 91268994875406) (lf 3825410071)) (node (lf 12617973936) (lf 1026922976333217820) (lf 990906279042613296) (lf 12617973936)) (node (lf 23623114832) (lf 1026916379263418414) (lf 23623114832) (lf 23623114832)) (node (lf 14020088513050675347516) (lf 16107044948) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013838499) (lf 102263507337270) (lf 828743699457835028) (lf 12013838499)) (node (lf 13893198019) (lf 86864908615710) (lf 8560226106682844512324) (lf 13893198019)) (node (lf 132506789404873) (lf 126450682740788) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 9372081023002843512934) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1106053) (lf 3375461) (lf 16846028880) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 1008923970718318599) (lf 990888685379911706) (lf 91277957943849737030778894)) (node (lf 132506252353741) (lf 8486529181489698734110) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040714415) (lf 1026932871938015286) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 3489890309) (lf 990893082486964236) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 95660598984732) (lf 6936768496512700645414) (lf 11511308765289750265880)) (node (lf 66526963769429) (lf 125351037141036) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 9298239979323086733370) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 95661135872005) (lf 122055320649742) (lf 32437673631771)) (node (lf 8412634141899923931268) (lf 1035941170838618140) (lf 990906279579484216) (lf 8412634141899923931268)) (node (lf 1892579) (lf 112161863598126) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678942) (lf 1144050653250650196) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 131948911968261) (lf 7305793440084505690132) (lf 1368103)) (node (lf 121509793849541) (lf 8855220868584682405918) (lf 122060556337232) (lf 121509793849541)) (node (lf 9150666052578913616040) (lf 1008918473160097844) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260721) (lf 1022418280415428628) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 1022408385884373028) (lf 548875)) (node (lf 7046897705) (lf 1135009369605242938) (lf 84672461881366) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 963857187447685150) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1859787) (lf 136347495596084) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 3506539) (lf 6936615359831718608908) (lf 9597722763)) (node (lf 11879702673) (lf 17046741118) (lf 14765211674) (lf 11879702673)) (node (lf 46734814781461) (lf 1135002771930857516) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367650955440) (lf 16643981366) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013723795) (lf 138547391594524) (lf 14765096972) (lf 12013723795)) (node (lf 1548349) (lf 1144009971319816220) (lf 120957419634726) (lf 1548349)) (node (lf 9150593986187843141784) (lf 1135030259721961516) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164312) (lf 9150611993433217990732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 1144009971790233646) (lf 82473304375316) (lf 1302559)) (node (lf 8486466157489772093574) (lf 1135024762163740700) (lf 990906279847919676) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 9150548926545760272430) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 138553498501216) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3457357) (lf 15235153968) (lf 1597587)) (node (lf 3959775243) (lf 113258623828046) (lf 7674674279463350894614) (lf 3959775243)) (node (lf 122609439662223) (lf 9297996769550045495326) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315497005) (lf 17046683700) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787531) (lf 3408249) (lf 7969669056758351577100) (lf 112709673787531)) (node (lf 29140480991253) (lf 1080990363332509798) (lf 7231952429390097743908) (lf 29140480991253)) (node (lf 12618104419557713690646) (lf 112155286749228) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007251) (lf 8855355991966666555450) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 1144001175697211422) (lf 6125057700878335901710) (lf 84022336846697872777953286)) (node (lf 34638576082975) (lf 442396) (lf 8560118009296671146032) (lf 34638576082975)) (node (lf 140202699579551) (lf 1026916379263402030) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056315) (lf 125358150811726) (lf 2056315) (lf 2056315))) (node (node (lf 999886538786652302) (lf 125353251864628) (lf 747678906165018644) (lf 999886538786652302)) (node (lf 15638012103) (lf 1144039658134208540) (lf 120960775290942) (lf 15638012103)) (node (lf 57731273498665) (lf 9298194936729743179822) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227927) (lf 139654889193596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3473751) (lf 15235317828) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 125351037140997) (lf 990910675344359446) (lf 90673421238057828838834188)) (node (lf 101553901283135817486237712) (lf 1144001175227105310) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 1144050653250650164) (lf 8523735119) (lf 8523735119))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 7674593209172499939340) (lf 6420178585566483398790)) (node (lf 34638307680279) (lf 86865042718748) (lf 7969876235535350530084) (lf 34638307680279)) (node (lf 9076798002144061571270) (lf 13690830892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131093) (lf 123157785346106) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 123154228576300) (lf 8560081961807954444302) (lf 5973155865)) (node (lf 13356277955) (lf 927853678659469340) (lf 122060556075056) (lf 13356277955)) (node (lf 123710025179345) (lf 1135002771930923054) (lf 123710025179345) (lf 123710025179345)) (node (lf 1139548161054703836) (lf 1026943867054456916) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 29140078338083) (lf 5637586949) (lf 101165002326036) (lf 29140078338083)) (node (lf 42336231399437) (lf 963857187447603230) (lf 14765555780) (lf 42336231399437)) (node (lf 136905372803301) (lf 927843783054671924) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260711) (lf 1022435872064864268) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646727) (lf 3506533) (lf 124809469689944) (lf 1646727)) (node (lf 131403519221903) (lf 1080981567239487574) (lf 101165404979226) (lf 131403519221903)) (node (lf 132506252353681) (lf 8855473070163815612446) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 963883575726948406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187981) (lf 102263507337244) (lf 999902480764993548) (lf 1187981)) (node (lf 136351858360472) (lf 113254932512796) (lf 8560081975002093977638) (lf 136351858360472)) (node (lf 66526963769369) (lf 139646433132588) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 7896134317226884448332) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008776339) (lf 95663149137925) (lf 7674728318260832927758) (lf 102815008776339)) (node (lf 1630279) (lf 1144027563506122780) (lf 122060556140600) (lf 1630279)) (node (lf 57731139018789) (lf 113261375242286) (lf 57731139018789) (lf 57731139018789)) (node (lf 1148555360443678942) (lf 131955757547606) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 127005338427555) (lf 139646903238710) (lf 8560172037099036901396) (lf 127005338427555)) (node (lf 130306155323589) (lf 86865042898974) (lf 122060556402776) (lf 130306155323589)) (node (lf 892971) (lf 1117004865827602484) (lf 892971) (lf 892971)) (node (lf 3424565) (lf 124809469132820) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 882795695173042212) (lf 1138821)) (node (lf 15637749927) (lf 112155823800325) (lf 90170020102166) (lf 15637749927)) (node (lf 12322920480632667160590) (lf 1035914782559354910) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1663147) (lf 1026938369496236084) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 3441009) (lf 78074720927756) (lf 10403045515)) (node (lf 1080961229026295952) (lf 1117015860944044039) (lf 6789149506826970382372) (lf 1080961229026295952)) (node (lf 12544182333624451366932) (lf 112155286732844) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 1035951066443415606) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 783713205641134110) (lf 7674512145478718750734) (lf 7748434236364146507923)) (node (lf 33539064438813) (lf 113254932578332) (lf 7969885243834116915238) (lf 33539064438813)) (node (lf 15034196172) (lf 1144040757645852716) (lf 15034196172) (lf 15034196172)) (node (lf 136905775456473) (lf 963883575726997582) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696838159) (lf 102263641554996) (lf 8559982885914686996500) (lf 34636696838159)) (node (lf 5436416071) (lf 15435874332) (lf 999917877149237308) (lf 5436416071)) (node (lf 131407277777063) (lf 131953073193006) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162383) (lf 136354743648356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3457359) (lf 882806688678707256) (lf 172037)) (node (lf 12550758563) (lf 1008919575289135182) (lf 990895282181341206) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 9150503881753393463326) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484325) (lf 1035953265466703924) (lf 16980484325) (lf 16980484325))) (node (node (lf 112159850864772) (lf 3506553) (lf 7969687071156861091852) (lf 112159850864772)) (node (lf 33538661720085) (lf 1144040758115811430) (lf 101166076067876) (lf 33538661720085)) (node (lf 119311441748119) (lf 139646432886828) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 8265069188806141919290) (lf 2023635) (lf 2023635))) (node (node (lf 118208171532435) (lf 8925904940) (lf 999889286759481358) (lf 118208171532435)) (node (lf 69823216672815) (lf 136347495350300) (lf 999902483180912688) (lf 69823216672815)) (node (lf 1144037465621446814) (lf 1144009971319865390) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2072827) (lf 138552290541646) (lf 2072827) (lf 2072827))) (node (node (lf 1843359) (lf 131948911951877) (lf 91269397528596) (lf 1843359)) (node (lf 14564335817) (lf 1144040757645852700) (lf 14899970110) (lf 14564335817)) (node (lf 66527500738601) (lf 9372080992216517935150) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162395) (lf 9372026976508780085344) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204805) (lf 3277145) (lf 1044959921408114758) (lf 204805)) (node (lf 34637904994343) (lf 131950321729620) (lf 14899396630) (lf 34637904994343)) (node (lf 132505178595533) (lf 123155906297886) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 1008908577555300406) (lf 17114734831) (lf 17114734831))) (node (node (lf 7600842271574514024582) (lf 3506559) (lf 7674638245168773726220) (lf 7600842271574514024582)) (node (lf 93696104730989123407855638) (lf 86867055984668) (lf 114360215797796) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1144026463994478636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 136351925076026) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 131950321729580) (lf 8560117990604973473806) (lf 14563877015)) (node (lf 8338874188302428700867) (lf 1080976068271767580) (lf 846777889176649784) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 102266258800686) (lf 15101305049) (lf 15101305049)) (node (lf 9335178535360133824700) (lf 1080989262411497556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 442373) (lf 999902481301864468) (lf 88255274378863047984037892)) (node (lf 12248998395249496195084) (lf 1144001175226777630) (lf 114362497499206) (lf 12248998395249496195084)) (node (lf 136904835899561) (lf 1026922976333217844) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440941) (lf 16845471756) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646725) (lf 3424615) (lf 16846094424) (lf 1646725)) (node (lf 1071953480082866342) (lf 15301640197) (lf 972862187813453850) (lf 1071953480082866342)) (node (lf 8855446076609906966672) (lf 9298275992726942973982) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510795824) (lf 138546787287094) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1712273) (lf 5637373957) (lf 122055186432012) (lf 1712273)) (node (lf 94905178124558541550665770) (lf 123151745122332) (lf 7231952430489609371686) (lf 94905178124558541550665770)) (node (lf 103972048137830297449857048) (lf 1117010363385823276) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986798679) (lf 9371873843126332932172) (lf 7986798679) (lf 7986798679))) (node (node (lf 102265185853586) (lf 11678031918) (lf 990900779202691086) (lf 102265185853586)) (node (lf 98531217821732469624815622) (lf 125351037141020) (lf 882808885621538876) (lf 98531217821732469624815622)) (node (lf 130307766132933) (lf 9371873826633658515502) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293443) (lf 8486511197877514797142) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583082487942) (lf 102263641767994) (lf 999913476418306068) (lf 1035923583082487942)) (node (lf 130306960629957) (lf 86867056164894) (lf 127557845188696) (lf 130306960629957)) (node (lf 811051) (lf 13825065012) (lf 811051) (lf 811051)) (node (lf 3408183) (lf 1022401787874983958) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 936839988602601510) (lf 1138823)) (node (lf 12416589993) (lf 13691297868) (lf 990883187553255446) (lf 12416589993)) (node (lf 122609573945543) (lf 7527109338470707314718) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389533805) (lf 1135024762163740724) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 3359091) (lf 6936642381429482881036) (lf 13624369291)) (node (lf 3557187619) (lf 1035953267547095140) (lf 6789194542823244169252) (lf 3557187619)) (node (lf 12544308436063486509076) (lf 426028) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 1144046255204073526) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 86870344761374) (lf 8559955861018387841038) (lf 83417800140907063963435012)) (node (lf 68723570810925) (lf 123151745187868) (lf 118758396592166) (lf 68723570810925)) (node (lf 138553499295948) (lf 95661135921198) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238713) (lf 1135020364117213262) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671579279) (lf 8926167092) (lf 738671706910261268) (lf 10671579279)) (node (lf 5973286981) (lf 17046683676) (lf 14765490236) (lf 5973286981)) (node (lf 135805189808295) (lf 8412724199592309817390) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326223) (lf 136354877866086) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1220741) (lf 3375445) (lf 16845832248) (lf 1220741)) (node (lf 33538393350181) (lf 1144027563506122757) (lf 972859988790198294) (lf 33538393350181)) (node (lf 1712209) (lf 9371873817837565493278) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1144039658134208564) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 3375485) (lf 6125057699778824273932) (lf 81605370651179753903570950)) (node (lf 93091568007182266614972436) (lf 1144046255673950320) (lf 990895283120865316) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 1008908577555300396) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 12482936890) (lf 2056371) (lf 2056371))) (node (node (lf 963857191877664902) (lf 112155286667269) (lf 7674593210272011567118) (lf 963857191877664902)) (node (lf 12685090993) (lf 927843783054671900) (lf 11811668016) (lf 12685090993)) (node (lf 1843297) (lf 95663149203502) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756268) (lf 1117010363385823316) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1335331) (lf 138547391594548) (lf 990888684977258516) (lf 1335331)) (node (lf 5302231115) (lf 1135043453861691420) (lf 15570108478) (lf 5302231115)) (node (lf 132506789404901) (lf 117653515976756) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440925) (lf 9372063007504822370404) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598033) (lf 3440993) (lf 1044959922079203408) (lf 598033)) (node (lf 34637770743823) (lf 138547525812308) (lf 999889287564787738) (lf 34637770743823)) (node (lf 123709085573265) (lf 136350046027806) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 1144016568389681206) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957263) (lf 139647037456389) (lf 96766418878476) (lf 5435957263)) (node (lf 31339772813337) (lf 1080950779503951900) (lf 14765293604) (lf 31339772813337)) (node (lf 66526426882133) (lf 1144027563506122796) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 9298167921729048674362) (lf 16980582645) (lf 16980582645))) (node (node (lf 1515673) (lf 139646903238700) (lf 8560136005003482988558) (lf 1515673)) (node (lf 97926681115941660810297348) (lf 963883575726948380) (lf 103366441533496) (lf 97926681115941660810297348)) (node (lf 827491) (lf 9150422825756193669166) (lf 827491) (lf 827491)) (node (lf 1720444884832141374) (lf 1080990361923141716) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1026913085091496068) (lf 125351036895237) (lf 972858889278570516) (lf 1026913085091496068)) (node (lf 12249124497688531337228) (lf 7527055295275178770462) (lf 14899789894) (lf 12249124497688531337228)) (node (lf 9150666052579048063144) (lf 1144016568389681204) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440943) (lf 15234875406) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384601) (lf 3211625) (lf 2056412) (lf 1384601)) (node (lf 1071952929991475342) (lf 15436128358) (lf 10335272986) (lf 1071952929991475342)) (node (lf 5839167571) (lf 837765192095219756) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 1026938369496236086) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 1089564) (lf 8560172032700990390284) (lf 1812111379)) (node (lf 94905178124557991190806554) (lf 138546786959388) (lf 8560118003799113007142) (lf 94905178124557991190806554)) (node (lf 136903762043081) (lf 15301640236) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 117661435084876) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025429) (lf 1026916381478387758) (lf 114358739402766) (lf 33537051025429)) (node (lf 127007486189767) (lf 138546787287068) (lf 1044938474622795836) (lf 127007486189767)) (node (lf 134705543946405) (lf 1026916379263664174) (lf 134705543946405) (lf 134705543946405)) (node (lf 3383707) (lf 8855473100950141190230) (lf 3383707) (lf 3383707))) (node (node (lf 3288670247) (lf 12482723847) (lf 8560262109091584475156) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1035914782559338526) (lf 15571075176) (lf 8707854109071898132676)) (node (lf 1941731) (lf 1080977167783411764) (lf 1941731) (lf 1941731)) (node (lf 3211577) (lf 10067140630) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p36099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421e282846f01093fd645987f899831b6c451c8b311461a9a3f6c8c30fd91e5e45d8796956b1bdc25494910b1d1e3645e878c941305844f2c0f501092556660952f0d761acc30486ab0d121a1c3939537043e03e44aa89e5010a51bc02985a31fea2ad24aac95513cb01040219087203a15bc82849b586320c5449b495581f21aac3598727043e54dc39c86bb0c121cec042946f0046014c2d1833f2a723fd45048ab9136a27944aa81d3062a0cb495c4ff5a10e409c2c69058998354bc35d86b30c121aac7fa8cc10b9e1a2434385810e4e160c10f80f9008602140119539843e0772a97c6b30c121aac2ec8687076e1c92660d52f0e763e6482395391982375aa9cc3152a7154ee07b8084aa7354e471e4ff5aa5e1acc39d86ab2a6e173c82382ed0e5240fc0ae8ff5056638f46eb95398632328aa9bc6b30d561c940b1872699830c7c66055358a2a41fa841c533210554ce53d8a79010954c641f8498aa5f1cec193552d8f0a22ac41d552b867e1a22a94c04d04fd2ab65558aad0109549e076808482f3058c042417782f2009c0bb5525852a0a4c04255238cb609eaa90c2a505465312a28c73928a1547e39c87030cba1da2a7dc735065a218a16cc6fb05b152b6a7d8768909b22cc42648878bf619c4a5688869073219441c551d902e2042a8dc7fb2a33226c43c55178a525022a47c735065a523aa8ac73505420cac17b5513919a201c3aec7330eba1a7c17b5511a87222faa19c73b2865543e1928752aa1b230c42e54938ac2524aa85c6f10c921d6aa84c0eb01a10b6609682d8aa0f0dc42c755058356025c0ba5433a8660c123a8c6330ea150d631780a72869540e22b8436aa030f041ff542d876a02123a9c73b0ea61d54358942c8f6f22ec3db47878f0e0192400c8ab1001201642c88048edb1cec3b654ff8b36178a3bfc77f0fa553f631a8686a9f71ae418254f98c861d6aa7bc15f05dd53d632d868c911b22342fd47678cae1d9aa79c65b04ed53c63828766a9df1b5470747798ef22302a76c73b04660c22a75c2330c3153a606684388ec31ccc3b054e780fa02040de54278e76509aa72c6570ed9538e05d916690c71bd43af477d8efa218aa70c10d028152d632194b4a9bf146c9fd54a389ba12aa285c62d2945141e28380810a15537639d876e861b1cec18644d78e761c143b544d189ae1adc26854db8ca21ccc37a83370eb953660f4930ea9af0f241e38032a9ab5264a69c7330de219243ae54d18ac2164aa67c5670cbe0e1c38385a6a99b43dc0c1937ca997085c1088582a993159c2b581f2a98f1dfc44385faa98b0f141e18032a98700bc0ba54c1a92e234aa5fc5690ad600caa5ec6f30eb552ee463882f913620baa5cc5130c761d52a5bc62308860efc05383daa96b1bd43ad54b38ce652c646088c3112952bea018892a95b233c44954ab8c8652a6399875ca94f18e430c54a58aca1b8c31b8582a9471d1445f94a18efe23343ad549f819a5276119827aa9370a1433b5499a91223323efc7df292f22cc43b5495844e0a141314889911217eaa49c3710b25524643c889b109d1d8e3b1948704c5523e15082f685ff08ac15082fea91b11fc254548b8c0e17f4a45475b8e661d6aa45c6e30b05522646788be8fc3226c3f054878fc2226c46a548583e219840fa548380a207c433094588f0f22443c35481869e0e2a0efc0410422077a085c10b02121b1a058c65b016e02c431a8095046a1862095c03f025551fe35c86c5099d51f625984bb0d8d519e2cd83af28cd077e0e181dea8f7014c1aa83c1071151e631c86350bc110a62148355071151de0e4823aa8eb177ca3a838f071a107c1a783fea8eb0ea41d583fe8bbf10a42ef54738cbe51c61e08618a8cf0144a33546f80a208540424125820e0492a36c20b05c551ae083815b024951a603e807b00d2519e0fa80310719519626384c30d8d518e1d5841f08f1518602983af0109517e01e80b0a8bb0d1499f47c7917a1f1aa2bc05128ad51661089458a8b70d141a09332a8b301440e181f4a8af07d400d8084a8ab014410981f6800f003c003800100ca0dcc3c088239176208a404c7390dfa5142231c46301091f0e40488c30f85514e3bf88bf0e8d5146332876883330cbc05d81988ef7074c18e877aa89f1cdc31b86e30ea1513617582ed0109512e39986f506721d8aa24c3b90109511ea238747117e1dfc403889f05ee17dc35354478bd617bc35382f7288b228c459880aa887041409454378e660ccca1b94228ef70d6c36c80a70abe15d4435877b28831f5c41683dda82617e41ee543f80f21422447c8310bf61df4447543d823a47d2a1dc47f09ba12a2a1cc8cf100d50dea0b875c88ef50742a0447188e201f423b543588820efc1ed54338d621d42a18c4410a8d504e3179412a81b157c36d8629281950be39d83250ea250b63028304a85713742a054298aca1602a13c30706121ac43028756a84b1ebc455879aa8471ccc1998167062e08a417d5421863a074c08e919ca83f0ecc392541da806216aa0dc7370ea5506636b862d063e1d02a0bc8d1282b230c4045413814e093aa08c29d05ed503e39b8750a81b074c2ba540b88821502444c8c31111502639c876ca80f0a8c0fa5405869e0ea43708368a807233c4665401814e06222efc355072117762ee80830bbd) (ReplayFast.packedGroup 6 0xfc09440d3809a034a06bc04d01ad169e2b385a6a88700fca21413b809e04ea09ec04f027905060278140827f013c09f40d5809a0352067c04d019d034602680d0816700f405940b7807a02da093c03f024d04e602781388b0715942c145878aca161a2d2c5670b49168e2b385a28b43159c2d041dd808207720f2c04103c9078602081e083c701040f1436780860d9a1b2c04306c90dae021836a86d3010c1b4436d80860db2182c73b06090c1e39d830686131cec184430b8e760c2aa0cc731283116162b285848b1315942c447578e6e1d5a3aac7370ea91d3e39b874e883b013420e52e98e624ba292dc73124b53f760208fdc8b0318c42c054c980a25322a02c0432809554e121823f21911dc63b88014aa1b033c04c809b81361862a6ad3250cde4c72928c4e324a1515e9aa934d0e1a4cc2a29c6c7022e0282a22c611047208dc36393f9890a121c01940a18c22183c05094bea6ff19242c8441d81da107497a441988320d561aa838aa6171ab435a8724a5eb026c06852e98e6a3b6294dc6510176512ca438266a52f1b842e78724a50318a40e98248a4b71ccc7d7521b80a61342908c3bf0882104a8eed16b04b24c4a8edd3f925ba15bc9e6472d8e02134c35787288e571cac354872ca3370eb41d983569ffb140c7fe511582ae055439450fd8a021352866c659078210e285fc50109a13f76036802303c126d688a91dd081a476a2aec1a10ab9254e1ad895292ff007c010817492a747ac940817d21f9201e32c84570d19118632c84610d19019e03b807500e201cc5458067106a17144bf880700ee01d4038807300ce20d42e2897f10122a2c021858112a626d450289e1153e2aac114832d291e28464088817288926d63168809136a08a45478a11291e2762508c6d3140f1cc4a2949b580ee01d4038807312fe20243988a0714221bc4324850a92a7010c2c08953127a25444af893b0da60cb4a6a80430b02554c4a8497f8522196c119945704ed25a649d8933065224f2466c5610c9a1be446640678d56019c54548c1aa1a2302466c1e90b2121e60f4921a900f26d44ca831f12791fe6398937e8eff1dfc40347478d5e12dc3944593919e2334a69406780ce01d400d81f12a82010401e80430b02553c43c85930e8e0c7c4b289c313660cdc0f4929b048e43323a3c03f008224cc4af893712a60cdc0f4929b056e46ba2c9c06700ea006c0f8803d0082010c2c989690dea1d1c4b289af1366194411383370abe07a4985929b219a15bc12085910fbf1f7c131474780ce01d400d81f1007e00f4020874712fe2a7c19b81e925364c0c86691af04820ad4974833f25e91d1e31681d305361b5c0338075003607c402087f90e8e0aec163929c8e8f1cc43fa881711961d1a4b4c03f007a01044c789c315562adc0e981e925364a648cd90bf066a24bc489817d24b606741a0921105924a5a2c9c731008224cc4af893712a2254c32883370dea1b5c31281e90b264a6a43cc9e1132625a449d862503a6089c18f8879049225a40338075003607c402087f904ae4a7243cc7310fb6205c46594188ff3010496647418abe219c3f58573057616a416d87268b271d0414d855f118e231444d88b310f21fe42c9859105aa0dbc2d4856f056a3f72aaac6d32aa71894aa8c7310e8155062b39540aa9f1bf480e554d85021a22aa5d2ab24260b2c94c55498fe21f6644d87d8aa8f4b0c8ec82b526bd551601e804308ce1022aa1c65908ba10ea3a1c7310e8550461159410a43704b41b8921aaa83171437f8954aa7f074c961553d8cb2117434655358b8a544e32a8688a913074c954537f8e825224a895377a6ee4dfa41bc89b106d4dde2b79376a8a7514c403552f854e1b1aa96c73504560ca417b544591b2534a97bc2bb10db21b444d87f0a3cf21ac45987d6a363183434650878fc22032841d4450d4d41de02193d2a0cf196422e8686a0a30474487501d8cae1da27eec03f008646c48f3858d23dd25ce0208043252e4bfc2b792f692ab19542d148778e0213ec39248358cb60a4434445818aca1602397c877116620d22c0c6e10b9e1602355c6ab12aa1cbc342894b007a01044b94fd7913621b24b9d031203a09047eb472f8d5600f402189550b8a1ce439786130e76100c54589731456288c4f989410de219244da850a92e700f4021906720a20f447eb478591561e1403246b3aa5a0192355c6ab0d6654bc4aa85db0c1225cc3468fdd204d416643588b3118940fe0aa8084a04f28244f28728a003214c3d5c8bb0f553ff6282808493cb057c4f24fdd8c12184c0268053086e3f743918ffd204e4002450c8c311421a9a813d06720b210347f050018d7a013c02986b309aa28c483b84a520b13ff602790009fbb013c4ed90011fba0b2c81f4fdd80a2409a4b9c9552a5e3ff435986ab1fba1ca4342944d20ee40c435e86b30c2a1824027804d00a2014c8008fe1204e09e482c84d504b212944b9503990aa1e8e45e87a2a05b0c5465f502199560c546644fdd9fba3ff6237846b2a693f7639186850bb6420c2a79087009e3ff40268fdd204201443048615009a09e481c953d205940860289020a10754d422b90830c12013430a805104f2013c81f903120023f84813953d859609644b5553981fa04c2841c739010a1404841553784a20a22a48c1570271)) (q (ReplayFast.packedGroup 6 0x194c55a563984720c22b1bc5a90b4558d619096338dae1d0ab18c86b0e2558be05d865304c958b62f5873eac571e2445f5629810601fc288562783d24c4ab12c0bb0ca64842a51c12d0df611fca51562385363762b10c16724fd0be615082f89dcf055c09f4e4bac42392c1898ee6ac430c8418d8dd8ac3f08540fb561d80f601fc0de561b8bfa181445356198d521ac43b496178c1a0c12b0ac6650466229a68cd61506420c7468c56159c960c8c652561382be06f403d82eeac2301e423d560f82ce0be2b06c1530271582e03c8510ac1308a417d56078cce1862b02c47f0929580e32483230a151ace46085448553210c43588a309320aa4389444f8d66113ab00c8d10ef21cfaaffc6250da61cfaafec09901ad57ee049945eabf3057c04255e58dfe5792afbc7c1031157d61c38432abe7170439255f18d8e0d4c1b255ef8e0657b632e876eabd7217442d877928061cfc2f4875aabd30dbc25455e78b520dbc2d055e58b82575e2d085a50bfa1984a6595d703e1578ea4c9550abc319842d055df838e0772aeec8451191576e31e8618abb31bfc2e087250e4e136c17584a906de16842d285fd290a575e0e18582abab0d3c1c455d3aaee1104ae8d5631191573e428888aab13144cac455cd875a0eec2d055cb8cba1c0c2d385a1042e179aae4c5030b961c92062c235018a09eaae3c21703e157162489208ab8704748eb55c186425542adfc6d52aed56f61ae881500c956ee31b86e30e9d56e61d683af0e4956de454870f2b6b21cc45643638c720d8ca1455b3846609faac6c6372b1956c604b80ceab5f1b7ca9c83bb0e5156b63bc88aeab5700bc1c555a983765132ad3c2230bc1569636685ad0e21568e13d827d046207d2ad0c15b024d567e1198304ab3b074c3a0559b812e035a3f4c7830fd20a22accc5ad288f189ca2348cf919e4ffaacbc62d2aa156561078201113d564e3b98798ab2304ccac7c7ab0ee956363719428ab171c0403f85010e5651d439455898c761d3aac3c0972a11561604b80d0ab0711541e08432ab031bf43b7557f851e0a34042557d8cca53c2abdc665281121be24a884510dd55e628b874eaaef18ac39f55758e0a5142ab9c325289d55c62ee85ad27fd55be07680d4aadb18eca07556b8cc653c2ab4c4e327e9559e07b81bcaacb139c08e81d32345558e3be8540aac3198c293876eaabf02ec8c3555d84320792a9cc6df0e4d543611085e0aa0f1b3c273870ea95b0394145c7830fd20a2aa4ac4d1099e121c09c54758dc21782a23c35b0ae15046271870ea7b708640ee537f8442179298fc6fd2537198c3b750fd81d6035255ac227111910d6305843493cb4c7c2c693da919f4dcc38693f491870d3c1c648bd89be1c3a3a0c6db0e811d8e399876291771cc4a2348b3809a5432458c5611569142e398850a816300f405848ab866a4a6a454c6f72a0d229e39c94ac914b014ca3a489f8ac24dfa3a3c6b70e8d226e39a94109133011ca9c4891843e2792441c70121f92206323949485ff0ca417f48638e66218a17dc73505f515c62af8570823f00dc08f458f8ac2163a0ecc03903b1075e01c81d683ab00e40ea435d80760d721afc03b06bd02b601a80ac815300d405440ab806a02aa099c047026504c60238130826b011c09a412f808e04ba091c037024502f602280bc8183011406040bf808a02fa061c045018507ae02481ea83b700e40ed4121806e04821bac04b06e90dde025837686e7012c1b9437980960de23afc7330ebd16462b085908fab230c3ea47bd91861ef2420c8c3108121a646188688f13233c3c44873919e21ca424c8cf109100564488014903f224440f47cf91221f3a3e4c8910f911e46448879090cb224444147e791221f9a3cec8910f39209e4488826903b22ac4404817915620723e6c8ab0f991ebe45587ae8feb205c3fa47db902e1f6a428c86510a1211643288449063219441847c590ca1f123e0c8650f81223644d888c910b226c44c486b916622c23f7c8b30fdd210e4598842904322cc4354815902a208241ec815107920a640a882890b32164442481390b2204a3f4c8590fd11f4642c87d08f9721643e54773917a1dca40dc8bd10351dc645d87708d4f22a4353488b914e1a9a3c5c8a50d4d1e2644f86a68bf7222c2fd40658f1601923c1c78900c91e063c180648eeb1e0403240158eea00523bbc77700291dce3b980149023204440b88d929510bde39a82f685f31cd417c42fd8e6a0bf239fc7310e7d1d1639887448ae7157c2b945758abe15d23bdc62f0ef50d5602983548833014c20c52f5809a4bd28cdc569233552460279490aa9f1ce4aa7501d8e724072a84c04d2a1125562b38954a19b115c86648078c6a201aaa2c6352a891aae39b86aaa9cb1ce4a7247518e6e1d423b3c7390ecd1db6332876ca9e31ce4a7854838422520aa42c0512909556e078945ea9971594a65548180a65202a4fc667293d538602794e0a9731cdca5c55598c9e52f22efc0530bbd10a60298428a8d700fca355467842e519a092c03f0249555e048945e83e301440f841f380a207ca0fac05103e907e602881f8871b014c1c6439180a60e421c5c05307150e260298388871f014c1c7476b8e721daa3b4c7390ed11dbe39c876e83ef01440fb540780a2501a05ac03d01690d5e2b483568253) (q (ReplayFast.packedGroup 6 0x1a1abc9d5e30eb51a46a92868f8d2217f434757918c6a119c34348a98ac222a2bc7c6df0ea15e3627182e126d95376331853129b95e2e39f95ad0e1d5e26382876aaf0f0e1cb3c977f09b2169ca488217005a07c2adbc6450ac216c4adb578582aa04fabc1c873117d5e0646388850ce15dfe1c38707099d5df62d48670aef716d438754738ace51caae2d3d12b8a4fd2bbcc8bf2806542abbbd74f0ae55dd63f688aeaee752a42fa82f6aee31fbc43588a3057a1234389576f8e2221ac44b576d8e0e1682bb5c5bf0caa1a1aa78c65729e15da6293931ea83f0db41da941eaecf08740f25765ab421ca2bb1c2db09b61ca2bb0c22905ed5d7e1148ae6aebb190c37485b5295e52a2badc4552a015d6630f8744ae975d2c46a57498c3e5d243a257578d720c2abaac86911295b6eb6d88d2aea716d42b9974f0e215d462da8570ae9f21a4457574d8b5615c2ba5c8850ce55d261918c84ae8f187c39f57458dae0c54aa85743a83a1d6aba0c61f0dae1cfaa57d4af0ce15cfe36a873eae7b11c423d80ed0879044608781112e771c7438b86c683ab0ad40ea57398222043c3635737811e039ca2f479f90521e7ab9ac1ef0cc209dab99c02d03465832b98c0fd024510262fe860b08051006204860308015cbe1fe83eb0c315cb6151823706155cae08f82e3100a1e9ab94c39506960484b88835cae4f055410a82eea8e30da41b2863928e15c962bb83ef06cd5c8e302861708095c86016802902f55c7e1dc847b0cfe19e430c5701876a18d4b80571d8c62178a3dac8290f6910ee248834b06b910d621a843a8f2b0d7440a8794ae3701fc2875719838a1862b8bc0f308f10046097801103d55c561d7838eae2717f4305840499c35c4c27384e319c15c4e67584dd19ed5c4640a87a8ae1f058428753ff8cde4ffab86c08300f611e2a59c61f29650f961f283f50c315c2e1038039008e051c3c3570984460eec39185e6ae0f108c0695705804a0212b81d5190f155c062bb8366adff044c36356fd81fa04823c9c1c703c1018610881f080bf018402f806303aa1f2c3d387932df7047c00580a8adf3128428456f78e460bbab7ac0ff02fa0482b79c41f09920e22b78c09101655bbe04e8174addb1f2c3d356eb811202fc05587998f1a1e62b74c11f2d4a04c2b73c7050ed1030604480c0adcb023c07380d08ebb500ca1c875cadc71a6c35196e1a952505ea0b82f6adbf08640f054b3a9661cfab51d4d72d4550b6021942c80271e1c03287b1105204cc0098372adbb15ec1b656db90d61c42b6cc6511b215b5e3998facadab1c4cb69c78911595b4682c8570ad9f1a7c17b56cd811a02fab65c037007600e48d056c98f0621642de4f67ad92393c36e8f66ad931b3c3688e12ad8f56b43a156c5a7f2134a461c3a911855b0e43588d2ad8307040ea56bfa8520d8c46156bd808600f420142fb865e08ac0cc87c305f55aee37a9586915707a445556b98c5a1d12b5bc15d02555ad60b0850900fa06f2b59d4990e890a7e053818c839f0a7c0e782c0ad630a9418556af89ba0474b56c47f09315aae07780b6ad53054c09f56a781d20352b52c7a30f595a8e32f8618a4b7039c05b487ba4b621ec7d48b99064a3a3419c93811c520c74681525b9f4e063c92d56a18ca252a243dd61b10f55a7e3f782bcad3b047415e569b8ac2573ab4cc2090f0d21ee0c7887aad2f08cca2886b906195a563658742ad230c8cb48569388fe593ab48c6d52b2d5a3e18383090d7218343b456638c4e598ab46c23306195a1e3c39686ad171ba43af5689822a12240158174ad0f215c27956858dbe1c92b41c10d02755a06113962e9d773aec2208eaeacff1834186567d839a0d642c4567b814e04740c547638ca21d8ab3cc65f0e0e0e1c2d056778776179ab3ac1d30db615cab39c33910c559c619d875eacdb0cecb36566f862a226ab36c6510ec159ae36a8742ac370c94b0c961b281d59a637588a2accf03d40de566583a60aeab22c62b2c89598e1ad8574acc337b42208dfeacbf1de4aa8430186021b1aac3c73f29321d7a92dd25b18ba3a34ac38fa906724ef2b2ec84111a1561e62e9587066a1db46cb5587ac8e3e943778e291a060a6c1709419118a3fd4a0482d50cc6561aa22d4450615585e3b594090d72585ab2dc3c12beb197cafa55e58dc25792b28c8411095591e37e876aabe719943b7544b8c5a1cfa92dcfa72c8e21ec92d85190a923a3462e8fa91ede0ce437a812d28963e943af88d3109a3d1c23f84aaa8972e64714829b0dae512cb2886f52cb257cc37f8f9ca897231446995c10bd2512ab2cc6492c7a234ca2555d98dc25762b2bc6511b59591e43d85191d1a148462e8fa91f4e3cccb239620abe758f44518f9d0abe57cc7ca56558d961cfaae0c6d72b81594e3a183231a055886327944aabe71b84af9487b8a32148c2938e8d1ede21ec76a8c5d06562e640bb962090f71bec62e812d1e66547c7ce864b06e2561ca68887b10a212c4b28c47f1e8d561ea8f8f9d03ce07a46cb866528a208cc35c827f04ee561c186564f825a12ae26f84aaac470a84b11564d825a0dc4258564b82a204e2b23c8d10ef2591ab24c62d1a05591e5cc96351c5159163168cd4ac87530446656418e0e168ab1fc6f903d22334a8dd51b05a958f62b086f9114558ee1958ee8956b) (ReplayFast.packedGroup 6 0x621e32c83c1310b18d430c553b82a654eac41c705203909ae135988181d622cac3fc3bf07a960fe36f9588ac57570414d962aad9b1abc35b87288e8f13443808747099d09f6b668101307d09d613e860d04e961f62b08641298d61eea0d86df1c551d5e31b8756914f1994119827b0686229ac3cc8c71fae15d2ba6c61d2e9961de23b94f8b0eb03a4ac258738522548ac38c0ef2aad61be37b84df2b6d61b63659792b0d7517c20057df81fa5f7ab7ec1452df961a6264813ab0cf1e1c42b84f486a30d94c188351086561963188582b0c70e24c05838cadff0454b7f58618112036c055585f8c72160ac2ec34b304d616e0e081eab0b300ec1ce8786b0af0eb40425855811a600abe2d7c51f39614e38d8721021561460ca9802b09f06940de584d885e069cb725039824240e4279584b90520192c24c78f01560f2c1b25847856a0ba2c22c557308705842885841877660f23dac7b506ed60fea12812eb07b0584c0045978b2e07cc32d85e4b077162c0fa5839804e517ab7bc1632ded60de2cd81f4b05305f4c145835876a0da2c19c0ef28bd60c61a783a906c960be1f88472b05b0ecc284582b81c60f440555829811602aac13c39706e560961118084b047051c107812f30430b9cbf5c8050f655f7e0a297eb2fbd607e301843cad070674b41581d8112036c05f581b8b9e24c63188688925f24c44978084b033198ca045817876e156c2875815838e0a9ac09c017003e0212c08c35106cd603e025834b2b79603611185e2b017197c2d140938126025430c58098af60d9ac03c2610179601610890cab007103405f56cd83225b32beec0372fb9600601e80ef01095ffe3659550aad714acab557fd86a60daabfdc63120cd09ae135826f0c315fe62528130afef03fc15a811eafeb15340de57f380620782b4cc0390292011c1d39698a5eb10ac97a57f182ba049aa1fc07d287d5fbe111821b0b055fb62179584afd75a940904005904e1e1c0028372afd318d420357e7875210bcaea544981f25122bf2c26d03e600a40695033811a02f2808c6e303c13f9e2b9886990d221d27f2cfe5202240cc15b8fe69eab16c47aa57e38566052c08f57e1828a5f7e07e812e9e2716ac7894e3b8aca159c71b8e3b0b6238e2beec7870f4a0482bedc0e7011e033ab6fc5650ad65b7a7f4c3b306d139261898ec29c8739247214fe5afb63fa41588fe4afb70acc15a9012adf71e143c0878f0f465beabecc08f01a55ece1d697b2afaf2ee4842575d8c3a5d725dcc5650ace2ee2beac5590e9d5f4e0ac812aafa3061cbe7c7c1101d3d867ac85ab1ec15f36098900109e15ef6083812897732ee4bde8ba98b6216d45d44e498b563922be5c0db0f0d5f263cb80bcaf8f15942b58aa4af8b16b42d88fb2af8750e43f557c1804e02cabdfc6b50d82159c2b484d509a6107c1c55075a10a41d4386903caf7b15942b38bb1976216b45d557bb8aca15acbdcc21d03c15ede2b2856906d15ed642c8782af67159c2b484b907195ebe47488eb01095c9e1f695b987620d9a5dcc5650ace2ece5d68bb90b562ecaa7fc15b025551a61d880f307e211ea82ac1f504ed3fee35a86ad2b713f861d68724954b086c0f04a978db615bc15d4a71a0aa41bc2528ffa94b7020403f85e094a703e423c47578dc61d5a526c6430dd252a240fc3af103d133602384cd224d26f63c1880528d926c62fe860504f523760e582a6903f085ca7f459f8e1a15bc552459d869e0da2266c04b22f62a5c266457f903e215a266c4cd0092451c025917b28ce462c2cf91830afe020404183a9027a45cc016810503ea44842ce849114b61c34b9391588aff167c8c1804b22f601248a39467231615fc0a9813c8aff1334025917b005e00b4082838d224216742668049228e5c9c8ac870d14b626f424882b522e644ec2bf83688b3b012c8bd8049228e167435494050dc25ebc8b9913b092215bc529459f809645ec024914728ce462c2668157075a04f42868105280a1c84370912122e645640ef913b056a15bc4d844cd8092451c025917b1fc23f7c2668157097e0eb409e802f2e72167c1c644cd809645ec54b8049228e133410a82170e5645648c1918b0e1a296c0a9813f14e206dc26e8a4c899b3f7c7f0804b22f601248a38153099a456446e813d005a5ce42cf81f491bb01248a3804b22f63f847ef84c5039607d4bd89726899b054c0249147009645ec7f08fdf11ba51a42669739036604e2a34c13d28d2167cb9c48dd82a601248a3804b22f63f847ef88dd03ea00b40e584c5027923768c18049228e012c8bd804f1fc23f7c2cd859f2f62462cb9c870d027a23741c08084898b131426686c6952f13248c44a67842a07d2526d1830092451c025917b14ce293426f8a972f62230c8b98491224204140a8813caf63166c2cf8724a197070c0ee50ada1960b4c85657af83c2077c10e85a2af5b0a8c11b8304af57169cae385a0af53162410e9428a53311242228d64a4bb4974861817d2339484e95c929905a6484abd3c15d02495d463669750af4b1bf43b450efa1de4b0412093369907320c6bf81d31a4d5e8e27397438dd25d0c2a257a181d256c2341c6830cfa1862bcfc04f009a06bab18d63111a55e76347979b868a1caabccd44d010a176c39557978dea52a2afac3c108ae57d2bcac6550b8a)))) (q (q (ReplayFast.packedGroup 6 0x59c17d46a38d462282cb7c5bf0d15645631a8457322925563818954b2db115ccb5c3c1080565a61d8836cb2cf563c09856ff8a624a6a04fc09f2dfd46e6c5683bb2371659632e85a0b2c71bb4b6988bcb2c30ecc1b6488f911e61facaec7050cca6572cafc88510c121be27386cf325616d44378fd70d3a22d4387595d8a5e1dbacadc04300821622437c6cf06b621bcc9548b381d222cac8cc47f323112ae23f84aaacd31584b345959917a6536ca68494b2af1fd446548bb85421b5445d59558daa1cc423f991a8d4717dc35182f6917711fc45d595382ce2e7aca8c6e12f51653e08e89c2b29b16a41ac9428b2971bfc2d05949877e223245dc6fb11755d46387848b2ea1651e02880530b4d1f3e0f587cf0f616516377829b2ee1650e0f48880b28319042d886eb0b2164feac2827ab27b00dc01d849cb27716c43758710b27318e42c2591b8ac2646ac9bc10b025154be01780312a5d64d6221987eb26718a42b85931892a64be422888ab25b1584325888c86c300c41b097a8917b1b3c45e59018d9e6402c95c35b2ea164a63338432917b1bb445e56ffadfe05eac93c081237301fc2f3469f8c46074c2da97530ae61a7c97b509fa372643484f59258c3a16d4338592390261ecac90c6450b6a18741ad84432ea25d56baa8670b23f4d74a7f91d4b23b0d6424e591b8dee228a3e5c7e1110a098c33981e72c6d17ee41085fa8eef1f2c3bb591989be1262bb8c6cf2ee1645e1e6867689571bb4255591587821012c88c35b322163ce053862f0499499e317888ca37f07a4c7950dba37e499c0be90da87d30fa41fd8618aea71874ba95913812602cac88c61d0b6a5d44baa8672b21f1e24433590d81e202dac85c5fd0c160ffabadc63b2eb564263238672b20f1bfc2d15905af5263d41b254c38056530a41ec0932ab51136032883d0899640e37085c12bca160c2c383a9069e18e41b259018dda137c38950e7a39649b40be90e6a7e3137c9f858ff81e6555a7e3c5ab1f8d21ce4398892b1fb09dc13a86672b093eee2d88fbaaa1309dca84827ea9171b8c31b98f526fe4f6ca4558fb8546633418658f9812e09d2c7bc5e50b05165ec028597291563d6bd48083076a07742c158f38dd619042d885912b6a1c42c78c623049961be367986eaf531624bd481dcb1df5464a6858ed8c6a19641e090cd08665cdc2ce8402a9d3199ca7458eb812202d2c74c22b0542639e0f482d504c663963f087fab1c74b3412390f89cf339e41958c4e8193032421a58e1ab36035c04c830ab1bf041409d557d8a4655f2a8ac2810d1d11a631286d30ae5118e2348462aa235544a889514b1bb0c6c18c8af0b1b76334b9658d98b6a5b6eb6d8a4c8fbf07a43ef98b8b1af18cc80e86a9281d5d2e321861d149a16d4ba558d5844e4a02a8dc1e92a36634e2d688ccb1a35544a4c9672acdb5064a4c966cb19f1b6c2da98b6b19b00a40168174b1971d54a0d98c98bfa631e3548768aedf5dbc33958c58c521b6c2da98b72e9e59d2861c0a7063a430ac61c5b531853f9e30e85ab1fce62e2c61c337316e6306b618a4cb17f0c7c1138285283262f694087db8fb6232aaf1d5e3295162e62d588ccaec30a7418897609eab16d47aa58b785c21bbc38856a38ace5a8aa22c73b288962d630f98b6b15f187cc5a40038732000a237c04308dd40e60a69038b01f0e54c07572b82965caaadbc6f72b6d593e37d964eacb31cccb2c48118dea2042c4ec639315d15fe1cc857eb12f0e9cc4b56058daa581213ec19104f9614606f9850b0db1ba4c36564b820a592ab5fc6392d7d5b8e2f896e2ad271becb49558b8102562ac2ac2a1317160de321979680270524009553b809e54eabfbc14b2fed605e06f9854b007037cc014597842e165abfcc1492ff15fd60d097f4afcb03acbf256eb81b65baa21dc3990875075610381d4ab931bfcae455a58dd65692c04c3b30a1957b638195ecafdb0ebcc4e4577877215dab92c3b92e4910861d78420afb30584c0b56f784465bdabe4c3b530115dae10b9836ad8307f4b6057518c3a5d420d5c1ab2fd922a632588a8ade718c4bb5564587565bca060c0db018156563789594913f187cb2248998de2227a3f2c14511310bfe39a82fe8513037414497c90fc9133602284cc8b3b0ea42ce40e781ce5f62aeac3b32f6d1aae1d495d488330eac20c46018c021aaaa41c1c3290552061d49480b177199c066827e90230cb4408948eb17308a419682f6b16f5804bcb58b5abc65e5aa43d4872c5d62ce2e88362b16360c42d058af8b7e5dac1f694288bd317a42f796e0abdb14bcaf658ad877614420bcc21f02f162ae11085e68aff05241a584a506be15fc27947f791421fdc16a585f86ca617c1b458a9874603943ba58a781e602dac52c3ab083e0e3a009c4a5020204ca002c7070b49000e02584a50026001400187b10265628e02381490f0962863708582b13f08d4139809ab13b166c1c5589b81da109c0d59584b13313ec26857058cce10dab6ec3b52db911be233846f2e0a0d92c4bc20f312b053c3c24817b072049a004c03b102e1e14004835cb12703c4aab58918c1a185c21e588f8f1a6182b78c0f307e65bc22bbc3ef0aee0db2a24c2212891027e04f809d0c31623607b847a88431654210838ab11712e429a406183860182c44c0ed08e5) (ReplayFast.packedGroup 6 0x33f47118b931b220c7408e833723a101b619297ad0eae1cec11994ed2b3e0a9428b86370dc65ea4c7a856507ce1864330948b0b2e63e40364d9f818e62c4643c3252f5a18cc3a8944f28661ac40f1823904660c1cbde8c87066e4e0496691e5056e3284c71823f2ab64cfa643cd2d190e367c583811d33b562c67c38e231f16631467e589d85c20a6c190969cb04f0e0c1ab580d8a322e4c71182e132ed01b631c995b31ee0d840368032ad3f057c0de55d7808600f420353b3ad3e23128c9c51109a9031e0638e86970b137c3679958818f2e1406386e30aca3b3c15086ef0e6a4ecca8f91931f12388c5c9989d1ed1464e39b870532ea64dc7118b9318ae05dc08e832b02ce464a9d9d8271f2149f6a1498312bad031e76782a10dde609c06387350d9e1c2cc06927d0a0e3e447c398b11ed2547c2af85b51142137c2ee8875115e4ecccd282c70e29627608e85612a6149f6c069827018e3b3c3858f911f0e2e4ca8f87050b6a1774cba817718ae0cac0b3927cb097643cc9558279d0e3b3cc13830f20d2388ac13cb85289e3b3c150980d065a2934ce78f86b01b031c7c55719b38a2932af3c11d10d941a6170832d05421ba439a96e30bee65126d0d84b304d342e18b98548953673c52640c79d0e3b3c150866b0e6a12a40638f9097471aa480e40c79d0e1ba45c28da10c663b3c39b86cf05420cb406386e3289e56ec18785171c460b845d185652e31031e767832d0dd22e146d095e71c46342c0639068abcf3b3c19686e90e162e146d086331c460b8468582910cb620d4346976708ca60347c38cfd03a64ab27d8c5ad0c5221b25d1cba310165d8444d8c8697471fbc7fa82bd05aa04745d181e91611343611488109a170b841508d0d1f62342c6cf97612a3707a44058ff505a9343617082a10e6a157c68697610622637a686cd0d2a36321a6d0d51f1f223a1c5c28da10dc656ecc4e85169b433684af398b188fe3da26d0c707170a388cc588da11f0e33f4780877b172562c65c298b10dc66274add58b18d9e2e1476786333161661e0168172b163388c7c38b9306260474cdb8cfcabcf3b3c15086e90e6a1b3c7118f8717260b842af8313023a1e24cfa506998ae2e4c0bb851702ce49e2063c6330522196c344868d018e67f41dc80cd08e53dde1df86712bce103a063c07b018e568a6d0c6330dc662c25c2ce871f1e661c7679a01065666a462b99ad1b426574385850705421bbc39a86cf170a23147bb847f09be228c28c90689b431b3c6d059ad8d9e57b432e87031f16187c39f88c5335a3da2d00c2a133521cd433584a8b3533a1c1968f909eef231443588c72a323ddc7bc9941058e66a25c2c7350d9e66bc5c28561174536861948da31b42187c39f88c7118a54644359a00b1df115ca7e484fb1de213ad01d57729325562d00d93b058e65025c2cb85174a2e8c2d89962b3ff20d4cfec275042e568acfdc31f2bc522ae11388aab38718c4ce159f9877211ca824c47f3236234a254d51f0dde1b3c3858f8b1f12620ca7285610a0e3da423f84df2092222c62b88510a6212a41b88f2caea31b3c2da9750b3ef5ef409482a5060d67d63f582bcb3e71cd41149267877e499aaccc6cf2b3167c610b81f6ac9f07a4ca042cf859e228aae7c2e126c9412615084df08fe1bbc367832b2c9e4124ae759ef8dd253e2cedc3072f5a5ef4ced59ed8c8652f2cf5c291100d63b622b98ecb2c71b3c23f9962b3d3159c2ee9084a3cf1874142967523ce4a02cf3c29d058165663c4883f115a6562cf2c1e32841678e08e829d10db074cb3a886d0581474e26f91d2b3c316741ff57c3853a08a40e982fd2f860b02ceec0a706b618a4cee59df86665d82ceecfd7105e1f64a2383df31e616a4a8ac43f2a29676e0f199d983a60c748ce59b7853a08a431481d305821fc47eb87d90ae666dc94085a91f120a04a8959d7852253d2a11c1672846062ebe7818aae330a4432d868d07da0f8c2c497192f5167563769530b3a70a7437496e18662194411596e0aa631b3c23f84df0f1254c2ce8c2852e95673e2da855f0dd21ccc36788d511a63f5c43597511145673630b827ab39718cc3aa59c985fa671ea1c8866b38b2344a0a9760b38716fc34459c18ca60efca6359bf8ed21dac3318534b37b18b4cddc65130d966e6316986cb36f16b4b3a59b58c925342cd9c3312d4166c62da8fb0937b082c4de59af86361d0acd6c6ed09be11fc426886b0952579c45e59ab8c3a2232cd4c6cf320264ec7bb58f783ba63d4c7b57e584265f92cd3c0e901a166967c599411f1137e66fc8de690c7234c43159a3a7324e94386935eb3431b8c2c1599f814e437a6fcce33088637e2cced8a7321a1a32ccdc6330e9d54461149510b3331e7405e58dfb28a202a0a8c15131bd665e1c387070cbe5eaaccac6512bc5664e3bd8f86b1631954c5859918a2e1d5ac58c5bf316250a2cc7c0cd04e9663690393f309224f3a345c65908ae1a2a353c7330d4d1a8e39a94150d45662e06690ccadc7202cb7146a78bee1a9c451951d2dc7234cbb945f78bee5b8acc4c11d240d661e28c93b8b30b196ca755983a7324e2424891d8815b022406d80acb3030ecc288597f875e1342cbec6af09b165ee26984d1090a0e2acbcc11d23b165de08e937129fe481acbac52f0ed565cebb888c4b2e3)) (q (ReplayFast.packedGroup 6 0x38dcb698e40b427386cb698e16970b1b8c31b8b84895b012c02384acb41f1a7c17c8f75173e137cd0757cf8c6e656ab05c5bf0b0950060b3960f2f9e5002af6c77f282556d603e960a911f0efc44747e380f211d234fc69f0e0a4074af69a1300da139cbba869f0e0a1bbcab5945132ea38a46958bfb1bee0ca411595b5088a02ec3f18e26b427684434f55ed97321a7cd08806d2bda2b6c19587050dde55aca288b61160e111405d822b2b6a1f8c5cb55edb2ba57b458395b5172d684638285230ed51a7e17c8b9f0d3e0be43679a1334223ebad09c2f90d9e38bc18998af0fd61fd4a1c88b92a5a62dc6ce85a918f5583e150832b2c1d1a7e17c869f1f5e2e7c3679a11b35e23143f798af1c5d1a7e34f82f9173e01b42739a0f9c5e5dd636786ef05c262bcbba8712ae9f19142228670a4fb1904338469f85f23ea4367869f1e1649f431b8f9b2e9e38ba93ec2f90d9e1a7c7858b9f1c5e62bcba787f51f3622e4371927d316d1a7e28994b92b760c3c7178f9b1a120b8434f4839865234da3f1c65309ce15043f1885f0b5221aca8347e38cba168ccb281e706de099c20a88390fc556d637785b12c9e56d4a83594d8c6e1b8c27386cf108621acca6597786b216a4ac659758e0a65d2b63c6ef05c20c54b638712aa5b0a84a96594db29a541a93ec5a90b6249f47d156d38abe5b4cbbd54f18a4653c2b74c0fd2dd1649632284453249160e3838582a9f73d042718f3ca0d30d3c1b342f9a9f641a417c9976b41b196421b5a0b888a19dad04c4490c4219dad03c6430ce167d63279266b2df1954cb759a1887e1502be6c1492f9965263159948a0d3668418d8af506326682643c60b080d1c5636682a105c2074cbb083110b2e202a353c6d1316d0be683482f915ea0be438a806d09ce67d464f42f98e2a0be4a27806d09ce1a9c31999cb0a2e681c6438b1cb40f1b3c17c832d0dde0a84cfa83172dc2681c1f699d71a5568060b38c5c8e2b682c38a9069b412338a38ac715193e68048344715990e683438a8b1cb41b0be493a83171639682e17881b702ed68061898af4aef71b34bbd59f5865a1bbc15082e10da20c4c389886b2dc5328e2248de08d4f139c367832d0dde0a8465199f530aa5b8c83486a72a3a21ac23f88d90e1e16a4d005a0985f20cb4ced9380b3eb329418b831133e9681e353939927125adc24791d8b3eb12a45904ca389ce1b3c19686ef054267d46528a4d0952234c435871305c2328cd02c31716411dde32797a283af1ddc0eb4ca5b40a32941898afab40b0c4418b8b22b3b70c4418b8b188e2b059c0db8bfa85f30c3ccd082f929f62344a0a830f0e2966de23399b6b3431bbc36598de99cf16c44544c838c6654f217cc30f05f21b446738c9e85f30c3c17c8c831936339eced985499070c3c19682a10dde5b8c43587ef2dc20be417098b7057616a40e68c83294a0cb4cd08ce7319e33a2cd0d71903a63d5a641c1cd0c6631eccd08c82b3b7547446c94fa8b070e1c26c42f98b060be403686ef0d9e139c187832d05425b8c435870f0b521a9c23f99db340a341c7b982292cf220443248fa0b1df1964c775a058d9e676c6838f370452193c408458385f201b437786cf09ce0c3c19682a12dc621ac38785a90d4e11fc83496e10b0631eccfa9a0111a25054c2a8c9eb4032934a698e1b2cf23e72cfad06909ce0cb437799f511a2235ca0a877d30aa329464c84450a8167d652694a9339f193c6ff4c7b8c6620d22c1cc7b1a5208a440886490c9e34c4b3c8d2485f30c3c36799db05f2160c6838fa71f3308a4ce7458385f20c3c36799db173a0be418786ef0d9e676c38a858308ba0a847cc96e11b351c56c2a8d068b07547446c832d31ea3cda17cc30f065a0be42c1871511a229345cc4715a82a615457a4583865a160c405951d0fde2364c578a4d1c51160ec2a9069193d0be631982f9068654f217cc6330d9e0c3c37782a10e6a0be457a985510161fbc4358b1d05c20af415d81cd03a62e5437185830b5216fc38a848d2cd22e5a17cc30f065a67d417c985502ce06dc5e859f5865a1bbc405951d0fde2364c5798f51bed676e37798deb1eb193ca5458af8d9e0a84c5758df85420cb42f4955131be63d2ce7c643102157de301860b0d11203eafb880eb38b0c4c69a59c380f601e417759b78c6a675ac7bc4670d1d5c0e2b0970311993e66ceb86310c6a341c7cc8f09062e63dacd6c5c70e0e19541c085a0b34b0c5c683597791a25054cbb58b19ee662c471659779a0e342c5ce59318abe0d6cc98595998a262c45fd48638672218ab40c2852d015d3ec95974f319d64661428af2b1f30c74113828531e5612e367855f30955d4643586cf0abe5d42c78c22b062e029c14282f70efe63c2c7bcd0b0452677440658f58bd2578ac6fc8bf0bea50e4a47589d8d9e6272ba8d75111455db6330976ca4fb1c1c93e58d3839a6682c58c2e13201281e2f48a06b15f0b84c06c11d06260af2a98c22b05421bbc367847f1146202c17f82f702fe54c2503d5e30bea281a434d8d310d256620a0c10f0281281e50382f6a9170c64a884d9f8caa670a643c31120d1218eb49884d10c51fde32198ae8b2f1fbc15d406d80da3a1a063c6cf323101b6063806d2c3660321f3c56103d20cd43fb406d9f226034063832533ee1c2c6438d9f00da) (q (ReplayFast.packedGroup 6 0x1caa0c3c11d34ae23243e08186b4df17e41275a6d894a495ac2bc05330ad575e30b86052bad35366a68339066e2fa26a6cd4d06763062d35c11d241158269bd90f503064782407c317014e203cb0459318db264c28fec11d23f9639616c98e504cd582618b9608a7074e0c8ea8491272969a6a4084d0b4c31934d305a67863208a419886938ca21a4acfdc62d33f5699631683232aa122ee19688baab63033cad8963883170a7408e818b05f966ae37994a8a9271bdca49587b861e0c44c3d4fff8df23ffa46ec5670e0e0e1c32f85830d8e169cb9c88dca82f157ccd543df917e1d121ebc3df0bda0f5a3fcc5670aca178a34ccfd72c551a4e3fc86930d32505a349d4a90d261fe2c1bc32d306d698e30f9550aee71bd4bb95a61865254b40f4908704c5697ebb0951d11965062d2ec22305dd08de15182370619524e3259492b4b7190cbc95a598dba047416056b182525ef4b585a578c565702612cc25092a303ad2ac0312f56178a447c55f111d2b661e08ad8b4a712547465a51984e125460854fd8cae53f2a08c6ed28212ad62af8ab4b49f059c17e5a4d8a324fead25c12d095d692630b83feb48f024ca2f5a459d3e12547745875833e61d2bffc4951d2556b6ad697feb4870ce469d58c18dd26302d20c2f91cdd58161988beaabbb137c1ad95bf2bba5812c60d8c12ef568fe19b95e29d833b0417c8e74b47b0cc4ba55a3b8a4a133ad1cc4e700d92ad63148ab4b46f18141825a358676306ad19c33b066e2b3ad18c317196968be32186511b0568b637499ef2d865deac6fc6f317195ab626e96acad9f0c64c6f4d5fa66a457412c930690bb35341968d5e8ebf1d843af85f52d9d2106420885c911f0d6c313888ea6ef4ddc95c488f8882223a427c84f0961420e39982a12106523ad15c32d1d1d68a62d58c70a203029c8805a278dea3a3aa5dc61d06b652ecadf5a258c861d82d11c5ab115150ae222973f118250aad10c5ab278d52eea5d9934b43f511c82c9550b43b13749a65a198dea637ad0bc61f2e7d5e1e32f9786b42b0e0c26c5a13ab5a56fad07d4992cd567a6375861f0b625e2aca0c61f32825e0c39f59b58a521daa7b0cbeb050a2f527aacf551ec166be5a299a1892a2cbabdac5cf0d1d16eebda85bab04b0ee4c12531f8a624c7acc2c02d27b565be222861f0a82230439f596d8dd21d6acb2d40329f1658e14d86dd114165660b08085075a0edc21a594586fa10d23e6c433086e033429b47af8426072413481f0882f20dc20b40118f5e1f3400858fb811202f2c7ac13f02721c04b9c58d38dbe1d3ac67c2a50619631e3d28122b16f00ac0149904a883029c3179440b16302d4c758239061562be18e92f6b0a3138cae94597a8320c7c0e985971189581e119960688d311a482c95feb09707342d494a49a5318d469458098aca67a2bc8c73b33095dd636a99ae86c318e41b0575f846e63eab69c08d30a15b1e318996ead271bccc7a56638db2598ab3ac6f1336958f631a996ca88f1b64a23562b8c5259d2af4d461010a013421a42a98da20aa2a98c6d72c554bde314967503a64bdaa8dc6350d11522ea1280bca07716b47de502386260c5c6554fff8542546ca964e3786562fb23b3c6a90ecd38663b594090d5217f4a074e178cae631cac44de384565d7a697c70332c91f0e233840508025c4c1e198352f210bfe40385348333059c17f87c3033134a6233868c95b3115c21947e38c5a522a350c12d24851a7e04087e2892b1a8403684e7092a11fc34f8e152eea2e0a45cc1c903f11a8624a847f0d3e2e0c24a847f0d42683c34f87351c2a0b8418998af328a1fd440588b92a5a583c6c5995912ab1994a8b44958d3e1b3c377870b054212544aa806d0a0e139cb6390730d9e1cd445188c5335e512c5744955892a1b3c37782a10e6a2b6446288a32c7a41ec4aa84df170b155c8394ad9b35e1d0ca25831515d1255656c9a0e892b1a7c385849512aa12542b09a0f0d3e41ec5c28f7309be41cc2a495ef1c8a5dd45da4b85892a683c83d85610abe1a7c3858b8509be41cc2a4957b2bde3e4c694807f02c6055c0fb903b1ffe0b2c8114d29b01214341dd958c970b1254d07856115b31a7ca8f8f6c92ab01b428384e720e51256d07869f0d9e1bbc38582a10e6a22843c488af107e2b64036850709ce541c389849505c22554c5886cf114222bca8385a909ce212c451885f170a57a469486570c6666843434d29b42a5b4a4aac3590b521bbc1508735342e563470b9a130b5a15bc70c895525b52ff628c93f295b30a8436787350dde22844578ad932020b84716873505421bbcd0786cf1142212ccb188af32020b8469485a9170a2c845fe8c7b1a5e0ca4a984bfdb42a38dc32e95172d262ff2694c5a909be1b3c2b699310b5a57a4b699a191bd52b6615086cf0e6a1bbc3c487eb114222bc34f8f7315b2378c5c38b1b0c6e513c17098b7061e16a4c6982ba95b31a7cd07873505421b3c37788a30f121fac4058d29343a195ca8b8ad91bc762bc70a4ad995b22c6c195976115e534a639a86ef05421b3c45088af1146202c34f984b319e378ca5c9589061e1aa4a9694511a51687670d98af1715686e14098f292ab077c4aa5a198cae5e42d0bc6ef05421cd470f82e10e2622bc83988a0abd31c0caf49964b42b16c42d68e38ada7) (ReplayFast.packedGroup 6 0x1ad405081052baa0d9c0d0854d0ed214e21b3c6b50d82133ca948a7116bd04162b38b670aca2d94303860f0bfe15a42028367076a3f3483c40a1a09e0dbc3078607017210fc21b88f50086028408286b501721b0435688f50d86010c35d945302a615942b497b7306a57545ae807d353e3fdc2678b5f20de137c3928b6a820b0dbc35a86c10aca15a4aea810509aa2d7c5388fd30a9a5edc1b58b5d16c6539c1e584dd031e5bac7e74fd3a0d612947fc449d88fe12727e6c5ab0d0e2da2227d025209e15942b498e920fa5754b938fcd089e3f4cc1a9953200a410c0c08fd4a00b1ad435694ff06861ca483a8fa51fdf4214d5290629fa7413c05c907d1f9a113c802860f2e4e181c21b86b51fa61534b6f4fd39fde05f47e950059f9a575435a86c1099e13540d2854d2075400e35a86070ed13f362b2859c889f3f3406d8035209e41f4b939005008a02e4303860f086e400c206844f2f6e413c02186b50d821b0c35d86ad00de01f4040945320163fde2a6984e889f400cb9390052baa401c1d186b50d8215942b3856906d660d4a2183cb201a13547fb8149094a3c8c2278f24b2a7181c2ff8686b1d3413cb41c0ef2d0641f2bddd4250fc95b7e3b48532ad070fe405b552b8592608a812d025210154a60a99682a9630ec4bdb504b8a9e068407b903d82c206f2812d025209d40eea7397b6a04b5edc03e80812fea41f280ac0ef0379113e2d585af089d404e3cc80a8a01f1ad4360804f00a613527e4c2d312d53f0e1a08fc69f83096c1444fbf8bfe3efa0d6c6b50d8214e429981ad09a93efe356874e9f7b03cc1f980b689e313c4d1c84f483d7080416581ea9ddb09fc776827a958f181c2ff9015158e3efc3444d118c8619246884ac7958e17fc41a99d7042e6a5a563c6b50d5a6aec5634d1b8b5a16ac7d24ac7958e1c9a4b1c04d00a209fa0f0c1e1207a3a4c82582c70ace15ac68d89629f7719cca589a629a37078468d90850c0e18442b28567158e09dc14885dd0d6a15942b386ad353a1c9a776c5670ad6084c0fa4ab99572014430386112a522ae63618ab89b63654c6314d1b83c21ad42ff86ad0b5220d43938fba958f159c2b58a13842e07d24c8c99106420c4c776499197860c545a6496383f2409210fdab516010786bdd908535765eec30385650bfe159c7e081e1043e1a247e18e9f03d25f1cd51900e843f07847e08db105b61844361856705020c1410f8fc31d3e3ba437c864d065263a210fc21f2076058c17786c31b62184418282810d5a17fca0797bb05b6181c2b28687052a019c1db9525155a2b1c4b19aaf142507867e081e10d8636c43088305043e0a0435685ff281e40ec0b182db0aca5b7cd5582ef13223ef47748e4d062a6a8468d49918d5a17fc6d8940f20765eec3038687106a0a5403383b7132251320f0cfc10d5a17fc6d8940f35765eec30385650ad61a247dd8fc91b660bacd5f81e11c9a3ba418a9aa320253f06d5385650d5a17fc6d8940f1f8218443618567060a54ac18a9a771dc954ae8218db1af764214d5d9abd067e5eeca958db1205f4094817904a9f933f047e44db18aca159c6d88db30b5636aa81dd7bb0d6a1ab43929aa920756af6303861135796afe30386110d86567cd5ec33f04ed6aa62b585652f7617fc303868905260784361952b0c220c143568751355140ee8428fbb9f7615942b38fa520763f0ab93c5650ad25c9ac3cc6250da661e4aff5abb8ace15ac5334ab9a97e5a324f8c9f1157207a44c84fc18aca159c7e05ab9a10a413c2b7901aa97f05bc0b894beb43f1b64d0f5aa39f7a6a8c72648399072377ad55c5651ca26aac776502f84ae40ba813c2230d6a15942b386ad2b4e409cd5657bbaf76184436185650bfe1ab41a0940f060a6aa68219aa920356ade04082eea0436ad48108d1cb56b6ad4776832316996ad618c831717856aceb1599c72ec1284e4e29aa114256ac64af896334f954ae30385ff2a556aa6d589aa91ca16ac68109aaf863e0c646ef5aad8c0e17fc3465a1f8c4a687abc1d783115156b6ad68710a06b085c0f950158ace15ac149829103e53fae80a9035056a3faa7e3c6b50d5a1ca27e0cfc71f816aaed548d1d0622404ad54cfc103a63472d53c5650ace38fc2d58e469e7719043228f3aa993406c81782411fa93f1680d903d056a3fca7dfc21729913eee2b38fbb0b6a16ac7e24fbb8aca159c7dd8fbeb54b19bc8175aa383a6346ad50c29d0db608a40e992812a920aead4fc60f0aca17fc2b483b1080a0daad4ec72907765432d4dc3bb0bc16a661db84789ea73d4c7c6594fb29e244a8f3c22723cd6a5e1dc87f8ad0b13ecb425a958c0a18343444f5380da3d4ad49d1e52386096c8905527876e549ad48d2e126a609048885a8faa165304b3a5a8d80da3e323eec1a127f51f563ea87dcb51704740e991aab5134d2496b8241220d292e0368a4ab50f243c18e89beb50b0c7c19197aead7b146428e84672d796a0e1da8350b50368e438953b3a7665542d3fc62b0d9616c4bc09576b4fb17642ed8084b03f17f4c0f5a7b86e24f72cf4c6cb33d1540e32c8053009a0f04a815563a20e4a1c0be91f8916f558c45b5a798c9e65b2d3bc5ab1da569d6293957ab4e71714ca55a718642698acabc3212c6a655c16050e5805e0e22867d0cf21ca08540f85475a8ea))))) (q (q (q (ReplayFast.packedGroup 6 0x26fcc2a99c72819595637a96ceac03010402186390b1154a64dc811d121550763218672a70f18ccc695329920e00fc01e92bd823a029c85452af8dba1ccc37a829b0f12123c1605051a8324164a06503783ce55024f0c281293d27360218aa70b022aea4e4c5c518f5271e11998ba90db21b454386cb20a2271c4e489d12d06267a4e4c9d9150e271c43689f90e661ba4828855f134e506418f82e1053665ca4e3d05113f221b454386cb0dd21ccc039804300ea4af4462886b05de271c52889e1135e0b8418f90370e25271e4e38a8713f20be44ec49c7a57a22fca0189f9150e010402193290b0e161435886050c6218e49c389a7257a23243e088c510d641444fc886d150e1b2c374831f139a1c4c17089c713920c340b2967b11d927364369051063e01d403982ef257a231c41788c5255e27e454386cb0dd21ccc02184df206e278c4ea89e9139259e44e694b711d940de3f782e105365dc415e8491206d4e1ecf78a56a6534af4462886b10da2a1c36589f90dd216a438888bf28064abc99482e113c616fccf789e8a6534af454389f9117e500c95789b30b7e67bc4dc4a0594a2278424a8a04a57b21b4828862d2caa2a1a957c86d20a218b454386cb2c025072828c94510da2a1c49b88e32c6a23143f7989d127528f619088e2941f190c30f979290db252c4368ac120a2289c4fc8a0f11a628f2507c86d137e283c14d89ec941f21b452e8ac1137e21ac507890f061e1fbc36791cd2d39283e4368a5d1582414451392af141e26fc4fc86e90d9e0104021959f0d6227b48e686a70e2616a4d1c8587336e5f3a957c2f12a5128f601e804333de69e455d963d1479472637a9082a347500cd3c486da0ae414453c8a8710da468c4cf91c9297226628e4c073008201dc2889a3923924b6a8d1c86d150e00fc02091a333b20474d0989d0a34723e443692af03a62a1c039807505de468a957d4b911e5468e039803f008201dc2889a3923464af415992b090db2a1c4fc832510da23bc17c88eca393074c4cf89f900e600f403b8511347268b44dc8291221209049a6486d864a2a1c4fc886d132a0be44c9486d864a2a1c01f804110da6a2c4fa486d861e291c14e86cd0c52047443685a90b6a31ec5415051a0a26884d3b91c912b226ec3bd890ca39368841ad8073007e01040218075265224ec24a893d064a0bbc49b82e123924abc15b9358a653688499489930ef623b2994da21092a0d6c82b89f900e600f4021807500ee0bbc9948995064a567c35887510bce26e4c4a8643322243fc1219386a653010402182e1265169de8289a2120ae01cc03a8aa313c20bbc4d7895105c2241c01f803d014e047484e532983a64aba871c03d0082010c95790e304824ca2d10ca5913a2267cd09c9f905f227d482b8a51064a2514acf98c50d621d4452b52d1807e01040219a1306b64b448f581d3023a238ad09c03f007a254448390a5814e0474852595386b6074c96853cd89224f32828ca5d239a01d403982ef137e00fc82891ceb1d309eca428274b12b26bc2da89b8af9f2a9c2da8abaaf970b8414d82baaf7f011cac8446983a611a2a0ed50b13f1502ea05941d34f15ece148949e952f2a5ca065727870e178ab7cc64f2f255ba62d88a9eadbf0c7cc3655ad8d960adc15a95acad070a6c1708596a85718c42c44cc18abe3302861c1d3218527e64fc8809151d46362d49ab2a1ab187ca1550af86b6029c86a507980e600fc021807720fe4feccc6947d0a1927e683c9683148d246e0398019027a00fc01e89c713f2246c26f812d231a42bc906817d11dd5a0e54389fd092a2762a94c9ed092a283aa58c247126d514e5029057141d42164f0905713d941e683c876d210a5a5aa12c9d9134e0b84543508580ea1994119801b210a09fca8f81f4a39b27b44df82e11581421600c9504a0f327bc5618a6113860b8414d807500e60bbc3678233007e653c8e6908520f201cc03897f5061141e6187832520f22b12842c03f329e472a83cc95f0c5a4eca809c08901b6404cc7d50758abe531c3e99280a0df110cd10506983a64b4a45eda131179418e1ad940ca0bf1dec4af50578dc65f3a827ca112ec140ee1a5806510525be41b95025842e0ebc2cd85e0a01b0ea4834500b82de0a94b465007806a0114be550058cde0e943f44ff9832a40ca5bada8d16e93f962ff86ad0686503a7efc6b50d8213541d597be9fab05640de47b58f6a1f927e9c2f3164d3f3e1a583728f9f1f3c0974fcd87361e1a721d4252fc13906111942c9c771b6c4364d1b80da382a5dccb2d05f22d0a227c5671c76113c68d85b51c812d9e16497de835b0c5c6dc40a18142413c5b395d50d6a181c3608fdf01d242040d381ad037a10bc0a984d50ed214da5b3d07d16cb1534840444f8ace390c71d41ad834e03a435a856729020354a2881ac8143113c050904f2f6e0ec42b3840b290215a42b2983516ca575435a86ad32a61c945dc4b65a0be103482b48f5828a5ba2202cfe511d502e604482888143113c050904f2962413c2b28569306a02e4303860f080a10dc82b86070aca17fc2b38b671f9a2d9235dc79101511016303860f0bfe159ca4084392f661a1c98597d68143413c05094b120c50d9e1cc98948143413cb4180a0820b148c29781bc8143413c227860f06de181c05c843f086e) (ReplayFast.packedGroup 6 0xfc020890f2552470c15b933b064a25a499f490fabce08ec122890b00e221b403a829700825222485c07110da01d414b9057007e01045508951135e0a1495491c314160ad499d834126611c4612290570476579c436807300e200f402080750e16242c1778297121e0c943888aa112a226bc14282e1264e4a7c12390d28e2308ecaf386cd0e2224ec14298c3126d24ee03a80730e160bbc01e80411372255c0e982e12556090c860471180e208ec4368075052e579ca6d88d310d601cc38582ef066e1ba4ba589b912ae0b84388490b921609144a795e70ca21ba403a823b00ee415c38585e7064a24ec038886d052e27a44f69084941700fc01e8247056e426a4f6c03d00821b3430e85b5254e5dbc86e9339056252c24f4c23b13d124ee11d89e92bce0a1449d490b80ea08ec03b824520ae1c2c2f386e92bce253c01f8041121627b41429683127a24dc36685b506621b24b6d82b1056646a2485c6e90476579c50589b90d920c4c48549ed8476579c4a7886d00e201d414b89ed2d0668f449e49ed80ea08ec03b824520ae1c2c2f395e7129e27b4a2989af06625c624f6c0410b6a5d2c953833103a62652487c23b2bce253c19b82f9141624f4ce89452848b243c122823b10da01c40208075052e4aa2487c94f04762aec48795e6848b253c11d8abb2bce0914487c28512b523be0be9268848b253c01f803d048a470c86f895b048e4cec4df82b5266227b452e424580e208ec4368075052d08ee4a7803f007a252c11d8245137e243c477824114ba047485448ef848a253c487807300e200fc01e8041235643240be926125be5fd497042458476252caf3894f007a2734122824121e20c9447781d328a60cc487c48efabce19445138994848b252c11d89cd2bce089c01e804121924b0c12283250eba265419892cc8ebb0104961832520ae579c3288aa7120e23bc54f8331053a1d7436486df0dce1d02553c325007a0104864803f2356006400b817d02f6498254fd5e711de674c48649cd807a0104aa943cf8486432211dc23b139a0c3c1e7978f00e601d452882ef13e5294601f804105620acc8d549f3807e010495b82b7239d273611d95e7129600f40208993066e638a1e7c94f04760ef6d43894a8477579c4a582270cd6253c11d83bd139a2a9c4e483cf156527b601f890f023a0cfc8e146c9853a5b821e7c94f15821ba44df865113da473419b829b31cd0ef64a7823b137e252c02081d3077a0d0c95443bd80824b0a11dc94b00e600fc020804300ee415c11d978f0ea2410496191d927121b241de81d3133e0d6c2488999273252e428843bd8e6626bc5518a51056a0abc3748491091e5b5211dd5e70ca2252c1139057129e0c9411d89af28a60cc4bb0829d101a5b843f086e90de2098c5519037153d08ee39995e70ca2252c1138325007a01040218629047627cc1de81d320ea43241e792d2877b579c113865111d2265487198f2847721b400d801712961cccaf38651044e18cc192823b0e6e269c314803d0082010c0e990752552406c1de8683080527ceaf382270ca226644f9928121c70cc43ae87d28e231b3402090e3253e15bc3884761abce0cc4328876111a2505444d89a6acf724f411588111275582e0208043327154ce43695331265031e08e80c68d270cc4349560188924fa2af3c86d12ed4ca618f862b0abe074caf3940d2832231c3ec93291119579e41088c5283154cea6d893aa6530f3c12752af8de65e4a4fec65534e51a4e115869293f31b2c36b89ba929f253c4ec49c98c620104021960a929f21b44bb89a729b623443bc9419129521b64a589f910da1bd44ec486d929e269c18f886d13920f2c52389f9265227f42af905103a6506446288bf0fde4abc4f45329929e18b44d3831f148e1b54d2d89f890db27644a78a470daa27e437a886d15064af6a7c919da9325d1a436c94f008621b42c08a4700e601c403a8077143e252ca99835b20a2269a4e4c94f0e7a272443651018c860ce4c5a48ed91da04744c94909921204744d948f391e604744cc506986b64142513cd0d132527f643689fd15422894370960093fb253c39e886d0086160403386351441272631a8066929f253c4ad89bf13922a9c523803f00826a2c48749c9929e21b43709601144e256c4df8a47007e00f495e890e929f2724523886d20ae1b7c192940f0c76253c4d79683265228824a7c9c910da1b7c192940f0c761d44a768a470032005c4fe835b20d2255c4a781b702e941a6523832510da1b7ca07863b13fa0d6c0398071007a010c03a807720d24404bd75069948e0d6c020804320d127f601f804113322504a1088f2939327f44e489d8a31b1b6431499e2a1071b7431495e6939321b4b6789c92106256cbc78956a107291c8c686d90abe27e437a803f008208a4bb889bf0622074c841967b091e4672bb8ca4710da010402186df281e1d4431d89b9144a0c440e9835b2575463643689cd20ae1b7c3a88aa093935b3c4fc832d10da0c3c4a598552a3a23648c689cd20ae2a844e494d3153d463618789f9065a291c436918d1576019c31a8a2706b659ea8c6ca83134e463463d56cfad9e252a4a7c9410cd601c40218077129e11ec9e4c44927915b3e4fc983713f20cb4039807100ea01dc46894151a165d84bd7568392b6415c4a8567b92b6)) (q (ReplayFast.packedGroup 6 0x6455f89a708aa01cc54d895f003a08ec562861f10da263c3239419317e231c55588850cee19cc22485a92c1628aa22ac23b10da263c142895e80e7007411d8019158a21b44c789a700e601c401e804300ea01dc3a08a2b08aa0f04201895f0c720c7c1139419317a2ab23a0c067003208ec4368071007a01d414b895f333e244a350c0671505006600c86fd0e061d0403389a70dae21b44bb8a83284a2a1c4ec91bf14fd0066b7f956b124a29940398019027a21b44bb89d9066a1a823a0c01d15150ef6bb081d328721d02033c3bd003a019c31a85fd00861604476823b10da01cc038801b00ea01dc0f895412f4a263c562895f155a28ac47c8ab6877b23b41de830f003a08ec4718ac5158627bc4af89131ece2984316829b05c204749d948e391da23cc03a807305de007480e98830d521ae435a88fb11c623fc28c907891ff01dc039850d14b22744bc68a4291f7407435c86a90cae007400c80170082010ca8b8175061a181430b85892d7a575c50f92d1148d23ce1de801d064d23b603a80730476270c47682ef1376264c436801b03e2259400c88fb2a3e620c4d9813d03d223cc4d7863132b523ce03a80770ada16b42f1922112e60b2498848ed847623ca1dec23b077a23b4479d54f138523b600e80670bfa08ec47688f32f4a2b12479c23b063e23ca47cc731044e193499448ed803a019c2fe823b11da23cebd2895e91db01d400e80670bfa010c2c0823b00e601c403b88ed2f4a2ab2476c0412a7d0ef6020801d047621b40398019003601d41de8ac313762564560831f13f207c417789eb053623b455181d32a9604f4cba813891db0074560873110da261c01f8041008618c44e4858514b22ac42d486f903d25c0c982848f23590ef60398075077a0bbc4c98937003a26fc039807100ea01dcd42807510da006c0f8935f26120b1c9c043bd80ea01cc47f82ef0cae00fc021807711e653c4a8b850d077a23b41709359238a4d6c481849111f123b601f89d113aa23b48e94903803201cc09d803f238a48ac08e89d1123e04b452143bd803a0ef418f8a3c91e701d403982ef11e601d403982ef00ee14449af82e113a268e49cc48ff8476257c00e823b158a0c7c436898f00e601c400d804100ea01dc0f889ef05de0b8495592f303a607a455689c9156d23ee354823b203a270a479ca5113e523a699d90df048e4aa2471ca4b15291dbe1159a608ebb23ecb7443cd8db6599200ec3cd04ba1bf436f961b003a415c39b80730032006c03a80772a9e591ca8f87690bc2181c39282a728fa14221e6c01d20ae01cc02080770a220f34483890d120623e447488e309ce074c96d43cd803a01cc03b851104ba586c39e803f00820f34a298a0313ea28344ca956512790f361e689bb133e12544c943cd803a01cc03b8511150e0074525803f079a291a313c5b523cd0f3608e84e72401097611d8a8e803b08ec00e8a8e848b07a4a49401d848a553c1e68245307e415c11d8071003a01d403b825d14c2286452b86fd2ac2189c517847514aa0e2c2f084430b565a149ea8371148509761e68245307e08ec436807100ea1d744c78a2b157e244c4af8297050a09723aec2450dfa558451a807520ae01dc12286fd0c4e1784038983f2ac211d41e68043143e2a0c53f835b20dd189eab0886d0036007403b865d12150f3682b8a78848b415c1228aa3047601d4039807100ee415c556961b14090916af38245150d097601e8043215d0916523823b048a244c12e875d1386417c515425d8476415c01f804300ea01dc2f38abf0b6a0974479994f23dd097611d803f0a26653c9024245a0ae09141ad825d128223fa12ec35b0c4e0f2c4368071007e00f400b801b008601d403b85e70ede55ac29180d308ea57bc0f988fb288e47bc82690ff22e24f1c98a88672a5224241e6825d30f923ee2da85ad155d1dbe03a80770bce0d6c039803f008614343b785b52a5224ec537476f86b641da122d05700e601d403b89450bce091428688fb312a26644d1851327e1091603a807720ae179c4368071007e005c382956b0a46034c3b7891b144a091450a99750b6a447c05d891c9237182c2fe803d0086144c20348fb80ea01dc82b89450bce00fc48d8a6f11f6286c2da811d0a26481248dc07700e6143403a9057128a179c436803d0036007402184df129e18ecac485132eb6101c35483890c165eacac486a929720c3c03b80730a1a1b3400c80172c3605eccda891b092a0a744a589e311da3ec24a7c03f144a09142da91fe928b1d7450f4941948e01cc01f804300ee53c44d3850d14ca047449dc4df23d1243e31986570d11242eaf7852307125eaa479c23b14560d6c5304761862e074caf697608ebb144caa24711854263c2122c8f3143108ee38882450476579c328890b0eba25643b0890f064a59ea487c6df0086503c9c4863b12820d6c4a2476192760914388875d12b21b7caf3823b1216255c30e8761121e194401f803d00860c3c15b940f215247c431d856f128254cc1e894ae92771d7401f803d008246ac864893b2586060c471493b848a1d7455388e28ebb579c11d8761121e091448582270c52074c4e6875c921f26e414289368ec308ec122807110da01d414b803d0082243c49b92a921be091c99d83250ec22652487c071047621b403a8297048a) (q (ReplayFast.packedGroup 6 0x5c55c4a51802e52fa525c017204d291e00b9a7c9487005cc2b4691802e1a4251ec01732b128d600b95e888c7005c2314a2f802e54ea515c0172891289e00b9798944b005cb514a23802e5112510c0172d89287e00b93f89437005cabf4a19802e56a250ac0171ff9282600b8a089123005c4484a0d802e5482505c0172a49281600b94d69407005ca6249f9802e51ba4fac01728c100ce00b8032810b005c04249f38e7605da4f4c1e913d127be121823f211927b61ca903a93d743c412092c290bb217419b83311cb527a6a4994c12d25278e0fb961f042e1caa4ecd011281d27560a3812e86e705841b9476184521d821b3c04b06cd27460368ec08b2f1b5c2cb49cd8db662ba4e4c6291c751d76aea875c88ab110c22a49c38e76581a4dfc153309d26ee0a98ff693731b5cd3849b38d9665024d7c3291ffd256636e895892a30c444a8494b8d9a252a08fc145023d23ee07f88fa934f0e547e741fd83fa616a4d1c6fd3369267e24298269333036cc7d4995833e5e824c9c15b02ba1caa4c7c6d933b9262639895308f8718d43e149878da23ec24c2c31728451f7e32087de93035edca3849778e0e5e1a4b9c317280125b6d1c94fa92d31cc4ca449658e6667d24afc6db25ed256e19d94e292b30a74c0649578dba5a724a8c6db2f85253e366975292971ba4c6c49458da2630a001c149000511be236846e928300ecc07493d8c4264d249dc01707760884504411f81fa047a496c92d2702513c4998dd303a64b340f2821b126f08641a349339bae0c745a3492da702513cbd681e3259a638c11f933f31260c1c18486b10c0a503a492c323063e2c9248fc779282a0a74ba285ef05ed1a6634c88d4923b1b74b57491b80d601a40de4913a4aa06448c3490d8dbe01ac029804f00de1aa43579192921717f4301843692130d6c9e249078d521abc26a4903918658f247fda17293267b2215c4310856186247dc17f2fc523e625e8ee691e703a4c2748ed91da68e47c684dd18a923b66228c4109c6312a0aac155027204fc26597388d0743f42189880803318d44fe95410ace1804a9a979500321ebca3d868291c71724a894889802e5132440c41d01aa034423c84730132196cc42486d802e60921b9d4e70a1d003e3ce8827017e003c1b9483382960ad4171435f86960e541af47d5806a036c3ba475d82ba0ecc28898532b410d9601a87850eea1e3c411986106e60f2c1a483648e8304bcc91833c8e5f012c27484dd1b411bae113828511021f54c7946bf80fa01ec2f2440f8b1e1cbc20746a1802e1adc39296cd044657e234bc017037254922f0c6672b65152e36586d729dd127e37684e32ef5125e3228885106e110c7bb4455877e1914207441385ce5fac09a441184b6096498743d3a296450412b9164879b188c113828504910ae600b86bf2a4253aa12fc29b05c20f3212ec02b005e05ea129c0ed2e0d05e66328c13065a30a207cc149026101de22484431d6d01d636f85a90b561c9437f8ed280e3127c34b849680cf08cc13b4043802e02140bc82210e4d010600b80f9289205e4393403f8c62173cc50403d802e013c81f401d82fa5fda00dc2c92fc1006631a865508ca171c343401784a609744d3801d10da00fc02086a12a3e019c00d803d002e26244b689810c3e00644c386eb241656b4971401b8082010c2c398c90b09005e033801b00ea21b412e951f03e601c400b406784ba547c033801b008601d403b85e10bca5e942fe995080e34efc1309324807b0974a8f86a104a6019c3ae807100322ac42d58aa28033097400c8067007901c651185ab1441005e00b807110da00640699169003601d4436825d2a3e07cc00b80710032034c4d3803f0082451489c911f04ae0adc15a914f22be0cfc8ab403d80e200f402180772c8e5e942fe860b0812101c2a5847884a7094c00c8a3484a701c403b806700320f2c23a886d007a010403a8253130a110c14b9a891265094e129862f044e0f4c1df825d134e019c00e825f08862aec3989419118e64b4af78aae84bf01c4033886d00ea0a5c03b8019079611d400b80d3134e00f415c828504be09042099090857318bc113807100ce21b403a82970ca60efc03b8019079611d44d3801d007e010481591bb254240a415c82b71112499c44a88c70cee554455d43d380e2019c4368075052e194c03b8019079611d44d3803f0082010c3a084110176104c129822708aa40ac9a091bb254240a415b9267118e0f4a129c067003a255c129895a8e83019c2218a8287a70104038807700ce00641e584752542269c01f91bb0572097400e83d3268e554449685290a291156020825b04824b12209c86d007e00f400d80412146431486b82b504b2433a208c07100ce21b403a82970ca60efc03b8019079611d400b80d3134e007401f803d0082010c8b79091226a445c8a4841307a6090415b82b91066597c4ad425f80ce007455d89a70dae1cc4329807100ee00641e58475002e21b40698041203244d4abb88c73292097c96242538c42269c39886d70e7e110c3108653077e01c403b806700320f2c23a825d002e21b4069801b00ea231c45f8837110a19dc33885a908aa10447ec836f338234bc12981f3227d1156221862110da006c03a825504b267040f8901e8477185c2014073850a635200cc23b00ce) (ReplayFast.packedGroup 6 0x8b60dd81b9144e291c236979c83af0a6c37a873311a623443f788a3282a0af416084810906523c16e822d045e075a3a2c54711821d12490c1e7299d163e2d5962a89471bb4a4b886b2cd2163c251870e923f0c9447ec51733950d5e1c2835691ef0a940b7830691cf1b3cd40425fac3638bc192944f04bd238674f8e6d08923a6a46fd39123ee0adc96a48db85c21bbc389425fac360c9412f86df2ada236c6848f0b1e9a1dec5cf487190e207c23f8c6ff1fae58ac3f8963691b7586c7cd47f18fe221c610a82170e4d1fc6bd681f084bf586c19288db1f363eb40e98629173e0c744388fa90c661d44358959f1e9a367408e82271d260a6c170825f12be261c3f885a91f461f6432a954d0491236eb0d8d0890e316d4b1588710fea097c74948b18c7643c4c53939290fb542404b827e90f30204b0842af8c42112493e42ada33a67b2155c2ad05560abc8eb42ada34e0ab496048758c92190cb2b4353876a0d4c1b4483990720cb419b8d2090cb03f4bf14845806a03843c34013808e004c1cc958e835703a40d5483b8c422214c8b888c89eb052427a900101f1207607198288fdb0c5448f47d78c8a111420a43eb8c06182c1f5809301691e56c1583d10f291f4e6408ccb01762f323e7c6df285d00461069004801707fc008879b017a002c00687ce82a306940a846878dfe1704370872688470eac21198888bab12e429945bd9bb20c745a44575a1ee091c965433faf1e18cc19f4505864a376219fc6ff0b8a54d419f953889ef20fc3f586dd023a2564bb184988963157c15b82ad321e15d224dd00d2ffa6584267447d864a52e2237c6590c661a1a22ac6330d1911461dc847a882b1504caf867087cf06cc0d8808487bb18bc3ec882f014e0f721ecc28532110f0e1e1835686c7049c01681dc86c318e439d861904720d84019405b806a00e401d8037234a42641fc91a080b329f402a8059061e2a2401c803700b618b447089350dae24e414d995680b71d1446487c1118a0d8c47388f70dae016a1b1c035006e0632125c91d0dba092a168c61f2d6667b215fc6f10a1501661878325134a0164085c035007225244fd8a451502188c11486dd049e016c3eb405994e6158408588fd13f6291402c8a630e6a0a7436e86e7123a092e23f992e82171c0402cc039007600dc4a489fb148a0a7436e82c10fe21fcc7eb8845281a01c402c8a7681cf1bf4394405b807200dc532405989b64a5a02bc6d92e99015650e8a89150a29e402a805713462a3202bc059151a29f401d80a1006e1ce4bb488090dfa015c37087250e4e136c28184fb2c3e0e3c085805b124225c44e9833503d246ba02dc03700b628b44b789cf06e207a48d9405b8dee1cc42b0803b006e1b5423f849b107e1e2402d89cb0536266a02dc03706e247ca02bc8092ed21cc44949a11147225f45278a6b0daa11fc37b837100ae1cac4d682db13be0a6c1f3405980b229dc54685d50dc229f4320803b01425da40738a330dfa202437085a9057e1ca449182db12ea092c454887513ae1fb402d424b93a60cd412542bf8b52136c5318371116211fc522410b82165fc2125c9d3134206d614d963e81cf1bf4bb487390369016653e856100b2039c53b85cf150106d627d852332f64454c7a40e794ee268c37e88092ed229f437087250e4e141428184fb1dce0bacb0f838f01ce1604318865708de1a1a073ca3b130624ac746887914d901663988035007200ec55488df157a173c3188059106a0afc4ae8a3f131a28a43168227077e67043e9882b049654541ec403d8dc213ec38087250e5217542eb82ed007a014c50c403d8e0213ecc4c9495036a00f202ac05501ce28ca15fc6e10b9e63dcc598a0b0a0a2982073ca8514f229dc02c8a8108fa29f202dc039006e0b6c02d89a480b3173cbfd405594f2015453b4057807600dc26d84fb14d611fca4696510935015653e8a85133a556402a89cf11a6210c541405594fa2a144ce83710c921bc4aac88d52a32163c2d488d3109a20dcd4782bf0dc229e401a8037136e015402b845500b2285c46d863906c65afca14910323e60fc44c993d70cde4d1450d896e80b71b5c53f4059909a11fc168995480af14fc02d80590b7a219442b8057025a06dc4954055950a29f41b886490de2556446a95190b1e16a42058a790a7e000402a805b00b200d433585810c6220d42de88c310fa440c3cb80e7082a02f48bd42d185a212c220ac6f1082a59c4b108966882b0dc432486f10ac2015402d805911aa234c41b9519109a163c2de881d10ca20ec42b8057025a24e44b3822701762594228841480af015c02d84b1095e11fc27b49b7866e27a24ceca63057f13ec38092970dc21ca416d87250b520afc23ed50b233a1b5436b899c857f192437887310ac200e401b89e7136e1b5c14d82bf0fe21faca8c94030f12163cb10847d06de68ec49546978c62419ca9e85d10d2d2a0e36a803b006e127253cca1d14f22a2253fc29b057d29e601c803b30f128765428039007600dc53c8a1d11fa252453b944f061e0c944d28a45288227ec36e87ef33cd29e64a48a1d11fa29143bd89a4943b60fc50e4a6f858255241274a6590861fbcc9e86a505812986176872a94bb064c0a382c913aa5faca364a598202064c0b64a5783ee07e404180310715005e00b952694ab)))) (q (q (ReplayFast.packedGroup 6 0x25d674d832b1dc12596380896492df45fc4cc910692cb65fc39249638c0a17f44b1496192c2347c19d8bee92c30cdc19c8bd8926b31fc19b8cac925724ac49a493f927e3b8474d83291b4924fe49f8d59066e395a49fc331065a3512466c93f118223344a1c8c11cbe0cec603493f925a23c468f8c7d03a6351a496cd6317ba0ce469c4915922a23c46b1833917b9245668f8c7d062234e2478c32d1c6d233619b8335186123061988329065e30722b8c6ff328e169c2d183af1111122e0fb89f90dfe172c7f085a0869b0a0c1968e6485af145cadd42d5863a4b0a145c51728350a0e14188d1282a0a2cbb08cce85170a0c46a828b05320a6c6578e531fae099c36f83252b3e503ca278e6b0bfa399c3f8858f1cd10a2e14188d52a32234c13382d519a2335465c825f064a1ccca278caf19fe1bd436d8cc105161ae437f959f19a662e4640428b84be32bc37a86df064a503c30d85fd289e099c66a8cff0c86234c7fa88d5110a3f5c46082db05ae0a2c0f3834d0b46334c2d593be869b33fc49f8cd5128616a4b8485710ce619c41a681ff01ca112c9da848b029256f2460c6df11ae1df439484db0a890b56755832512590a2e37a82d485070a2c141856f1e151be62d59ab28adf198cbd242f78c525672145c26705161bd4d128e6a8517099ca558f0485073c041338ccf0dbe0a0c14e831104525d8440694390fb20a2c77a862305ee3bdc40486fd1aca567414283cd1de20734a5285c11de6698473042f784ce3bd43218d0d1cc10a2e667826705060a2c1338f0505ee3c2a19fc2db039a1ca42c484db06b201c217bc4450c8a20246b386232ec22034442949a85070a0c17b825f1d550bde133828b8c9e6894a5486f51cd50a0e1338ef51d4e689412f4267851615bc13388f111825e3c1878633067e0a0c17b894d04590bde39a82290ede1be440682f711370a846e046f98fb21be444d8df51632686ca9e489b9fae511c4c785a920ce2c5a141c56f0506099c47888c12f1e0c3c6678de50edf0a74d5997610b522034405872b1fae1fbc16d8a968df318a42af83bf12ca64b455a8e47101234c22b7d3870506155c28b43dd85965642145c2830a2e4e1a141d78f05060d0c4034283af1e0d04133856d05065d9cc1f88c12f1e0c9436f873705160f7409583dd0bb2176caa785390a6612040d9870100460084394856f054e3faca3e456f935202121eed54f0a661c04280872885bf600400f9832851723049de4283b07e099c460978f2a9e0a0c1a095390e561c04299828b05bb020c03f8508851715b40f293a7277615bc9654283a70e5e3c1f683430d1d099e47888c10e165e3c19f80590c6625bc2e788352a9e2454133803f039a5e3c18782831b820a74bb0880b0fde696473942838452173cac68359007e07349c3978f061e19ac38582a105ee2034405951907ba1fbc1418d2b1c4e37943b783ed12e90a0e1509a591af63d347a28a490505099e47888c12f1e0c3c1458c9f1966099c44d428b92de18cc2e788351909099e478896f0b9e553c31988351182547446c82670bea08acbcb8c9084cf2034a8c87e112de173caa78633106a23c4460870b2f1e0cfc02c830f0cd6260c6558d1712c2324437c864d03d226bc3b788cd04ce534416e82df0515260ea8e88d90c6625bc2e7883511820cfc4c194d31911260e4c188f0851703741cd828a922b25bc2e7954f0c6620d447888c12f1e0c3c19f891515d62b9c5808af9142254b248ac63312de173c41a978f11e2378c460830f122a0bdcbb082a116212456385866b067e5e3c187805911e225bc31985cf106a553c4069519122a547446c88c1131a261ca698b32931b534c58549878e1619ac19f978f061e0164478896f0c66173c41a954f101a546448a89838dea547446c99b2850707a44d7876f119a59d4aca82df0506260a48acb3b176e24545878b250df219340f489af0ede0a0c46694d105ba0b7c4c1c39b2d9125be4b7954f1f3525be19f8f93118223c467f904f1c4923c64c185cf2f1e0c94768978f064a374c478978f064a25bc65e4593a88e164c433496faf1e0c9414d89830b5225bc18789c9023a2d124c1d78f064a553c76d896f2f1e0c9419f8ed3118223c44c18dd32f1e0c3c36e829b168a047416085930fd5260ebc78325039a5294768978f064a374c0e98cbc92fb39640f48d5a92eb0a04bda4971864a3b6a4b7d78f12cf0c9475f495f9ba60a6c72a495d9a4207a46dc49399976373cb158eb89253348419d8bf0918324e449488c111e35e3c1928e54918324e4bc7832506720cdc4af89671182257465e48c1af1e0c945688b0711e223024b3c9390672553cbc78325132e20e44608bf092bf5e3c1928d5513ee2304611495d853624e419b978f064a18cc4ae85cf106a355a4aec11d2f1e0c941878d571da231ec4a4c5a9139124e6aa7978f064a3b6caa78e932a9e5e3c192830f0c660cfc1508329065624e42d485cf1292196c14899d733fa01340768a47036231b45728bd71cf2420c60249499b1232445878839210636aa49cc3292a9e18cc41a8d9c926b32dc1948c9092570cc41968c7c92530cc4196833313b6350c60888c1890231ea281c32d1965120e18986c8890306c40d98a4688db4ae49ab82b523a108be90396b727e508b60dd81b9045a291c281855b0d21) (ReplayFast.packedGroup 6 0x157c36d81d30fbe2dcc5c1966308fe219c7eb94392ec22d14597825f05361bec399878a8fbf1d843bd8ebf2e5a5ac40f189508f9f1c4438c8125055e1b7ca0786050bfe513cab6941b04ce1cdc67f86db0f9e33f46718af506b604743ef86b90dce1bf438086ff061634246788d011a22237c399904929511f7ea0f99370a9a47b23e7d44f19fe099c6818719055e1b7ca07861b0bfa11243e797a51a111f3ed1287cf11aa136c4429a070b5216ac39286ff1a0116f623f992f0939168e2de872c80eb0c740e9944f00ea4e94bb392c280eb1b7ca0785fd289e55b42d480750b565adc76989510dfe077c2d14711993e1c6409282af0dbe503c30d86050bfa513c1338e251c52157c704871104be5cb418594ed0e66190c6e086b91a5621c414282270fbe389c2d185a9288e219ca0199c1335637dcccb8e148e231c64a278e251c120d6c36c855f04ce38a436f956d1ba61cd43888dc10dea0a844ae941f0e021bfc70a8e2708fe643c02b495d8e32513c7128e0906b60abc9d4471184ce0abc36f956d1c5e20243888b1c92a30c740e996ab24b91c6638c8125055e1b7ca078605289e55b46f28f03199e1dbc7558ef916a25cb4b5899e48e331b7cab68de51df25adc5a8811d0e324762466c31d2b850a0e08e8950824b1b7ca0d81250aae0a0c09284db055e1b7ca0785fd2ada099c7118de51c5211243e797a51c5d1f3e23b9a2485071b7ca0d81252f4e55b4c7582af0f9e0a0c2a4845e8507233436f956d31d60abc4ae82828f9f513c0f18029005a071c3e7495d99fa2e4c18e80a721d524e60e381e291bf0a744af43bd853a0c441de48cd8a7e264a092c125132521d6ab685168aeb340c7ca9ab31da9049609286df0a9a506a092c6df289e049417581e528d655b4c7582af08bf478c9be90f7030615d222dc45f08b602122dec70109a2259439283872b4d15d68f1937d259615d42de47bda99a478a388cdd3193e37946e08d2b0e2238a23b7c3110edd06166d184431ae1049636f956d2836145c2a682670dbe506ca0785fd0c060abc39486b90dfe1cac3de83af077255b4a278a5b024a0ed428b97670dce059421981b702ee097cacf81848f7b099ca27872b0dbe1ca437f950d068d061643a94a911aa234441787e10f7a24e446f81851ce63d146718f47328635ea0c2c8cd030a2c1c56d8af517325a045b04185823a061438c83d123d924e664f8b1d1bca38a4a5b8df68f9f1f3c0bd4937889211045b44933974a2d4c2218b62922b0cdc583417982f20ccc4ba48cda70a475c24893968e33333c18e8de48a072e7c5a2832d165d0abe36f941b13260abc244c54d274511466558339178d0abe4c986df2836155c36f956d289e503c30282672d5624dc157850308a2233424483050d721c62466ccff1c720c745d544518dbe503ca2782af1326506c281860508a233fc49983050d72155c38c44518dbe264ca0d85570dbe55b4b5589371326099ca07944f055e506c28188cd0c36181430185fd2f36114438cc3450e51114614086b90e021bfc38c83052a1a3b4c1dc83af0a9a190422884330ce6225c41094971272688c2218ea8919b1b7ca0d940f0c0a16a42ab872500ea1d0635c83048b7b0adc57445038bfa5e942de850320462c022dec311062e2c941968b10891733fc1889a0484ff07d413f44899692330c6ec90c31d5d114688392d727264da412382b119290f3e44b941c85db20e46dc42af8dbe503c2fe97a50c0a55b4a0d8267068e0bb448a83cf087e03dc2ac8451311a06f423883b7131a1c9435c86ff060a24fc76986df289e55b42a3886110b62214a01950b1dd23ac47728075055d0f3e48a834705da0bac36f940f0bfa0f3c09285bd0366067c0d0819d1362122c24445bd868e0bb41e78125122a0bac36f940f0c0a17fca0d873731ea05dcbd683050d720a944c985570a9a06ec0ba8725012e604c2e589b103e612222b8ce8d066e261a244d18926a64c8c92b920904b60b4c07e8145032e1d021e7c915068e0bb417589370dbe55b4a0785fd2f4a18142ff944f2836099c39b83090ae263d41e7895d0aae15340dd927524be23344b18277111257244b281f5006200b40e584890d8e1c644cb85bd198525760de80e91362233493045718c0a0c24b5585fd2f4a06dc4cd85711bbe3ac477290c3169915c60d981b70c0a0c241a382ed05d617f4d44899d131a122c2b88ed3134a242c1b7898f2a166a3c46a826112ba25f47eb858f1ab926960d389a1a1de554c9a9499d80ee3aec76e407780ee3ab42228ea6933732e46648cc3126a32fc4d88449034e4faa1e7c9150dbe503c2fe97a5079e2f2c664833919590f3e36f940f0bfe1cdc1a382ed31ea245449b956d2d5617f4bd2944f2836266c0de80e91362233495483cf2585266e2a690ef13362fc418e8ad09337064c9139215048242c248ac3470dbe55b4a0785fd2f4a513ca0d82670e6e0bc44c98557036e15642a68177122a49d46d88333065a2b3c5e48bef182a30343bd8c08922b0bc40db81770bfa5e9446085ff05da63d4175860505e6329448a896304ee2864ae4896503ea00c401681cb09121b1c38c8997a4d24a1c3379294930f261c5f349938dbe0a2eab6828a931f45444f791310482423a4c6c0cd136124dea2781e505d624da4c3ce8d06720cac4c1c25f1dd1)) (q (ReplayFast.packedGroup 6 0x61547c0484b88fe1becb26411b8cce046a3f8c55f0fe120b61b888a110965232415c32511bd203e7f887888fe704740e991a48fe31e24ace47df868201d2153c029054d1b6649586d88f9f072c0fa47bb86b6429467f478ba9fe66323b7c6fd09621daa3b0c24117a51c6692b82c926e51c4646f889b12bd1b6e19483311cd91b6649a8cc88d3b2b345928b1712b62c0a33ac0c9146919ce165827c896314dc2b78534891b15ecbb344159b820cb437a94a911a250546858c9e87bb190cce743bd861e2c445918b13164a3e64574434da2164a340be9202867f25c403a410382ce203a02bc05702062dca17dc3c10cbe10da15ed79f035e03a404242a7804e0a9a081c267057a015c0818075061e0b5e7a382c199c63e6473942bd80ae0af4ab58f4c857b015c7a699750206015c03a830f1e32310c7a6816710120bec6bd410380ae259c03a405780ea0c94187810305ae015c6e68b15057a37841608df3101265d4691997117e50b06133810305ae01d402b8ded064a373436d830f09190af603a810305ae015c1338ded064a373436d830f2ad612c202bc2d704ce38a413380750db6040c15e82d70e021b7c160941f067e0d34ab5835b0db20c941878449077a029c1eb882d104264cc02b85a92cf2391c7698f991b8d0ef615e826700ea1b6c08182d70e021b7c160941f067e0d34ab58325061e2c941ee8b12869b0d6c29f8471279214fc238835b01421cdc59185051bfe029c39a82290882223c87d89090c7e02d43a68092867f0af416b81030db601d4192830f04ce38e46eb8b21067e55ac71f8f991b890cfe11487351c721124317853f08e237eca5b8645077e20ac83094c685af0af408186db0e021b7c160941f082a0b5c19f853f0a2e654c5ca433f85ae1c041608415077a0cfc36d82bd0a7e040c1338b5503a619ccab5834d16b519ce29f8471169e111496b45438fe61f0414f441583ca5d9c1759538877b0b0408186db04ce2e64782877b1f290cfe03a8325168a0b5e15e853f02061c0436f8737023a145c3a785ff326e481a160c2bd0a7e040c16b403d8a4200f215ec70100ea1b7c16084fb05790b067118b9302061b6c28b95bb33263c02081c267307e040c7c5810300ea60fc1928ecf0db6188c20a81030c761b7cc1f870100ea0c3c71182c10a86315c199832f1f2220246c842c1853a047436e9761077a202c7c388430fde256419f82c08a8765d4cd44415820660fc5c9410384ce040c5cc810300ea0c945a286db082a040c2a188092ad665d456d8b61160e0cbcb4090872ec1150e36d810300ea0c3c5cf8f99165d112e0288217010910560818b1c87bb3e64588410380ea0d04081411b819a568a081c1030dbe01d438083dd307e1b6c19282670e521404714811b17f60c3c6e999751c5e190c6868dc08237063c0bb8dd3031e059c8cc926f006e046c1a181bd01d203dc93f926901b21334943832b089626f2081c6df0e02040c1eed6b729fe1ca2085d67d34b1040e08e85430206099c0858e8d065a4792085c70100ea1b7c08582bd86821ca2085c0750682136c03a830f0db6150c08e8103053a1c04a9c85a902161a74cb2811d0c86188c3dd87eb1126696433982410319042e08e86dd0932210c42f8544820701d418783250dbe099c08586dd0db61c0476a82bd2a7256bc39496b7239e257c7f8850109b616a43218623140227fc39984a113923b442e085d71da6021437880d9241253e420a84bd11aa234c225918f2a32228c0818147113256541ee42bd861e0b6c72a895f0dea0af4cb287ea8a871c442a18075064a257a2a1c711023a1b7436f86db0e0201d4192830f04ce3b5476d8623101255ac6ab8eb50c8e0a1422287190b5219d444b889d0fde1df415e97630a851c6603a83412a711c4608e86db00ea0c3c14e82290e221c6460881672fa2693a38cd9751d251c4636f8075061e18ec36d829d023a099c38887190ec20d04cba8a910e0201d418786df2a7256bc39485a90a0227247cd85d7036602123b0cc6310122f9238cc1672fa2583a388c70104520a7408e952d0652203440594390fc2210c3f782f712b2696416d81cd0e52136c03883590b123e6c7ca956b32ea0a14797962f18b11b6e3808c9f15ea1b6c65987111a122024ab59975190a336c0cc8bd08e231b7c03a830f053a047419686f52dc61fbc4ac82db23ca5adc39446db80ea0c9465e44b19be612363218d0d1b750abe9c499692725049637f953880eb1b7ca27940f04ce1c6438887cf091a01d47c38f9508922e5418e80a7116101d63e787110e32049415786df281e1814a27956d04ce12c43b086db00ea3b5236dd72d0616078c35c82a512a25adcbb244b18f9e1c440e986db024a0abc36f940f0c3617f41338b9909622d1412f94ed160e2cbc7f394db172e1fc446a44b18df20ef437f8b96891b1f3c3888719024a0abc36f940f0c3618142ff944f2ada1cdc3c5870110ee13eca0f99372ece219c36d81d30fbe1dbc5b98b2f168a0d6c12f92bb23424b3c80b86f5091a12c2433cb951e860c74cbc478b8dbe1f3c3888719024a0abca078605289e55b4133878b172a3dac7a18f95063a029c23f86dd023a219c7688735053a5d844059439323613dc37f8f9290cf53b4b588d93050a427a3c5c6df0f9e1c4438c8125055e503c302944f2ada) (q (ReplayFast.packedGroup 6 0x25d64b387d492e315ac363496783f6432c10147d5840e083c95340c18faa1e5c060495f80a2084c042495d846207724adc14b029a4db24acc0e301b645fa495c92b1f1925463d2879130512526028808483d707040f5494791e2354249ac2cb05c919ce06d80e3229115ee339857a925716c4cd8450f8776143a484c61f0d963eea477d5550da65b4204dc235013609e20c2c66b253206146b448e987e25f2246fc0530752021246cc5b50b56344a458c24119fd228e0258fcc913703cc23d48998202297244bc835052226c2447c7e52d4a5bf2438c03b2b79219e0b0982c9093268436c4847808e0394ac8483f8e7214da3cac39d06961e52415c5ff0c1e100a3cfc40d302e1e7c4d3444181c61dd43c287970f1e607422080aa90232044995820525652046103820b2545080e4088203041a07fc97f420390224b94101932e90230804107820b25dd202e98081ff26611ff615982b725591feeb88835e8feb290c1dd95e08fe3081cc2342e3842607c200dc1450592006cbf582e28fd758e401947df8fbe302419b8bde8fbf0cecd2147cdb51a3d4212cc70709a9002e12c800a8f932c1c08e8be08f7f096c169800a8f13287c26a4771a7d2443c1e893ce8dbb454420693448ce7448420691f28ca7081c10592a88bf323a42ded55313d515ee8e791212332463c8db81470ce5158e47790de8a930be45de4543844227d20ecc1e906e20762282c1e9136513dea4c944a895b225cba744178a364e7a20ac32b16750f561ea832f06562c121eacacb06522b3a1dec52730310dd652a89c2867f1884442882f07aa65dc33842fd82be03dc43642b98d860ae217bd43928060a84196977285b318b4d3342c184520c6440841dbac86536a0ecc0bb0ca60b64c7287fb0bf2105a00bc04d002d02a60a380fd0566048a02ec11f0f4a1e443e481db03b2017400680a884cf07140ee41d78c1e181c21b41cf881a5b4c3cf8374813b025c04e827a82d700dcb7d416987e2629a092c0f3076260ba085c57b03bd01d674682e11f49015e3ef80750dfa56bc36f872900ae5e943b585fd31a61524407407582d605a408582670582105408e8075064a0c3c65e8eab024a1efc14f41258e660b04092847f0216099c20a811d0dba1f7c03a83250dbe210c24c84db0e521bfc769882b323505ae085833e82d3042c03a83251db660fc092810b04ce0b0420a811d0dba0bdc03a832510163b3a092c10b00ae01d41928ec682171b7c03a830f0fbe0b041338415024a042c0b581cf0dfe0bdc321850508fe05a411486dd036e304462d85612391073e39496b709ed05ae1608267082a05a4092810b023a05ac053898500ae06dc628416b8dbe015c0b495891dfd042e02b8cf1024a099c14e87350582105408e86dd0fbe01d418786df08fe1bcc0b58cff0c6e1a1c68085610f1216f43f5810a82d70b0413386dd082a047439a829d024a1bcc0b586df02d25624667416b8abe0d6c2de41259a121b7c0b4958904ce105416082f70fbe01d4187816b024a3e6c31b86871e160a7439a811d0dba150c7d19a590ac21bdc3f8412588fe0a7408e86dd0ef627243e685a9024a3c520b5c0571ee905a602b81d71eea075c7c883bd04520b0423f81d703c2099c14e8735082a047436e87df00ae01d418784dd2d5a20fc423943910921fd4bb082fd12b269640e7816b02d200e40e888670f1212b42b085630ee21ff443886ff1f4521c636f870b0e6e1ca4ad799370a12050c0ab82e705923f8a433c7df00ae1b7c37387292b5e203e0b08508877b34240ebc2670582105408e86dd05ee075c40583bd19f9202ecf6965d2d590ef617b81d70c461bcc160847f04ce1b743ef8075061e1b7c40586ff0d0e0ef47c3480b8dbe01d418782f70582099c20a81d71016190c6868e96901708a4379847f053a1cd408e86dd0ac21f343c491c90fd63a54d2c86370fe307342c483590b79075e0eb82f700ae01d41878f991cf5075e38580750fe21f7c34380590ada099c1608415023a1b7417b8057061e251c67985611962075cc1b47f180ae33c4133829d0582105408e82f70fbe015c03a830f0fe2074c4e49a590b5216ac3f5953928721bfc6858e808fe30bdc02b8075061e3e6473f47cd8abe0a7439a86f7321e163a20ac075064a2d1457a8057170601d416082670dba08a45cf830f08fe10545cb856123922cba20ac0750fbe0bdc16082670dba1b7c3118b9f0de611fc18786ff0d0e2e541dec29d0e6a1fc2133c2f704ce01d41928e2f082a0ef223bc4dd08ee67b220acdd30c861052351d2c926c60ad48f042c180ea0c941608ebe8aeb199c3e642c19e9a01d418782c105ed1416379943685ef099c17b8e8c89ef047436e829d0e6a11fc379880f09ed0bde3ef805700ea0c9418782670dbe588c17b898316923b0c2828ecb19861ccc37a811d0dba11fc2ba8ed30ac21e243f5883f34b207340e98ee30c6e64742c445758dfe1a1ca9c89491dc50bde1338e2900ea0c9413396230fbe015c18782f70aea33d45c58f8110ce0cb4405951d0fde2364d2c81d31ef61a1ca698f7e8aeb099c7d486fb04ce01d418787df064a588c17b847f0dba0cb435188d10aea534c7ce4575865a1bfc34395390b5215d217bc6df19d23d94c2a951d287223644388f5f0dfe1a1c17b8f5690e30cb4a69486799ea) (ReplayFast.packedGroup 6 0x237629688dc8c972084ba8440f8c96103a008c0e5002127b636b93b292671904d3f489b80f607d240bd0bd04824982400d11104824b822adc50100b2559a25fc33b066624b21faca8127590c06180817680b30d04b5b8059102e2d8c15ec3b73085016615e9737057a205c3ee80ef0a0213fc385818f00b22a6c22583d327d2481c9b89351251e461c9dc93210a1a052c1059033058e1e6c40082e680b30af43ee850109fe1c2c33594691136156c1fa840b0a5a5e7c0d79801097e07ecc48860928e601644f6920726e24d448c393dd12664f3a4f6c04b008a45da499c14b01ba27b240bcfbf0e6e0af402b95b502c214441db83b32bf6517cb55990b078a18ec30c415d82ba205a3ebc04b14651826304861308790af6b5b82bc8cdb2bf457682f915d50af65d98b5517520af43eb8a6b06a70584c5642bd96aa1f74499850109fe19b45aa87dd0802069c0d18353057919b65aa87dd0cda24cc3ebc4010766610a336cb550fba24cc5aa8a4f2e261f741e584ff2e4614040c784db036609ec22583d3149e16a49f49351157228fc33687d71611175e37085d70e4d2ea65aa866b2b76015c5d44933a7d22ae44994ba9a372293a5aacbb317e50d4e3808b550e4e175c1a98ba897e719ac5ea4bdf820254aa26ccfe90b3a121426c4bd5876e2f3607b847897971aa4cbe4bb7a3f24b5c9b493ad14f24932587d209161e4dca5d9c52d27f52ea62ce84d896cf3e344e88f5296c70584c568a9a96ab1c04357940509b12d3e99f922905924cc252bc59b14ad25d630786070871259e4b3897486031cec18040ad8f5a1ec43c6879d015a0a144cc4b1785920b1c90f4b15a2e20e6c8b64b0f856a4b82585d20726e24d4492a93b9251e4b7c52ec0ff056a29724a8c0e312a12c169f593ff26a528fe51f9186960747e49d6936916ce493257cc667339a5c12573c3a50b7115cebaa857294cb09c4a3b485d90ba299477583291d45299642e8db493df27bc5324ae185f23a2256bc5fd0c0a09da569cccf050a359a568cb2f05f22d12567d337274219bc9c84acbabf60c32564c3c112160ffa4c3c05330160e144c34ac58c3a188c67f42d9980a2f1c6018bf105b22f6255dc8f7024d2ad688d909502fa44aa555c02928bd2a1eafd830894cb3c4c7874a01af8204a24cecaab150d260e532800a8ab70edc2ad97168a1b037c0729150801726740054077956a280433580772af6260c2868296940301dc55a85070cd657bc50097d91575236646c8cfe9587038407193488ce703843394ac1b36a502435c967e957f07a474e4abd80ae0c9a535c66b08e229aa55dc557149d2ae6947920702fa443a55bc0570a352ad603b964695670edc2004ab184ce1862557d00d302210da03bc55100ed2aae329937480ef141c2a88076955305c43b7c2a30065076619a81d880ef01dc0d0876e930b2b8456b8acf092a2b422b7d51f130901de2a8866b0a0e50fc03b856f35312a9e0e481f0954705140a592329543300c5e3831917e12a7e1e0970480ef01dc28380570a0e1bf43b4851910ce642a541ca8326a92a6e28c8a4e952f1464c854a958a325c4a547c65310152a362fc8ac8951705f40bf90f09513465c0c190ba950f4dd49aa93ed27c24f4c92c814701ca2502542d259245219bc9264a83a5e216349a24a818cde4efa53fc5fd190d002e9a4931d26d24934005917e94fb4a748db93132602488c53cc2b5003528d69a38a3501ba45f2005c0dd028e002a53bc2d305964d92539d24324460b1c9194a6d85664d92535c515149d28feb75910e80ef28fc33585510a0e50fcb5a805714924c7c28a807694cb45fc9438191249901deb4793b9273e4a3c9f482f300ed298e531891392264a3a51aca35268d298e569960115b9298686f91130cde441a52dca5b238528fe51f85510a0d296e905866f23f1293e9f493510cde4ff251fc551147e1dba524c3b708f5291633585670aca6a6c7f74a3f8a52015c40783bb0dfa1da430683410e4e1ac451dc30d064d286610e95de808703ac02144118b9a02121e9c41107a6286499e4a39abf65cba51ad24b26ce4c6c8be8a11828e284211dc27b136208ea4fbc14b128127a64fb816281a327a40684a33808e491a516cbc9050a2f6a514c5ff0c1e0ffa3f5d7ad11ee1faa513c239006528763088eec943309849754a1780de01ac2844a118596002a4c1c0831305143603e80790a1928061dd85e5130701fc286497592ea260c94f8209265d058e0b182ee93ff2b44566831515c527ee18983211cb927de041971a882310441e949ef8b6a16c478649378cd627ba499c66b126624dc2228b4e93df2ea45d9438f875a0e3a0e2c1c503c51b3630e86cd2eee5dea4f5c6431e7527a6014809920a9279e69d84491a89277e915935705a64bca4edcd25088a34b24ebc02d03f1274e5e5831517a9095611e82552025273e30f978113971b5cd3149718052661a3c9c1dd0f2625c24e4c66b1bf2111465149bd86b20284c0895da92eb260c4ba49ad806e00e401a9098934b0b2415a8c929327264c63585b118cd26764ce9361247a0b2c986499d933a48bc163921c933b0b2416992f893370b2416992fc932716d4d1445698ad20e2a4c7c605349115a62b4952e930f072c01949858cca568a4c1c20d040a082c4b392b492fb077401881c330c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafe08e91eb0f763c0214fcb5317422c7c8348af6845f061c27f87010d66035402b851f0a021c2c02c84db0bb617143919767045e4d449b892df0416052c15a87f1053e200c22581f70fce0364a9b403f830e13fc38086b301aa658402b851f2d6e00fc3478f4b00ae629c7168b9d023a47ac3dd8f088173096c05c403f89fe1c04359818701aa015c28f9767007e3bec6768e1116fe3d6c05381d32d56431a01fc4ff0e021acc0c380d50b8a16a402b851f007e5adc5ce99891be239144e08e3d1b92164c24083391805061e55e803f0d660c3c31a9535030e12641eb951b0c7e3d1415f8ce287af1acc01f8abd030e0f5c24cc63500ae1c0427f8ced14be12ec3479a95106a11ac6c388890e4e1ac473b851909320cdc9db44bb80ae201c78f86352a6a3d8c52f8501148e12042358c4d1cee675c4558d86830f1acc31a9535157a1c04b5b850109fe0c3c26d818709761a3cd4a8835087e11ac05684d900e2175c17588892c3e005c1e9897a8baf1c9c35884992406047471144d980e22e4a25dc1870d660f5e28084ff0bb618d402b83d70d1a0b7c54a43d788d6253214fd37126a24c8425d82e90ffe1f1cb60824105be443a0c3c6b30c6a54d455e96b700ae061c3479a95106a11ac14f80ad07ae1ac424c9203023a38b224cd04b06190f5e02b85010e0213fc39382eb1112587c00b83d313150a7e02b8b9c830f1acc31a8abd007e5adc28085db015a061c14f865b33ae005ca4e429f8b9e5d9c2ed86352a6a015c0fb829f195234546478cb5023a07a48da429f8c6a54d42ed81f70b9e201c02b829f07ae04743f991b5157e36a21ebc0571c0627046e48d35090222ac601429f9c8a1fcc7dc41878c6a54d440380571222291c240846b33ae2bfc5da8b0716da2ce44558ae280e35744b35403f8e021accb5b805709fe0c3c26d8faf007e147c038868f087e629c06a9961030e33bc5c08e131dfa3d743169419014e074c463882f0fb269bc1ed4187853e0f5c66b8cab19fe061c0b2895287af1b54b4888c7118a20bc42187ef093238fc6f9835b014e0f5a24cd0a509323c4214fcb01164a2d6c8348bae81ab1804370863113525fbc2eb407180ae147c06a8cef1c26506482c807081ab173cbb385a901aa3224635969111921f0408e87f3053e3c4206acc7f16b500fe01f8f4c80e316a42e7962b1eb900fe3598abd0e0213fc038868f2a366a5423580d5007e1b8439388890046267a06ac50101aa559a24cc11d03a612643529a5881ab015c38084ff1522222428c87270d620c3482598ff033a136453f40718d66015c7d785cf194601c481e863508d61a34ceb8a971a6e32446d5835920a101c6359880709fe140465185cf2ece176c31a953504a207dc0388a47356203544978aad138a29044f880bb03a644ba038c25109b61acc40380571f5e2e7c65185cf0b5218d4a9a96b708d61a3454b835929023fa401580d700e232ac66f8cb717ae047419a89b480e31b54b4888c7118a3f5c421993300e232c608e8e3e99472a442404c899be6687c71f4c7f8b52173cd0f8bae8d67016426d86b318fd321e0538c81ad56443a359cf8b061e32047068ce90d6650624abc29b12ad3206359966a98ff015c02c8fa698db0cec6ae4c6b99ae687c67f4c67839a628253dd0691c4526a601f86e10b02577caf8494d8b52173c5238a7b135211a44a64c659daa0cb47464c579dd231d41978db28f3361843cc8998808701340214c4b925611244f743c5878a034a137c26f21f9311616491ce98471b7c288405986860162478c8f1066e24b260acbb726a5304e15a92a8976f477412b825b228d27de998934923864d149a1850d13ed25be8fc896f2f7649321a9d3312452470c00d933e80b301640b083533159073e1cb81ce96ab479487c817d24fd158e2b191c295832b0459fcb3f032606548934b3fa25a065c9074ac1a2d6490c0c8927e940b1d2c28c42fb870e0bea3c9cb6f16d62cfc17c8b288ce70d2c1ca83768977082c405415d940a64a202cc15d076e01641a9984482bb057428b805882bb2b041a9805909422c1425984bb0ce60fe45aa818f150a011cada8a9b02ba1cdc3a5958d14b600dc0a287e50f5661141a081a701060e4c4b387930eea14345db4b5596aa19ca606c17d132d19ce5828c0d031e298401a8059150a011c1a984a12d6e296c0a287e50f6261141a081a70726259c3398786981b0d4c5f9d5b520792eceb9b9557035d2ea63f2800f0f61080e104820f0406077c94f4007899a1e1400387750f36208c05f89a722e52d8ec0292f086a70164056c0570a31016683e805906a602b25aac0ef20792b6685e90b3032643e2554d1e52332064c8c74a63a5c20ad490440ad949e0af402cc0ad15b21c74280805920fe63d22add3b924aa065c8c340ad80b21c042ad8ad90a0206f407780e9094204ac056871d060212cc9fd40ad815a2ae453140ad8796244c554910f26a202b48c34ad98ab6015c54d4ac1897a2c12554d2070fca49520b7c16f15512a062948ac091df189447747f182961fc2478c32911e10f6631183d891e7054c4794833840e20ca532c09914c929ae0a29730940303bc5004a1d8c0e28723eac20b0fa928fe0ac901487d7184c1f54a338cb22b624cfc21b03b90f1e1e3899e86cb036c1b247cb8c8e1f2a020c3b70081) (ReplayFast.packedGroup 6 0x1de47c789b92eea382a0c3c6d5030d25ee36b86d31c610fa605b945f01e65cbc1f48635012a0ffa498c83d100d2416a968e86917767cc67f48b18052521413d48678dae1fda3eacf690de62c222c3c519273510de2c389e9086d161e21b872302c206cc1a08057068a0bac52187d50b0e13643479a9513fa222400b9523146e00940118a99120a2a744ee89ab12f6196422b893106420cdcc0d80b7133e22c4a2d4587886e0bac1a2805706821c84391880f142e219c1db8587034222ec18483070fd6185c53a48bb876e0db454d88ba8b0f2b3cbd681dd0a32161c52791db1f652b3e1b68acf1175284606e8a1097bf096c13092ec818b52140624ba585124612564c6b90e4d29d6362919a886f141c21b8057349928de0288275146d29a635786b70e4d10de5d284368e2f22c49994543a67e490c8b5936514224c4a287c9b129e910de283850f0e2e0d1c0d981a1034e06940b0818f14ea0c241838abb0c1a185c35c86c514d2150c21b4a75868e2b2453a893a9593015c3858ac90a360db45ef4ac980ae203c4338519075a2b225efd39d26f649c49ae8bdf246d143e38b81a102c23094287853300ee5a3c7c598d729fa0db420b4c29a1c247140be926a984b1f542994c0da7024e948ec935f2476551c107801a8e2f1c5c5d2c3b7101d28ee3028a3a8fab01dcaa78f8a84071f5410192b5040a4cba45dcfb71ef23ed47a88e9911763b72495cf8d12565f12584cf8f29f2187cb5943f587ea4cfa549ca39016d29a6393880f142e1ac48cd86b294c3296c6068a608e2f1c5c05685068e2f309438b85330686069c57c83ad101d1c5eb5b8c250e2e14ca51bca9314d2277454e8a37136e25ea38bc1a1185230941a181a718d62c2428387170d1e293c7db8ba51b463a6419b87e696132c24ae6880e98d70d0c32f8b099612315e16e81f696130f4c55c8b0898ab199cafd827a9853309429981a7185203bc0b096ab078210dc16e8a429853309429981a7085a5aac4338ac8984b01dc1a18f8b2a9e1364b874c0381b609f25eec20104164bc2101c20d040520ae050835910552f5e78e84e31e2d2f56040807908f12f0e5e184e709ba38725e1ce0709c6383a5ddd4ed2b612db65b68bbb247e06448b14bbb8326065489248ab91562fa2458d377257222c48754ba18ba617440424b718116023484b4b6da25249dc0cb920c954302340ca8fc08aef15dc5504b53a2ce49ec0c892409263115c32c89312b71294e1da844a92870cd44a149d3859227522bbc9d306220c7c617435794a615dc1ab4b4980ae2cd67c6806d1e811a662da869895ef2e4c57b8b1f86420c8c6504b158dae4402586c2f91d0d05e60bc8ee118520ce472b4af79a1e2e9c18e8e3486db2bdc1b6831f20592bde71a8dd5063232821b6cd0f06223b7a1b5c36d06d6020cbf94ae589ba2e32559cab316f9000e16480029567138c5b840f381e62aca571c96d1e912afed168cfe957b08844fa8a9f052d2acec5395fb07c92ab619c8333164d2a5e6528b48952b3294661831d1bb124be4978fa493e32c1cd1989f095232bb41968aea94a31bcc37a8b2c928f251c5284a7f8c3e188c57f4a479786249458049919072291c4c84a7b9322377c18d8e5093f727ec6dc4a5f9c962c8c5dd83151691291e4e088f1062a291a528ce8d2c7631d24a3ce8d065a251a523c9431a711f7e22487de845f08bc62b4947867230aa496c947125920e64b088391b9529066208c2518a9289e51384e709ba363a513cd8509c635e24f8cae5066a2cea4e2c23330e509e60f7827893832704617833b1ac127061999604936b36ac6a38d5b05f2369a4d7cb0d338a35824d4c6f30dea39f24c7c4e7281521064208540931711fcc98446b88d611940424953841a1e1a4a6c53327e924bed228f64922331e46188c1d092a313a345c68b178122ae5f08bdb092a2f72305c6030c161a32440c6110d862944186426b8cb2115c135880688735cdc05a98a7012a10e22a4cfa51692152459a4803a52644440be92088fff1ba43b147f39d560be473247f185f22cba3f3d1e124f205f487a422f845e0ccc63647e38cb2115236dcd6b0db63ac2345c68b17011f1e31c97a88f7718d430b8239131e101c235945e8d67045c11b8a2706191a2e5a68495167503b607688808c032c541d0839522f1176e92492590b1a488a2ebc65b33fd164e1cb839d278113661dd83b70d1d12ee1d98ab289331ba4368967305c258c21ebc2e1135d01c631a8070800f0e542068006807f015c01f82bf8a3241f2135c26b086d0a7e0268053086900fe1a1803e845f30ac1988be6833359cc73941878dae382a082c3e30d19035631a868a80e31024346403f8e0200fc06a901d32ea55ac404805700b20c3c28f80712f4a1974baf8e8d03f23e9c0828d8318923d7c19a94d8820b227c36a8f8b2aa2317446388371e0a365cb128f3280e365d4ab5880900ae01641878fa700e2360c78d8c4916f665c476140d5807e1c0480e803f2ad6015c28097a52f1214640828bd501de5c4a038c059101265d4ab58e8d18ba01c457d8cc319ba066464540718daa1f8c76a403f80ae1acc0c3851f007e08bc34798a7221e3be45b980a719c500fe01f818709fe1c0435980d532c2015c28f96b7061e136c117868f087e629c038829f057e32847188a7b1bcd)) (q (ReplayFast.packedGroup 6 0x33ac0398d8494ab5aac6828f9721863c1a2bac69302de0b042ba8e2b1c5a272e36589ca8aeb05bc16085750d26138c29f8bfc9397138c37988a5abd615122bac6930a7e341418e89cb064e295420b83c118ca3e94cc5829108ae18d406a998f0aea166c28c88a498cb0b447d549cb9a0a0c744e58fa52f661bcc6828fab198e36624e5d9ed11a21de44e58faa858305bc6328e2f0d26097c7d684e30a7e3b6c39a850705823d32632c69302de14fc7d684e317f92bde1a197d908a9127e7638d8b15ee3dc21abc86b1086127c70483571c552b8e6518ebe893f14fc571891d1c4a127c7154ae395c63d24bbd8f4297fb141c5fe4a558de6120e76b84831b310f366e882f91b7d0d5e23f994c858341cc482416f86ae05bca81848131dd05be6328f6f00ae319467a816f0c8633c47b98ec7058239ea0b7c3570d260f0429f83cd06ea2954a4f8963068605ba633d32d254a0ad48e043cd99ea0d5c6328057138e190c6788e151ee6362cba086d7317e0a144638f6b29661f6431c85a918ce0f32632ccf500ae1a4c6328d191c523e9c6658c87918a210c48e8f4698cb015ccf688d10ef2321c6328692998f19442854cc191a21de4643ccd31c593196cf688d10ef2234c42180571372278648e8f4a935f26bc190831b1a410d5e349835700ae14fc28d8cf1190e3bfa1abc0570d2633d41ab853f0a3627841938cc12d563192660c53f0a36222c9cf49e18a7e146cb5589e118cb443c503cde5014e327a4f0d6ab2f66278429f851b221e3c240538d0693c31bccb1a88c5117e210ca01891d0eb619446bd49c7999a330244fc88b334a3772445c31d06260c846634385a6a64c8c9b991891422495a1abc0570d2614fc28d8357070a3dbc1938f73199a33c477f8449014e33221c2c35719ea0e147148fa70de6227c36b8c652b0d0e161c299ed11a21de4a0a96351a0e3b646858e9086af33d41ab8f6f0d263dcc70a86431116231c45f88852806271ca4f8281341252d473149c791163bfc46387d919e263e46c5435799ea0d5c7148d191f4e227cb1a86d7118e4abc3ec8f051a0617d432898f313c2365a1abc357070b38b466a99ec86af1a4ccf688d10ef2235444287d90c8658d46838357293e0a04d048f0886af190c50398f91b3505be33383c129da527c4e3959f13860a34362816f280e0e141bf857506ae652a67ac05719e71a4c7d78d091c5e3dd4a0c8ced918a210c48e8f4c999343b4c53938e982733b46844925999224941908caa9207115c481461d98264cc22b9c61d0ae533be7cb877b1e0d10de2d8843688731964b9b90cd087133b60538f0a99cb233c7d2438d80620e325a4c6f31691337e1228f9c999b0c841918c9c997335b466c8cb9337a3ca2445da57283233322f5c8c90dae57042f5888a99bb42b48754cdbaab2335ed3c8f7099ab23443bc8cd3998658d4b5c8c9e99a31bd473d4ccbad725d6468142b98cc20ae2664ce51063a3472661c3230642327a660ce1f063a33e265ccf2b0646336265bc66104f5281e7848f0b1bca359c732861f0de60c845034ca59cf63cf424a8f709947120c6bd4ca1ab763b42126c623050a089c1264c8f9e6a125473846cd8b6a1b32644cf4905f239ca63fc0571e9a5ffc7d64c6d85f23a32635c2f91965309617c8dbc96931ba437a8e8484f3015c7154231846209e258fd10f273e060c903437f8cbe0dfc2e5994a961b07b42e6990694671b2c3874903946663b486696f32e6e240a584ca150e492bde374848295c369047944acf95c23e5a54eda7929325a5254dc6e92d41241614e89049533021450588e294eb35dc6ba82f91a792626370872492f70be473d4693836e1d0a2d3c66103de169a2f4c47f32c50f7e18d861f29561a4c46887792e910bde17b85e907bd241608e99d490e70c6c6e94743830e2e4a251d4e50522069c2eb42d58a6260620c3cb491f1e2c7c16a8187120a0b5443986fd1f1a1b2c25181870e86231ca8c8f691f123a1c7969493135607a46c849058a625392439c187203a0b52251c2d5030e1c0c80e4187830e2cd221bd64f10e60f62161d93b0586128a0c3cf8b1f1e061c4bd861f05aa1bf4a6e8437120a16a4392872b068258624bdc2d50cba5e92482cf691c463cb47c497832b810db64398670830f3e3c7678b3505aa0db44048187117e50e44828d9085ab0b545c947d58d721ca216ac2d51f211bee37d89888f9b0c9418386b10ea1061e0c3874285ab25ec3e68057064a55ccd4697ad1e9e339470581d303c60b523e6cf6912f61f3467e87d50466196c4e28291293e09dcb9b8533142f6014d4847d599fa2bdcb6c86f30eb623447c787792d711f363ea87cd0faa285c4bd4a378b6a58aa3e6c0570f99285e02b95731f1a6a3473a8f4f1c16631467247d59f162bdc3ea4a078dae68fa0c6c3d10319125e3108496881f0dc4207497b9d9e3e44503805712f52636066898d0bad26ae14894931152079c2d48ad7106925ee767897b1f1d26a632d8291303507360e6986492f73e444d489ab0cb60a444bd981b140d25ee18d897b34323a1a503cb0d1f1926a618d89a9127e281c14e82a11b85281eb708a070dae34b2484c5b112112776365919d33dd26ae7c889ab1dba3b2476f99ed11a21de44dc8dd4935726ac7da8e990636686436b8e32935726a4321875b11a2) (q (ReplayFast.packedGroup 6 0x39ca0e2c01900ae1a4c29f80730c66125c192825f2ae650cccfb87330de6141c0e285330556120cab48f48892f006402b86930a7e01cc29985072ad25b5c76b829d1f5a1bcc7a4848389ba41b412543cd9e923e7c2b0824a857719743818496855b138c46d41cd8032073434980732c36015c1568e011bea373c24a8dbc855b547cb0d8057055a3cc475a8f190ac21cd448242ad9e3a3af479c8735053a120a0e6c1cd0032015c349853f00e6141c15682bb0a663c6479a8eb520e241b448242bb80ae38147008c251b9d0ab626e8bd6839b01cc6fb8019064a67dc349853f00ae141c03985331e3213748fe4019839a38540e68e2d039a006434982ad0a7e0aec5e18bfc8577553c71490d51c110ab60398df7039b0ab47b9801900e60ab47908693079a0c8436b85411ee23dbcb4a901d118a547c3548e7b0fde21ac7b6829b05c21a9cad282bb0b5207347b545418dae14fc7b8896d32dd0f3619080730d2600641568f212a9e5e94a8f863f0dfa3dbc7b68077088a273c2d485ab0e4a1b847b542ad80320ab41e6854088df137423745418d2615047d586ed0aea3e841b883571e9515d6381901d1f4e111427186d11d2222dc46d45418d26553cb2388092a3e3e9c6cd8e911f4201dc22281e906e2278c98e98a526310f3600c82ad0d2658d446288c90efa21ac463951906421b5c1e685750b0217c480e86e70be6138c51995d30a82236c2d4843f29fa39922f9cf9f1d1e26ac1228d988be3321cb1a45818dae1c0c80e8fa509c6236c7464575aa9e20246cb8e8d2a3e337a1e6c6930c3e11143a242ad80e63cdc03982ad0d250b466978ed2855b58d44628843123a3c6200cc2ad1c2a0ab471682ad00e61a4c1e6801919e63304aac40199c0a1bcc1688dff003215d4700401980323264b018dfc85a30b441918c98879b01cc34982ad079a16042f8955911a2235c3bc877d286237bc3659a65192d17c66f98e4f0b7f1b2cc2845819c0a272c70045758d96138c45243cd8d2637dc2ba955911a2235c3bc877d2bfe50c46f483cd0c6216042e786ab1b7620d44fe8d23136e37aa1e6c6931bee14fc7148445079915d66f98df70d2632ac49285752d710f362998698855b0f347b98073055a0f342df8f752c6a22fca018cdb15c23aca2dfd635117e500c7ba85bf19b6542c5188f291e4a220437499ef0eb63c9c32886351ada5e44119900b05225cd450145bf9eea58d445f940319ae1a4c7ba9635117e500ca8588c70fb220bc1908f291dde16fc79286e90c561d6c66c8cb90bea17cc053829128260f6c0e9843f2d8e3c8a2dfceef0a7e3c9c238851b2c01127e1488327068d0f360398693093e0f341568f371f561b44aac88d310d6138c46d8e90879b0ab403986930dae0f3437995eb2c6a22fca0195591e6a138c2a244838ac21bdc12542ad80e616fc1568f7300e616fc15686930a7e58d445f94030a66120c3278cd10eb5120e3499635117e500ca858f6d0a7e17c42418f268be352d473742ad855a17c4349955911a6210c4f0469988e2146c9f345f19e6e0ab636b82ad2c6a22fca01950b2ab23cc4349853f0a66120c79945bf893e3dd22bac8c7105e50d224fc3cd1f5d120e00c94de88df210448e43cd8d2633b4b1a4357923a5944a1d416f823a48020adc46f19ed01ce16a807281ab1b4446d407382de1a4c29f807301aa056c1ab8e1d079a55cc48f848331d90f361e68e2086af056c1ab99eb1206120c24f8f74890706843e643578d2614fc48f8f7106ae3dd20adc15b1c290dd67038dd1092a36fa0adcf7502b633c418e837506ae3e947668f991d090dd618e863b078255cc19283752f5a67dc0f1846f1ede3dac3138d8a88df3df4a108f3e82b73dd40ad8f7106af25ec763415b99e255cc19296ab2f5a078c0ad42c18d3267ba0adceff21863daa06ac15b00e605bc7ba89c719e23dc4374835708ae3dcc160850b019a0a4454f864901aa663c7b685bf103d0d5e34989c71eea33c47b886e90a7e0d5c193841686af5ecc160cf73198e362a0adc07302de3dd40ad8e1d1c3e277470d415b80e605bc7ba815b0dd21b447b792bd1ee5056e7c18fa50dae2d2495e407382de1a4c29f82c10aea1cdc039830f02b61964ce58751289e1aa43568517310e67ac40398ef05260a54afd963d076a60d42ce9a5482b71a4c1ab831d08de0c3c39b853f33961d44a2786ad0a0e145c67098872a06201cc7781c505260a5496d95fb05620adcb1e936d2402056ca16446f86260c746828cbd1a06138cab98abe80e701cc349816f058215d437984830cb238ac5e185f133d6382469586cf0ca2528423745f18c66281ccce910915ee43c2241c0730d2605bc160857506af1bcc71499ed06ae234a039c69302de0b042ba86f30e6601cc27186d109062954632846f28061d6c2f886511aae2414571446f90b622b42a0870f087e16a42374c658c66138c63d99d70b5210fc45b941094ab1a4c0b782c10aea120c039869314aa1b4427199ed11a6210c435891d11b639ca567cacf1da129566368ed4890701cc271853f064a141c9cc40738de601cc52a8fa518ca67ac2414c658c661964cce8d051dae3c1c0539a2b21f12956cf688d3108624747a44073aae60c94bd681e300e63e943e681a1274501cecf688d511a61f64421891d14aa0f0431d83751eb2) (ReplayFast.packedGroup 6 0x4624949879f27d50006092801932ea1f341a3874b04ea5f4c0d8866b031e06940058b55039a158c00086d917ba2edc0098569014a29f453b8d428027158c5db81cd17ba2d5413a866b031e1a3c1f687c703c6071c0528a7d14ee25aa000c023034a049400c9975036e1f3402b8b6704ea27dcbe98737036606c4335818f16aa07342b186d917ba2edc0008013038e029440b8a7d1742226453b89b5351634fa009cbb710ba15ac016802300326054a3e94650512004c5d0976680274c949fb93e12316496494a82c71206037400942898e1a27946ca400b834a049400c9975036e1f3402b8b67068e1d2c4fb97d3100e0f2c39b866b30660fcc1fc8029010e1a3c22a87c703c611bc31f8275003265d40c7800b0a1a150c42e8a8f031e002c28685430af609d400c997514fa0d4c1448257023a5e8c69b49fd913e13646114125824a069c471c61d27f5131e964933d048243d224fd3b926424dc49a8910f25be0b1c12b824118f904961a381b3024a2b1c47181b1024a127c30e866b031e1f9a24fc347024e127c0848a3a893f049c263900b093d1f9e3f390e691c724fc19395fb0e7608dc1f4865503f1131e093802d069b238c0f841258c3a0064092852d035e510c21c8ab8824b187409284c7035e510c1a648818c0a46c2092c019068e18740db81b3036219ac0c784c72f3e06bc09b83270e7608dc56588812d5657ecc198a0307d218d40928087038e19e41ff942d03f60f4c5d2934e838f071c34749f78caa2474b2044c78c3a069426341c7844a11aa092c6b11432071c092868e8c3b06dc28c428986a6002c30e80e5051215ec2a19127227644b452e9158814b27dc05282411f82448a4fbd08b154242aa30ecbb713ed0d4e1a9861d23852786346868f0caa67c2471c8e303f1131e0c784c3a4aa4c849b893511422461a237c4c7098611ba458d757116126de07889b6939f273c0c081832321273e84e817f2169272e544817f0302429a4e4c9df05920b1c90c49b78556644a4d5c59b2069266e095812900f260e24bdc99b162e48c24a6d2030306442a209c70d082522c6269889f0d8a288a069c3070d720c2411c94ed2f3e06bc45880d28fcf1f9c86d8ab504162a847e08089217124feafd952292730b243869822923b1c1ccd699470b920f9a482d98134d1240e0a7814909de217491648e183fe082c97d47e984b61fa2000c037006a000485090891f82426a46dc147082522deb46823304ea32dc3e748b1af5a23dc0198a1f342922962688053144102460ce809109a5227e35486af09a509e6876827924e1222e9ae91cb02fe49b2439d203279a4fba209c2c9082502463628487012101b60368f50908f0b847394841a3f64dac96c8a79249d20d61d1839727b1207e16497be8ffb092c7154745874a211a314c3f30a2d0f161e2862927c60e849e1459faaae2a1a23cc04b008a11e48ba913322da167c8bc469381fa5efa1e2c3a30d250d56a4083c5080601f41aa46db913e222c4394581876e6112204cc951936329c24a8c928477102411d43578b020d5a1e2d96b078a100a176c6d9062e0c7417646998db624fc47084491dd20ca46d94693873a0e949e5466980c2520ca4e4629873e0e9c9e345f58a0213fc04244118b961042002c1f1000a19a2241c4830bea0f74222854710b6500c71799ef1c550f767268fa51c1a0f74bd145f5890638147008df507ba68e4ba145f386260c7465645f1863a0c4c65e458186260c742c045ed8ffa467c15891c68b0332fc54a84451975071e49c81c70f8d15d64fa84d48ad308740ee4541842a5212256c27501de60ccafd88b0894735746c184951a95125e7c6806d1af9120e68d8f8c82f74c1c9bd826122b90246048830502f5027e2b3809e88f3012c022915288df0ebc2b4435786ae37e21f1c3ab08f10f36b148a4286eb4e5c252923886af14fc4e49660855703c451c427982fa4752127c519323e43b40be9270839b473c937817d21d1061e0c39274838b5d9c10e86391561061e54591d882df0eacc46415b83a618a41274073a92e17b425640198d2605bc00c80730c66071402b951f31ae0c3c2518f712c360dd47638d8b1cf60f5c7b64073838a006402b81871c3a01cc76683252ae65eb4cfb81e302b501ce00c8057038a061c7c2801900ae071470e831300e63ca43278cf71a1a3a120c3c01900ae01cc29f85330a7e07320b7c16f036e061a0b7c01900ae07147b88019038a01cc7908f6f00ae14fc283827917aa04ac70a8f3d12da05ba13cc44500ae14fc283896d27c90736283896d27e907160e681c504f200620e6c1c500320734b0d824b9c12374c24a8dc0839b1a4c00c80570a7e141c27180731299071600c8693038a0734a8f961b00ae3b5c39a829d1f3e1bdc1e641cd80320714a8f8693039a0aac80e94e50c66635c35486b53336128c29f851700ae141c32b86330dda586c39b846f314a0f8c30c88b904963b4c1b883571d7d092e37684e30e6a0a7423b856106e2092c98b8e7303d235ea23bcf45092a3a2a237c65706861152155c6ed08de3d1c155835688df1b44271844508de56dc7a242ab86e23e720e2c01900ae07343498073038a0aac7d28fad088a11dc7a442ab8a7e14cc02b850709c61bb483882ab04be3b6c14e84831e990aae2719a7911a6210c435891d01aa)))) (q (q (ReplayFast.packedGroup 6 0x36c04482c90fca1ecc3d888050f3a20ccc0392c3300a4c22036c06d06860012036c06d289e015c00c852d0a4a0014000997503425f4c14586b1060e120c037d55d0be2551a036c0190a4a00141a181a12fa6016e28c8600800b15ec02b81b7036201c4288806f2c5200641a38059000a0c94be981b3000265d402d806d147a067c4014071836e0064cba857b00ae0d1c1928b67000a5f4c00084a1031e01c420580b9044a06740cf84d100a60df41f381fb099a4ef4904918926a6495c9b9911127ea2a8c12d88db09da0302112c019000215ec002807101725f4c40140b9868e0c9402b8737036661c45d997372d5660ccafd8c552f3e18ec01482a728e607e405c8fbd08a656ec11283e6817318ec39b843512ea13143a586e30b3a5402038c071036e00642bd8347064a0014be981b30002063c05c8803033a067cb9084d107c60e14bb58b04817306dc00297d330e25cdc26693bd24124624949935326e64fd401b895b01ba096c7fc820b0f2e4fecc54862927d501c6002857b068e0c9402b97d3036e000400c9975031e016c0368803033e4d4c9b9820b017101b602b8fa5064a1cdc0d981b70942063cc388bb32e6e5aacc1995fb0c7600a41538c5528e6128c0fc83d3205e2edc3a5862907f21314005405b96ce01c49b940058af60d1c02b81b700020064cba852d000a136c02c8fa500da0f742a2885f10d60354746400583425f4c0db80050a2e5aac55c4005836e0064cba857b00ae0d1c1928b67034a069c0d0852d2fa606cc0d88001000a09d4c02805b16aa0734038823b087e2f34a3183b9294a5db456289eb0906151c43088850ce223647aa9a8b023a3a24164918e847709d45308a53047501c67d283dd05c23a3202dc57b068e069c13a9805143a18ec1e581b7003265d402b832516ce069429687372fa60004256983301065c3410b81ed0056024c1c594a50c7e0da4241805b14b604747aa899c80b73e9449797a31e8d00160db801932ea15ec02b8347064a0684296830f2fa60004364800516aa158c0e6885d0db20a1469582e11a8500160d280190a5a15ec39b81b3036e0004cba98332bf600a402d8bcd28c65c347ef83e50772001202dc57b068e60cc04a863b034a006402d86a90d5e1d2c37199e109a9016e2bd8347064a60cc1538029003265d400081b700ae0c3c29686c90c762d9c0d384cd034a068439b97d30942063c3a783f909061f1c0f1805b1f8a519400583e92b8e259c1e283f5150a296c03886d9028a1ec4143878687d30fa44c146c996ce3e9449783dd0946194437486c92f463b0a05cd3bd231202e4888457b8c3a15ec9fd4679a4c646dc0be90d08c03481c947817f273d15ee0d081a5034e5f4c0db818f0a32130cc028b0a800f13343c380070f621f9223ccb0519c908960f185dd044911960a3881e8017002c9a443e9888a11e2132cd05050a3662038ca5b0fca2a12000c001033a0fa400c857b00e20a4c14a81b106861d4444f8a4317950976328826480e300041a3857b0c6600640db83e9036227f43a78057064a06ccaab80710a2d027e02981b3036227d41f383ab0d1d01c631989fd0e9e067c866825d013e241423280710b02134204fc6330e6e1c1c32a809e88cb24141c5846500e1161e9a89187221e02e49dc457b836e0fa4d264543a3ca43e40c1938088f32edc53a8d5288df1364288446b976e4cfc978826122a10fa60d0800086ab1c04b6684d4800f49249229127000e49320e3ca772625034e27d872c804b00fc3964001803200041498291052a00940269737068606dc0d881a703460f9c06999ad2fa60d34319944f33961d4428b98ed179611ac1aa402580020a5414880190362071c00081b70686009447e8001004a64340d881b706860fa455d851b163d0fa60db86db082d009600c800113ee0d0c148828132ea009402b87cd2fa60a240c3801932ea0004140829113ee009402b87cd05120d0ca27955d2fa6672c7f287370c6a26dc33d83e9034a4e8a1f4c01932ea063c60682898be20bb420483171da634846ef8db91bb6089c0f487fe804b00040d881b706860a4cbe98289069a08dc184830727b61ac428c97230f761a14232846b004a617a1a6c6db030d0a2600081b706860a5454386db051206942c34289800260cc01493db06860a5454386db2fa606dc148851926ba05ec95f91d526f62c5c15a8d1e838f5154cd6895e800300040d397d3024b5cdc40140018cd6063c00096ab024a5f4c3f34125800206dc28b400ba68a45449a1879f24d100060928633036606c400081c7001656ec1a689e1006200a4232983308960da4afb97e8838f31ec28784650895029664688db0149008ed49825b1546449c8c184132315002e00c81250c66002c63d865b123a175a005c1b3024a18cc000800b0f9a015cbe99805068e1d2c0288807036219ac1a689e100620fb4232858108d650ac54c844b071607ec4018479003265d4be9818f034a2d540e685630db2029440b81470202274c55087b1212e1804422400b927e0fcc4f04001824a5f4c00c8737036e06cc0d8866b031e0004ccd8fbf2b76243400587e680272edc2b1400babf660cc1f4802b0052078c0e398350cf2642a000d7d30002200c00c8125000206bc3e683470e961cdc250818f30660fcc1fc82a708aa181c26293d127be) (ReplayFast.packedGroup 6 0x53647e800102ee0532009c0230cae07cc4df80012c3a0f140028177039a0f34193890f08aa547c5aa99f9084e67f40fb8b3f00262fa45ed82e117b10f3628b8b1e83e707cc4df800129ce58740118739078a00140bb81cd079a0c9c801863b2a3e2d542f2801914c22f342128427078215bc56086191172004c45543cd830e1b6c54a944f03ca179c2fc8a611396518cae588d883e700040f98022814b0c741898cc480470f140028001137e40f40528023000205dc28b8ab8804700140008539079a1cdca73961d0a6e05dc31d83c107ca0fa42128427083e3f7c12c89070e9e158c0e68b550ca62b0431d84a10e960fb42c485e72cf2008cad188aa87d30f3431d87371056000429b853902ee2d541f4842b14ca533c4a385e514c10fa6000817705f62b042f28a6118b90f9631d940f289e1aa435784d5083e1674cb540a5800a0f140008539207a0f3439b89bf2c3a14dc31986590fc6201c344842708363f7cb8f8267014a1abcabc40a5879a18cc33584a1000205dc09b85d703ee00042b181cd16aa2b045ee8013014a20e41708bda87c7145c3aa43cd800205dc193834c878b00047ea4143adce14d2003ca61128d00161e68341079a0c9cb9b899b000a1ce400081772c3a539c0779003207a26fc0de96ab306615bca8f81f3028618ec015802903ee179404981dd294a080c3b2866306d266fc5e6838b2d9612841e283e314b62b044c1850d000d0f8e00081771f4a128c1eecac1176e0d4a1e6c00105ff0b641a342ed8d5a024a16cc0ef2d3d07cec4182fe800b00040bb85392c3a539c51f80ef2d3e26fcb9b96ab306657ec40383c10052077414587370c7651cc2f294a50406001456083530c32199c0f98bb711550a2eb9b8001064e1b6c30090472086458493a923b2a8e0ff404981910cce0b6212cc267294e0792127c81111da21049d74179939e30a20b8d6793322179a0b7c001045e2a5438b414d8a361b6c13c4137870e096205ec42501e502464558911066e0cc460340719f4a3a3463a82f91855007e0bc87df0d31006603a8e8d1bb20cac60040098e02134444f84d300a6259435040018012000402b88e2800300041a08019003e1d4c048401f800200641a0801f00e223dcad08b1e80e3000436d801906824e7a00cc61d000206dc1a0815f001200641779629012204dc28b819d00e255b2048c019001200041a0834502be0bbc0418215012253fc10d801f32ea17e436c854281232b5c13a81a3054d016e3f581710065007e00f800927f5007e000815f05de020cb5598450032002400083410122007c0af82ef042a020c1a2863b07e60fe415381a304ea00040af82ef04460d143478009160a0004a7f81b706820064cba800905b624bc9d195c5345e0f7200fc1b700b6146c1f98001068203bc2cf8001068a5bdc3478009003d016e00c800900020d0402d809181de02440ce8a8680b706dc000815f05de088c1a280090a360fcc347801f960a00041a080091c964e8a004c1a100321494000801f29fe002401f87210516016a004c00106820064000801f00121c040af81a5060e0bac0d986b10d8a15d43924009803e002400c852500020b6c02b83270db6093a00fc0190a4a00041a083e3003e0c1c18486b10c0a503c02d401f87c6000400c8341068a069c0af80090a5e0bbc10a8275030e0bb45aa4009803200040779833003e002405e84ff111102f605e8001003214941a096ab0012057cab68c23076e03bc1a284d9289e60cc0158fe90a5a14bc2ea8a872e6e12840c784830be24e3493a916127261e7c9c4400981de000400c852506822a1c1a2983300520694b9b82db031e002402b82eb0db612b40f88519323e4c1c9bd939522ba48dc99a814d0799002600098330052267c077801906822a1c1a2808700565aac1e581a507c65cdc29680bd2ada18ec35486af0eaa13547de83f902de006429685250a5e063c24185f122c24e048ec933b27324b0c9c99983001102f600080190a4a0d041f1805a80134e2412d80df017a05341d1820500121e6a1f1d4ff00010f764978fa50dd21d6c469886b11ce392470643cd81ba1efa1c2c223356e179a09bc89f281e181409b43579c563d246778d04854f1d54a079845113d0a2601b803b23e10a1e15a92e284774d94112c2d3260105be347868d075e19541c540b9af7a2c7a048d5fb01721d040484137817205c4bd683050d72229205cc4d100a622c2038c6b1060d01be4e489df246a0b2c981406d8e8e27d43954001836e0002002d8091f8a113a000c06d000a00640d881b30686000403780570ea6145cab686b101720674183406f80da6932000d7d3000a0d0c0d981b100da000400c99750942063c037819d033e04dc02b80b92ada503ca0d98930a8601c41768251051a258c1f3816f09a2607c2c0822482df0064250818f02de0df4112c35712dd04debe98005068604dc28c8b1e826f0014c49806f80da5f4c401801932ea00141a197d300b6015c03681b103660a2c05c81a3289e5e7c000955d026e01bcb148a3d161e120a09bc7550c765aaa037c06d003200141a197d300b60a2ccba8057036206cc05c81a3026e513c7f287372f3e0a0400083eb0e9226dc28b860d07e6556c0378029090638ac51294e9157a0a24cd140b9913e0f345e54071a6be458491d90f123b2)) (q (ReplayFast.packedGroup 6 0x14001802300265a5c11b951f03f20004b9b82d901de26fc0f940938cae18d4079883d0d19008e1a18001000a1cec00180132e6e5aac29c80bd1236008c30283fb121608dc4d8830d0a6e0a9417d83c7099207e401980af2d3e07ca011c001000a1cec00180132e6e5aac29c80bd1236024c1e083ff046e14dc17d94e72c3a03bcc19983d0bca07744df9a470056008cc2f40938c6a196449840238a72053429b4013b0e2000e00f802300260014000961d000653b4b09809280075f4c000802300060014192834106860c3c00982372c3a2d540e6856305da045c1199697061a0964152960d040a0b24859920f02fa463a102cc1d1792306c321850a822f07c451682c70cf1000e00194430026000406bcfd501d22b02001c0012c3a004c002800329da584c011809384d60d1a001c00500025874009823703ba0d041a18023039a158c5aa800304660c34152960d15522b640be920f102e269493040038682004c00281cd0002587411b81dd0686194ca7381f1093e21ec001960d01260a94b3f400396aa2b045548ad901d25a9c213842f02fa2b0c81e840b241e4a2c0019282812728bcb5484cb09922984bd585e48047008c32b866b0026001439d80012c36407435486b90d6e1c14381968f2d2e08dc18686050c2e08e404994e72c3a0d0c1a0970f2d520a2c0ee824f0d12081408b95670bc601ac1b0851f122623b2049c0d70d0611840674023857e001400980932e5a0004183830900461ae436282a504720a544df903d037a13540358033070614e215fc0010a6d096612c86ef0dea31e212ccc190dd23072049c013000a000411b94e72c3a0d0c1a081dd04b2093c5aa81cd0ac6194c04980e9207a14e400980050002109c2178881061a1ae436284d50a6d024e11b89c5158207c453e8bb70125093e0ac81272ace0a941274259945e054c44098cf0271093e440830c84772e8cccd40138026007e3618611000a0c1419282be80371fe43444013800a0004009801b319a539cb0e801f049e0964ab9961b0bce14e429b967903ea584c11d85e104d703d414b42598a32006a127c259132908ee0098346803f539ca61873b0476007c29c963d049e146212cd505054a567a127d57306d1007e31a951f3106007c1f5423b923e146a060c0f728c502e61908323178d02568fa81832209008eb0e94f7068d006e05c8013800a0c9428c80128033119411d97be80270d0c002801330ea10c44ca830304ee6014205800101d240f447981ab31360d049dc937127e6194c887925527d24f740718002802700641a0834300025874a7380132a3e179400d8023149e3e949b893f30e1a4ff2011c00506860d0400d80012c3a539cbde873b311a09ac5178bcd07820964295855b049d006e0008bf2802700641a0834300025874a7397bd000a1cec9dc937117e64fcc00d814f099a481c8879351230e4fa401b89590416096c1d1878701821fa442b840b088a004c278401bb11a09ac5178bcd078209643299255240e156c53c92de8033001418183250e76000400d80190a35006e1a0834300025874a7397bd000a008c80e86572a3e1c14b54828b2e1e626c45381f707a6125c513936b249e4ebc8c091fb269623840cb87c90035008e1a180012c3a539c002830300460134c4d80e9035623cc4ca9875012e10c4145868f207a09dc2cc85a70f1214da011c66b06820d0c000961d004663344df81dd10220252227c87b180231a45e98c731d1a0bb414d859688374c4c53b924287d302041f2c08305dd0f365f58bc517da66e45f443c594f60cec4d7417194f605c44d7434d87e611c2176c07518010a2e347971d0d190a1e5db827f13b64fb213fc28726e909ae2128bcc845f0c8418d8bf0840b0f345b6822f04d609fc1058205256109fe7e08aa1011242da135d27721e605f48ef422fa252424c0be9118830f00a40ee4171866227041908928812b156c2c34093858e2f6a009c4a10a750016002834500250066c4383ea8027001400081770026024cb0e94e7068603d404a81712a3e4dfc14b94510d520d34a27956d311a061c00c95631896272a0b8c0950002001407a903d137e0d0ca73961d0126004c0bb85390a6e0d34a2783e50bce62340b8834d289e061cab18a95139627bc224892a812b001407a80012c3a004c04a951f2e6e517cafd82970052199413f40958002001407a89bf06865874049801302ee14e4a2f95fb016e0a5c01480950cce4f6c14587372ada18ec3568618829b10b44834093800a000407a8fd48027001400082950026024c1a189bf207a053431a83eb322a115c415822f0a6e20fca8f801e845f0f9428c40938002001c002829528be02dc31a834301261cdc176875081270d0c36d904706860a54a2f80b70c6a410c049401fac7a0f04461826a8027000400282951fa9001600280012c25001e32b86590a7100160028013078a106c00380f72a3e1afc000817707d1001e0028013078a106c00080f701d214dc29c81772ac62d5400386bf070e0bec57c801f045d106e0098001068e0c9c319846107d714d4c418538878b004c03c812a83e7244c261402381ee1a3c30580e900f601f429c853708c268343189726802700140008177078a008cb0e94e703e6004c23d951f0bca0fa653080198002073400c8b54879b46f4932817d21b1) (q (ReplayFast.packedGroup 6 0x3a42fa460f85e62962303c6670cc252022ffc19705a6390cc0345f198e2125462345e580ee30ea2f0c0032525115622a94908bb713ec03b4245848a3b6468383111c59092631695970fb609222ebc04f24350c0618086fd0e0214da2eac52f0e85169e19299ca8b47513c67f449f8672521cb10441d938a675c20e849e8b3b0a741149a4e866f0cdc37a99948b3318b4a884597ab12144c2338d290dc61f0cc85868f0caa60d41da802b0bc601eca2f4587865e0cec5a6452bad86541a17dc52b16e62cbc02b8b9b00ae160417d8b83163a097cab9847d05362d4426f847f0e6664c45ca45858b0a2cc424a8b768b0b161424a8b1135662baa2c2cb1935662bc22c0d61b0a5515ee2af85b5110d15d65db933e8ae32bd458e8b9503a61b3217dc2fb17221bb45e043ef8c865b7a1f0c3ef07c2113a007c0df081a003a2b5c6cb2f15159e6d88eda87bb0854c7e43698c361b2c2d4978a810324b446080811861091639e86db06d107be7488fab092a3b620ecc24517e9057624381ef02b903160ec83dc8123031404845659e8e3b54d298fa48abb323c75a454399123afa295cb4516e6015ccd08b9a8863310c02b84308a1708a40c544f19b7612546f744d3983e302424a8c368997530cc669904898b04b42ed437586ea4e2a261cc2f18ee313424a8c1a8587301c76982c31859103e37b840e81e36274746401b803603c2011c01b004502f600d80bc897f006c45941c580360712180c01b0601026e00d809a82ab006c0aa442b803610aa256c01b138503b600d80ec8947006cc7a449f80365e4224bc01b3101120e00d989e88af006cc29445580365ce2088c01b0221114e00d973a8163006c058444f80361862220c01b0d8d0d961b28b7c8863694462f4415994a3b1a0dac33505c206d2202c3352c4d09165fc8bff17de09145ec40b981722a721ffcc5f34a2310a1bbc34b06ed0ff63f88b9a83b30ce419d8d4282df19341b881d9025a07a4352816e80b75eb402d43fb817231821f5c29b03b10426ad08109060d0f76608833717c90b0e3659747118a21ac39886410b620b0c4d943cd98be277463143839b8207a47134369963a0c545a2436596560be45a040c58eb212fa05bc0b7321a01ec0624361a9325d021a9d74706171b543658b7c85f71ba4c6f40c5a4b602d405b827500520312176c41516990a7e35887d481a7006c38f8154804b034c012415d853e0572040c18f128501a604080688083051c020402189fe0082118c66104610afe3308b0c855700ec81d4045808a0d9214ac0450881093e1cb872e83c3227c2d141d78eb215c20b7c6f7109d028635786a080d71ae44c3406981061fd2020c2011269008644f8964803741f484085ff0d5a006ca07806a80370d0c5b2804100d62d9401085650ace1ab42ee87510ad61594bdc80210ace177435a86070c221b0c2ff80030d1a3ef400d901d061a01a40f0406b96ca1462034d4c90cd9010601080030042181c2ff86892fad00860eb8041004204a4034856500d63f74202406b808201ac010806906825f1c475812702dd0106050829502c2093c0eb86b50d5a01041a342959f8e093e05080f7049e0edc444424f82be028407b886d2615028612786b50d5a028414a893b0e4d0a560eb824f068e02861a280a0849f1ab435a872920fa0d1412781d70d5a17fca078518849f153430786b50d5a1c945258ffb0c0e10ccac0824f0bb2075c03486110d8615942b381b735760c1413b97852d4e27c4538869d17162e1c5c48b430df22bca0ebc6b50d5a075c1a0872683af3f0c1dd907d007e05842ab850882df410c7f982b7203502863919aad1fde5f1c03480a106b21594d5c8baa807f13ec01f406983ae01a40b082bf00d205840eb816f01ea0a1a0b7c1d700d20a5415586070bfe1a3403481d701420d6430886c30aca159c2b5800103c6587481e9a9b148a03a4ad183052f4a05ba155c2ab00d2075c0b082bf8002559a155c3430c0e17fc346800100d2075c35a85650ace1ab4b0e834135361c9a14ac161051703bc143c001037901a635a86ad0e520a1c03e806901ee292c985428783ae1ad4356872900025a7a127c6ad0d6a1ca439286c1201e133c7fd8a4a83af420405083590d6a1ab42a685510aa64c2c3948a290446057c12780ef1402496c4fa81d720ba41ac7f690531fb612442068f18849f154435686b50e520a1c2a68553049e15740bb424fafa6093a143c6110d860d04182424fa0123f440be8fec840b279c6a5420386462f12078c0f1055602da079cc3d01e6302a00dc6070bfe06841a194e72c3a006a0d4c1a902ed073632b828a829b43e49668241267d045e4bd93b8820b29cc164822481e7308417c8c3e817b18d40828618803f18c431a97012b721a3a001c01f000a000c00980bd004603cc358956d2d5503ce1858239306502f601183250009008e0118013000600140778a86815f2f744054093a73248040bf928a8047000c0008a3f0026001405782370006008c7de873b00025cdcb4b951f2d5607e41fc83fd0126539cb0e82d901de0d0c4df81dd0bca2a4c2c282030cc6113c52d8ac113260a1c1a940af800a000c011830f00261cec0009737046e28fcb0e82d901de0d0c4df81dd15262b0431f9485095a2a3c1ee83cc804700040098023000628fc30040238686) (ReplayFast.packedGroup 6 0x128414a922926a606849348101034e4544023807f031e014400a803b006206fc11881c302364aa41c88039268a12949a6805307cd00ee028807f07ce0054128800b052a48a49a981a124d2069c8a8804700fe063c1c980bf269a12949a283ab075e0ea49a493552686143401d90330f36625cc51933104121504954895d04f502fe9a981a700fe06849349151267e0edc1d983ad26924d0c9a2834b3076073a029c08d076e0ecc9a49343302e0d2cac94015802a4d340b0805126a64cfc0d39151034249a403f81f70b1606cc1f38a43076e0ecc9a2934926860d2c0e74015a6a6068493481a722a2023414a922902024cfc03f818f002a1ec43dc89d3266207c401481b306824ceca2f812f0c1d005600584a1052a48a42529345002a4d549a981a700fe02fc1d593490a1a014a05fc05107cd00561d789ab0b360e32005d353034249a40d39151011a0a549148101267e063c005934d01f21ec43ce801526921434c0b9807206602fc9a292f104a2102c52b9353034249a40c7829524520404005934d01f21ec43ce81a722a200549a4850d267e0234c0392f1206609449aa8053ad3201849544015831e0a549149353034249a4080800b269a03e43d88827034e4544046804700fe014c1c983b907620eac9a1934500760d2c1bb80150b162a0c0df81f480a74d4c07b933f034e454403f81b107ce2524978827504c225e2005c29524524d4c0d0933f034e454403f818f02c207ac00580f7035d002e0c793530342069c0f5807f0016014c1f3400ba6a6069c9a4850d052a48a40d0926902024cfc8a8818f0c3240c49a2800b088e0e5c0b48ba90f62470c4e9875d266107ae1db83b3075a002a0b4c79d104e6074c0b89a721be4d240b49342835f252404292f104ea09847e4412f8302437a03fc07f089a49a203fc2952452040430c81eb0e8601fc0978165035d07ae14a922902020aac03f9352835f5cdc0d7407f831e0a5491481fd028e128409887b30fa2094c16d81fb00fe01ec04181a70972454499f827d28ae087422592a925e209840f542ab852a48a4080861903fa0b6c0fd818f05564d349a98b4f04fa1c2c271800316590aae14a9229020218640fe81fb0106063cb87870b04fb48a40a382db267e2d3cc1089d2825f0aac86f82dd04a607f40fd818f22a20a549148147020204bc80387b108c104be14a9229028e036c03f807b010604bc9a483a5073a0e8c9aa9343269a112c97882cb04fa102c35584b926a504be097934307da4d42097c12f0bad0b7616e9151099a0a54914810105ce5aac86f42e783fa0a54914814700f6186412981fb0106063c01a80db05ce4d24239840b306260749a1879b025e175c3c242e781b600d40fe82952452051c12981fb031e0b9c3ba87ab08c10b9e1ce983126850b7612981fd05b607ec03f818f0c32496c21190df269200d4561829524524cfc5a78047028e04044e987b30f622014c2c878705ce4d0c1d1870b33024d32129c18f268a094c226926903fa0a54914810105ba1ec43ce839521be4d4492d8fbd22a2605c9a44395889a49a401a81fd268a0a54914810105ba1ec40a3825300f6020c30c83951586036c239915108f7109c9a94395809607ec03d80830c32228c3c3935507320e541cb934d26864d24cb085d308f50b7614a9229031e1182129d351268a012c0fe81fb031e094c86f8035052a48a40a382dd26922b0c1cb8787089a1ec4934810108c3274c99f42dd83fa0a54914814704a6437c01a9345031e0fb49a1844d24d2040416e80db0556454216ec395009607ec30c87870f625fe4098934d09420b72226c1a126a5094e1e583f307f24d249a1934503fa0a549148147088e094c155850c888f1b74155c1a726a5094e025839d007607ec3ba8823128201fc041861930ba11341559a1c83fb4cc414a922904364aa403d808300fe27e4978834128ba4cec169800116220adc8e1946b24d22aec7e941c1884e03b2097c07f0c32559c14a9229025e040407e92692f7a470a097c18f052a48a403f808301ee112c97882cb043a4aa40e08035028e011c09787b30f5a1f4440281fd106609448e197bd024e49a4013808b267e1dcc130834b22a2094c9a242958c320a549a480f7088d11263808729280a1d1a14ac619052a111e4df9352852b19348e1864106824cc40a5933f0c3a49a421f803702a6186403e80e901de06cc33c915116e2437c2b181952dd62b7456a83cb07a21124223934315be0a5423086590ca615f455746418c824cec30e926902a604e40878307267e0bcc32691c302fe2d12341c21b154a1b84177467988161b749a9986909924392326d64b0c8306949a946358772112a314c20f11451876086819d2c19186e04181fb07120d244384619a6a615349a843f187e263aa308c66d1601175e1d093548b270f2c1e896dd2685061e0c3945e8a2b03f4b8582b5318d140611189f489ff089c14287ca86db191c2d8836d2c9d12d63b387508967197ca67844f29962a9a243c1bb03720212242c22d09f6175c027805306aa14942a68051009a013c4bf834504ea0f4c4898916808712dc25a8485090e12cc35e84ff0e021404021803f09f6128420584330c06185c1e0940f130214549f4935127ba4f3c92a87d70b2603944d3803b105218440fd8065028a5fc49034611809a))))) (q (q (q (ReplayFast.packedGroup 6 0x338c36b862d066e39ca011c30f04ee35ec18c83251e962dcc671807f1e8e191c0cc82851e92008c48495ef1e890c665b982771af6073c1de8e090002547c79e8f1918863d141f58e7284ef09dc12f8f4b04ee3d341a9975f16e608cc1f38ce306323d1ca7289c5052201fcb4b951f0a4e561444d94f2863309dc7a688091e923cf470486d706a6310c3329419118e2314a8c884d10d60c64d3a87691e321c0c6738f4487cf2dcc13b8f4d0e0a55f4af98809004509de5b982770002310a13bce7316e60ce413b8f470822567c70486b107ce3d2c36b8cc30fed104619c830f064a3d2c4338e0884ef0ce4119865b138a0a44671973704ee60140a643e79c12015c3a895731e923d1c7a182e112950f2602b8f488333382436b83c91e9a0d4c8ce8198879338247a0861f101235ec671828528321de4bd28663112a032478c43199e823cf44b686ed282216a42d88f451a5e39cc1b79a4a85af3afc18c82d71e990c667048f4b06320f24d2f8ce286333d2c704831907ce35ecb37951d1196338ca0c8f4a87cf1b5c18a88091e921bbc17087ed115e1c4c4b6995d19c61664621431986560c621e4c329065635ec4aa8c4286330d4c62142d785e23d2c73985430792338c18c965505ae1b4c4d48f42879339cc15086f51af66374b70435380022dca0ccc199188503561f380d5173e073e29184d681ab03542aa854f27f503561e4835301aa13f427c81cf0dd22dcc36784db05ba16a438788b5115e22b4a8c8779280656fc5a8800b0dd266dc6948b070c7e1954a6d8a9b04ae1644599435388222e7206ac4fb08220f2426d8353163a03545974353973a2e64457877906a510461f385572a1d005e290801687cf0f24cd78b72879313ec5cd40af8da21ba4cfd4017870e005a026c04d015d04be026812e878f0134243405b809a016a17ec04d05f90e760268410872b01342fa438d809a2c221bbc04d07cd0d8e02686b2845b0134116434b809a1202180c04d0d2d0bfe0268e408143013405042e7809a24ea16ec04d0d210ae6026846285570134c2042a3809a28aa14ac04d285909f60268a1e84e3013450d4253809a2852104c04d141107f6026889083d7013450641cf809a282a019c04d006502160268084835f01344444157a21e1e648c340eb8c4613fa026c04d02ae249a026c0eb009905ce2a8855727f5055e000890082274fd4d3693de80a3051c028404f888a4fb2026c04d009e2b02088d9ef0dd214aa048c091010103ae0c7897e81931914d0540af82261dbc0b940439ec231ca00bc7070cbe533cb3c9947042e0eec00b84fd039e116c0429543086603ac30540178086160c0ab9679315a1c1c32f99472cf20eeca6782170086160c0ab80850b8a1c740d780c908b2005ca0f973d0c120f1c1e48111015e114c01982a311b9032621980c90c26128a021d6790776533c10b87070cbe651c0f598ad010a17140218459311907ae25b86af0cbe07ac219965b0c0607f20f5d0bf0d5e59e40f595f50cfe07f6abc94de83d71af43579679299e197cc938879078218e421e844f04e212ca021c6af008610d20e7d6790776533c10b87070cbe651c27d958309fa59dc22d8675010a10cc21a9a830c06032c4bb80610d5e16220d7c3872bc9061ed1c8ae483031e74819416999260c646e4412f8572567a094c80d11aa1d7a08dc667293903660018ada817f015c5ba40af88aa1304773407f8cae5e9403cc00329c9014e3fd812080a3080416597be80170a549148051001649a40c9933e80174d4c9a88053052a002c30c81770a32145c192961b00ae55b429b8bf3120d014e0288295245206ac8a88197267d014614a922900a24d340a4800b0c32014c8e18159147e3f54ab390df01d24d248a883a300f24cec1a09331267e2d3cbde812724d200bc07d8c0313aa24e420586dd0f624d54bf680af200d01e630c800b00a6470c51f90df061e01e40c097bd24d101e630c800b00a6470c51f8a8d0c32002c0ac961d06c5014e30c800b052a48a4029933b00f2437c0c18a8d159a0acc998969f28ba03640749151011217fc5b1407980a6002c30c82fe80a70a5491480fd006e002c30c961d00a24d341a09331267e2d3c49c89d312324d543d987b1100a20cc954805300f2061c005861906820a545a7922901fa4cc499f89d30f66201441992a929ce40c486f807f269202fc8a8847b01d902fe14a922901fa4cc499f89d30f621e7404480db0bfe2664978825100c101fe0058341052a2d3c998922901fa4cfc4e987b3100a20cc95487b10f3a1eb43c6881300a24d3449c9355006e052402383a301c61e1c05781c300fe454405f9269132a094419e82f102ed02fe2c9881c80ff0224c018999268a09444d540538f3a002c30c94e72c3a0a549148051269a05240239567037a60049a480d901d2437c1d191510f0e0224c018999015e4d1412881c31355014614a9229001618640b080532662559c0de934901d203bc8a890df2d6e470c07e933f13a61ec43ce981d00a24d4a029d0310c32002c02991c302c20a5491481bd29ce0b64a2e834101b203a486f933b22a2060c0448a8d0a2217fc02b92f10cd227fa029c12908ae2fca028c00b0c32102cc4586dc80771654216971480732814180400ba6a6069c8a8933f00164bc413a8261002b0004583400b8016) (ReplayFast.packedGroup 6 0x324094852300ee4fcc26f8b828253047c05f957b2bde2c1c3108129176a0db459c412992662e5a064cb7f0d9624ccabb8b790576231a05fc58100ae2e6c0648b61023e0f2c33580bf025205ac2a693ea82531d5c04e8b4505a2122c09440bf96c20efc322811f017e0cfc14c40bf8e7a02fc5b0829316ee263c5d7429390de64945c091a31125032608f83cb0cd603243a5829305ab11c49f442938b0203243718b61077e191408f862105260c945a282d505f22cc4168c735077e191431099210af608a4578429381921b8c02b8b61077e191419282d08193032402b8b610b020c3c3228bc1064a2d2c57e8d0d166d032608f83cb0cd60a4c238906520c216049f5873d017e2d8408f8539031e032414cc8d534f22e7a149c11f05261d342a697d527d50a4e187805716c20efc322811f0b020c9412a95bb05a204a45768b1305262d1a094c3bf0c8a188416a82990c8a0cccbae85f7117604a216ac73516022c945d782290abe17ec51b42d196962bf47158bc1175a1cd41149417101a677c14cc1b715b509561e5866b08e2047c9f440c9877e1914310882f106e221444683db24220954064416b8ab211c208fc44316c1031631c80c4817f02fc5d3405f803610941a6400d808e081c15a816b023e017c3d2800d0d750a4e36885b503a615ca131c8f700b5078e58d826303c62e3a131c361296a2cb20f1c057171a02745dc4175969a00042b3412f8a42005cbbf40eb896a1534ce540c5878212b204ec023013a0c9402b80eb351a52e4ab983571735027612f80af2ae6078c321866b013a03141b78a4d06e231647448d9311aa0a141138437093e218c3f082631f263cbc4908f6a813b02bc12f805701d66a34ab98325158a078c119959f29da543ca198299054a1534be985fd02ea027414082d1025e168c4668b94825f1ba439985b50c960f3a075c1e3015e097c192853f2ae603acd1c812f2b3e0a6414982d197f63704712833909510a4e29f9a39345a316424c8e88825f55cc057825f018a0dbc16a8c5909323892075c25f015e190c02b82930eb623547eb8e2b2ae63e5c075812f1f3e163c682412f864a015c6829063025e3c1a075c05703c6317cab98f9704be02bc32182930eb6234c42688d52a323664168833b3172528c7cf8f710e0e34143f0968101d6197c79a429380ae689c12f412f8c7604ba0f1c325289e015c0db8b350792097c05786e909ce00042b840af83c602bc23e832500ae000cbe993a3241205fc0c1929330e244420f1c02304be0c9402b80af08fa2dd45cc87510d62567c58386512f462e6a057c2fb07c65f4c2a680af2d562e640db8adb2ae60c94bd681e304be18cc20e8b070676117a057c2fb07c61534be99573064a5eb40f180af07ce1d4435898b100460c943198001083a1d4435895730d5e0a4cc7086a909360fac08e831d19fe47b488e835b0fa50a4e31980570e6e320c32c845d20ce25dc1498497328a178a1f5c3250ea21aa435780571c56327c4d08557037206ec1a28293099e27d446743e787ce69ac714431d863a475a1f3cce91c1a3d5c18e81d325810f8e19299cb284e5ef4c758b1f17310bee28b8057123e2e6400193fa815f0c9405785a70ea2247cbe9854d0d620becc5893a303af48240c19110815f015c192944f03ae097c7d286e90e6668dc14c8f6f1f2a3c1405784df1315075e192944f2f5a078c12f83e3281e1d542a682fb0d620004acf98b103ae5f4c22f43c980022e6a1b7c25f018a0dba1b8c0571a0a33fc681836f949a23547eb974b31820dbcd1c802286df0c94a5c80af32562b4a16aca4d11aa3f5cab98dc11d1228dc65942d180ae3a3a11dc3c128f2113a002c005162502de16880b70b021994a04854d000502de76b83cb2b761604a8f80b704763b4c2ee82d50b5a16c477142d5a21a029c65e42d187923b5c76c82d51d6a16fc7678955184e395409682d109be09da168c6cb0c561bb4abb856b118a16a442684af06de0dc416842d59dae0b54d3a8ece85ab0f241f382d5079614fc28d84e309420dcc9f943e78792138c76c86cb2ba63ad21e4d5751d8d0b0e1618c2a86a726bc583431988fe158437b882c830f2cd40c38ab285af1b8437f95c90d0e21dcc8195e505d625f213bc02304ee0f240cccb731c1202bc0118ebf0002310c0bb81670682211c93740af9ce6008c16b8199015e3d320ccc199319502be02b80ae8333008c0cc80570632150c7a643198332635c671819900ae3d24a278f4300463afc7a385b52a3e1774ced93a48333066428c427785ae39ca0cccb7300463afc2a68e0900020c4c621817702ce49ca057c5430047008c5b9407f91020bf4d4a402380fe008c12f8f4a80473824190873d00fe3d34000802331b602bc7a48c431c1209dc6bd8e7305c20cd49ab99c32b62456c05d8f19077a14649bd40af9886008c13b8d7b2f4a198c32e968f1e32566c7a281f91ce602ec0f4913c80ff00046218e0904ee35ec328833b015e015c7a583210dae338c316807f2bc502be0008c4304ee35ec19d86511c123d240cc8f4b015e338a0ccc2771af63d2470495731e8606647a389451ce50666ab98e0900461d44ce586b10332000c9d1831d19c506667a180230002636c704851303c63be467198b1218501fe37a8e72804709dc6bd80231e9a0c3c1928f4b1c12)) (q (ReplayFast.packedGroup 6 0x14fc01793992fa6476400e923b208e00641c983a309c213949c98063047a223a00cc13101324e340329393034e006404b899502ee530c026959e803303a40179399003a48ec25297d323b2051401b804724ea0724205973721e206a40458083076a00649d280cf005201443ba882303e203ec1bc405180a2042a045c1a9026200bc9cc97d323b2007491d81c101fa051401b804702fa022cbee81ab0692093a0e4c0e9005e4e6400e923b094a5f4c8ec99a72d4e5b94015808721e22a2c19f8019035607060fd810b02be02120d5c0373146612200cc251003a48ecbe991d901fa051401b8047076a4e94008933b068a09b40858019270101960179399003a48ec29f97d3208e109c0d396e5038243c41d883b93306019204cc131085e14fc82380e9309a069c0d599a725ea43c4b539275013207241d581c08393411c9c9939f0352181c22783f7306106a6017801d24765f4c8ec81452712660c1e88294828761c458f4133832e4e02098c131273e4e8c2a6819e80c700bc9cc801d24765f4c8ec80fd028a018c1d1839f074e0e6414c939327124e949c682fd26be050c09987b30f5a20143d181a92a8e29ac27582e483535f2447483ed163d050e00e923b208e0b2c0e4930882634e7c2448b9280a30834098402f805e01069d1804103424e7c0bb809d0a31010693a804100a24e4cbe991d902c2050c0d4828b151506a693a801d24765f4c8ec80fd028a0484bef87a10f2e1edc56d81a722c24e0404681a9065229620a1c01d028648ea0d4c0df2065047e00197dc808301040c78bf300ae06a2020c05109b6007491d97d323b201041d983ad07764e249c6848f0926047c3f297e10942129c00e923b208a4104a7387430a8a4e04167885e823f4e949c9801d24765f4c8ec8145006e1ec408f88a30c5208349af8131868a4cea08fc0e301be43c4b9b9160808301449c9801d24765f4c8ec80fd028a0584407851109421c2c09887b30f6220140fe935f04120104984811f0016082c17441fd803a48ecbe991d9028a00dc02381fd0e46002c9d280e5074a254a104c01d24765f4c8ec8145006e011c9af95470412002c072820b0f0e61641d29389091a4e92007c397001d067e08685190dbe000a055d2752fa64764055860080a30a8c0289389273e0fb428f40518546105c13784a1076e03dc0b08085003a48ecbe991d901fa051401b939f00a2067c16842d5a1e25bc49cf42a3876e0af436f978f2ada6232137c1a9076e015cb8741a98a324e7a0aad3a528ce4c220a8c5592acd050e0c99380821b21d428c40fb8b1a4c2200ec01d274502ae7de8a8a805f155c9cf401d834a23e40d2801d005e43c406d80e301c245849c9933b084e09bc2a981430a71007600e90f1005f0d3c9cf401d821a4d7c9cc814f0c3a0d5c93a8153034a00749c684c905f661a40a8802f01f64764b22939301560a541e8938905aa042cbee40ab806a4d7c9cc814f33060b54bf3810b306245843c083cb311d007630e9275011600d4086935f2732053c1ab81a500960e640aa83670f0e1e0c3c787a510b202ac1e581a92c964764cc1801d273e4b0c2a696dd06d66014d1c93a50ada4c242c685b8835304349af9399029e0e6401a804b02aa1e1c3d2861d24ea0694b7a964b23b1055630e927501160d5c086935f02a60694105820f2c96042c99d93a5067e0a8c9c9410d834a411c0aa86b1069a0d5c08681a92dde0c121abc1a52c96476493a860115160d3e07789ba869b0d348b081a515b64e040ca861d24e90d3607489bb273d0cfe9c499830f29042e9af820702164b0a18ec70b00050bee1d182992c8a4e4a16bd44f0a3d01960a484a527124e941cd8035008e0b5c99d831d06be15fc40c8815104619cc4d3858b0b1a16cc205930905f6019218ec047274a4e24252814905ae4cec26d839b063a208c42984f3068a668a18ec2d726760e6c01a8673134e162c2c685ad0b5e102c984968705f75f9406d916085af0e6c01a80e1041a1e043ba96871036208c1af85ad0ce5042e9af8201041e4c2408593a485ab012c26697e72719067e10a9309010607f4005807b2c3a06bc000938104ae2c1c13a819f034e5cdca76957b0bf21842168d1d92a8e58740c7800111e901460fd820904360874108800b26be4e9498483a1059601443a280e127260fcc87842bb8af25ee214cc399073e4e341a79388852b2544b7a429388d62c1a12ac78d10fd082610c8208847b063c0e041c9869e1084b92976b0b36072420c844e82d7088414a41298aae40f208fc21304110326a33976b0b360094018842f071502fe57a8b61023e02fc0648b9d17362cbc1df86450d961884ba388c7118a20bc44287ef07b619dc58e824304825f2a064c0c9173e02fc5ce80bf0cd60f2c28e8b730e662d841df8645023e1884a5d95bf172a231c417888507b619dc57a823d325a25a45cb905b08e2170416b40c9817e0f2c28e811f079619ac16a80c9017e04a45df86fd16fe2d8408f85db0c8a18841e5866b27d21a7c095998d06b265a4c3f86e110621c9444e977c825303245b08645023e188412a81292b7e231c4178885127a19c41ac85a91736176c3c5872a825309540648b7d16c2047c9f4880913462c1cab7955f15b5032605f8b61023e1c2c06486cf02522dd4d1c95d3173904a608f8b61017e) (q (ReplayFast.packedGroup 6 0x684410c83c700ba01840448557036e134444f837d02d6077487e89710131007602e80610432022405781b9025606dc1a180f5068a5aa401889952fb65a9c06783bd20ce00a44ec811f00e22c1c060801c80630d0c018944f2ab900c604481b727b625c401896a900ba01841a18099077a547ca7280fc81330224057855700ba06dc1a1834501310226057834301ea167cbd693db2c2e155c0dc812b00ba06dc1a2809d0032233c22f80891a9a2492057c557037206dc1a180f5044227d405786c50d6e52540859689060d042e02e80af0d6e1dac085416b86861d4413540af84420f1c07a805d015e171c14b410b836e042a057c0f5044206e44fa855700ba06dc1a1817d015e5aa430e947f060e042a057c343003205f42ab80f5044206e44fa84d10e12017414b8221078e06e4095805d036e0d0c2e8955d015e024412294b9321a117a057c221078e174433580f5037205ac2ac83430b3e02bc39d86810dca110428e81eb080502ae055924282fb017407a822129ca0a5a04cc01915822b6c0b8809902f74d949da870d277d05e60ac8e2a82470c1c152960c823f0064091811e82b317b42364155964638ac592974b164104ce1228018812749fc0bf91e4811705dc0bc826b0442006404589cb0e1a024a098ce190a9a632a091c3c5024343e40c191e4803b2b6c583858700324d94989927f21f2479410082b30039047e00c8b5514f608bc4e040718122261448884c304b201c41ef9243262629dc603410b81224ef207ec39101fa2b6c0768b5281fb03f42ab8ac101f7130c52080fb06e903f648988ab098629040bd80fb86360b0a076cb0715b60f5419a8b2681c7317c0b38ed6818329cc19a81c68133026442e841a81570b2c98940999d420c6c72d405d85220a340dc81b706860a0402e944f2972015c0f296ab0256018c04c854d013a55ec05280ab15b62e7c32180c116962d045a3991116790306199845e815705dc09588028133018c0dc834300ba04aca5c96ab00ae0a440db828131961d4c04c80a5952a2a5a04cd44f163e2b6c5a2848b173e0cccba5987b15f9022e0528e2a80bb01740314065a47249cc0c9937c80bb03d414681b900ba27d417381b706860d1412297ad2b3e53b4b0a93db0c3a1ae4362829f30e25ef426a8089138e2c7c2a6811280bb0a340dc8271036e0d0c07a834500c60914bd6959f29da58549ed861d0d621ae4c3897bd071a01740448b1f0a9a0192044cadb148e02240458aeb15d22bf419c95ce81170c7cc7183391621022657f8b390672638a032d373119e298c715405d81ea04a42a883b326de4b748ed92532406442c4a682b1048e0172031c3430031017e15f839d04a61caa026d7370099014ed008ed480a332f40b38bd0809b5f4c55c40458e0200fc394403b8776112a017c0e902b2049c01382a52d1a033a00ec0ff02fa5caa00cc019208e00748b080df01b603749c990f126764e8c2a9939f003619f402f401dae6e006487880e32726411c9d181a7084e154ca7380ec803301149af8131005e4e6401d84dd274600648b0801d24765f4c8ec80fd068a002c026818f034203e493a93810f62023412d9998809b04c4017804526be14fc1a2800b273200ec26e801922c2007491d97d323b203f416c90f1270202240cb825b291603e2022d7d3005e00eccc181312732137402293930746007491d91d901fa00dc16d810b08ca4e0201dc1310a7e007491d97d323b203f40a2803b024200049d18003009a1284258403b805e4e6400e923b009a12949c684a1008a4e4c9d183a32fa647640a28037008e411c3d2878700a24d7c28a82010416083c961930926764e940e1859b135600ec15d85df04d2113a028c01d2476011cbe991d9006e05140179399008a4e4c1d187a50f0e0134252938d09420d14005820d03fe0552026c02f273200648b0801d24765f4c8ec80fd00a201343d04051803a48ecbe991d9028a03f40179399026214fc022939307464e8c00c91610242000c38584f310a601363d5813301f101169d181310a7e0114028804d271a0eac0179399003a48ecbe991d901fa0514023904701ee030423983cb00a6128427086ab0712629421493890692195430d887106ba021440a815f0f524d7c091820f2a8e07149d24053809a4e341d58045026214fc07b84730796014400c9161003a48ecbe991d901fa0514029888f024206443d292750f22618416a4053826214fc026938d018203dc028802f2732007491d97d323b203f40a2804700c602ac04581a12d3e4d7c105820f26761a149d2404d808a04c429f802f2732007491d97d323b203f40a28047073212949d18051011603dc026938900a601941e5843b1036215404c406581ee11cc00094e680a700bc9cc801d247612941cc97d323b203f40a290392e52014c1e585b733f24e92028c43f005e4e64be991d9330612449cf83ed05ae0aba022c01922c204c429f802f2732007491d97d323b20514205806500a24e342528ba903224e8c07b927501f6660c1d8804d07e24e7c878819f008903ee00e802f273248ec028938d094a102cbe991d900ca03dc9d181310a7e03f40a28047011601349c489a7104a208c3d188530242026618e84f2811700dcb43870b023d0196017939907324e34028c41f2745006600c93a2809b0ec40e040198262) (ReplayFast.packedGroup 6 0xc9c099404b800a2adc1e940498096012498c40998d622b22049c005013d024600083fa81170c442ce40898a9a1462040c54d0a3501c629485d480d301f4034406f800a0d1a036c20f082500c61ca806c803b1cc42f5401380261cf4018831f062a32b2009ccb51cba0c446e440058102004c1a18019000a00742c08b3901162c4200ec013003a0d0c1a2806f2c2e0264001406f82ee004c1a18019000a5a3c044801306860064002858100dd004e009807081170c7c575403182d236e2009c343003200140458013006102364b0808d064268d2009c345010203d400e8fd50686022c00c800507f6167c492812106760234acf94ed015e004c0eb408d9a9e0c844b0408b813a0d0c00c8005011317cc0d68c9281030004038c005165d01be5938b11062a2ce202dc3330676355a018c9fb063668c2014c71927790016be98004801b041420d400580520d0c1a28019001a00c4082861d000a05fc93182c724dd00160028345001a00c4082861d0686006402d806329da245404e8a4680c7585c0d0968e80b70d0c006801900de016a018c0050686006400087af00620c1403785030019016e5a2832d011100c61a18005001a00a400080f50362257c1c987af042600640c7801d0d72072c3e782e30b1601a401888f700b60c241a4837b033a06849ef81130f6a495a018c6b1048a01c4a0d400d800a00340d093bc801b00c40068029068600641a29365056600140c7801d012649fc07f88fb0f421e5c3db802d24860b3447a84a100de4ef400c818f034e45ac046816d05ea018a037c5810489018e0f382810a66102c0618763164900c61a28005083600b60d293bc801b00a41a18019068a4d94159800501ea5eb4000800d0836187454393db31c62ba2006c3430f5e601418481a130e2117a002c02906860d1404080052f5a006c00c93651546490c20d87af05c609b4c02830922d64b34c3890f90242638c06d800c803718740914005800a0a4400e94e7003600b41a1944f00ae62aa016c3430265006e07a801d037a054c81e808106860d14395817b0036513c1a183451c5609140ac980500dd006eaae8178800b0204014801d068603d41a2802d289e015c0de94e7207a054c59a8005324e05ec0188e2b14da01ba002c0570686513c00e8345339655740ac8e2b02f61024319944f0e6e16a433d801b000a0a9c87c8bc326f2091c96340059c56000c2c28004805b02041a293650686006403180810052022c1598ddd056600b46ef951f28aa589c769402d85662fc437a967311a2235c3bc87c5005a4c4c05582cb03d25aa40cd8ed3299e02ec6e7402d8502079c03082e30ec64b3401681bf0bde089cb06973f03aa490cb7680a8811700a4159814b00c6020407a809101b2018417192cd005a081cb06924301161e9c40282e905f2408206cc2b302964c4c055820103d21874b54960d24fe009c47d80cf0f4e45ac40282e905f2391c60294cf01763812048d51f28aa0e0c989408b8db62192031cd57011602441a9806281230d0c00c805700520acc71584951a4d022e040834526c902061a180f5068a022c04880810032036430e960d004e043c0678307260249bc8ac82f304c2355a06cc3450686022c048808101b10266b0c86fd0132039a06cc2252465030619a832b1aad020617194552f5a547c478808081230d0c00c808b00520d1404882b7256e60149ed9301005a0b4cb069232815f0a7c35886b901330b9c393409186860d1404c875901221144bd694ed27b661c495b824721d102661a283430132007491982d3260209b48ac8197180a55ec40480d8811700a41a182c90116018c1598099015e5eb4a76961527b661c42289217048e42ca057c343011600a403182b301320a44164801d015e55ecaba8809000638ac060832b15b503066ea8dd91ba201dc92840af80c600a4159809081331874b5494ed2aea024604883390656377a048cbf1065a3012045c02901160acc031408b858e0b241a1808b2f5a25841718099066a024460240999a6e0246b47861d2445022e045832906562f62045cd57066a2fc2014c02923ca0d1416391ce805300a48db40898d16015c10f4071821a146436f8581013a1a2c1968b44805300a400e808900e24792044c0f502a60a1a038d80506860064014861d23320bcc1a291cf0f5e0c248d582b116250176622918e805300a48f24031a89e015c0ef81788053463c1a28c44803b01c41a280f5068606dc0dc805d003a00a4ad8854d2a1e5eb417180310c3a006409581170112156c5f740898642353c73b811d23c2446c13091b480e303d41a181b700ba007401495b10a9a00c430e855b15b500c6a8781b9025606dc1838a87054a58344898adb07f609e2014c01d0a9a06e4095805d036e0d0c1a28063006203b40148171077a6844a8f90fd2d5251540bb8913111608bc58b8c1a806300742a693b88053015c0988090803b017400e822d04d60074b238057037204ac02e81b7068603d41a2821904421cac09481330b3e00a422f401d803a4fea014cb1f13e100762ab80af0112007401494e5037204ac02e81b706860d14048815902f638aa014c01d0112155c0dc812b00ba06dc1a18345050204cca2794b902626434048808b02b2055200ec05d01ea086400e955d0c620a5a00ec1b7003a00a4cc2960c8053)))) (q (q (ReplayFast.packedGroup 6 0x6c40418510804b06c400281b7002a0d04000802501020c945c9997500b21344044808306fa0e041d783ab0752024c3c9958d0a9203fc0274089836606c400281b7002a00041a0802501020164cba83250c222ecc042800b0942063c9de925726e62004044821d119d0166192997500b211bc2a4408186820054012800132ea12840c79257277a4dcc0148147167604d43d988131672063c1938aeb05e2036419e402d84ea042c44b4015834600140408275005a06940708014810306940828341012a510c0409459161d020600281a3034a06740168105068206c407d9443021a002c00081b303da32dc45b82672bf62004040410d812a0004030810d160d03eeabd95ef2f1203ea086c10d04b6319a086d155223a0ad489b410b8c6a143a082c1a5020a042c082802d033a069400281b3021a07c410a806e821b018455582371091042eaf7961f00dd01a665b861500d102065488b0080d326c433082310e0e0e04040806904fa133a082c06f0346067400281b129da09d410a809f00ae0bba073d36523ca0ad4966980504ea039a07dc9d70279039e2ba8b06802f14841c38017332e10d4b9984d080db051c03640e197be450c12b914c80ff0384002834100322c74073863300fe50cc5a282f906222baa073c7590e1603840af80050682513c00582db05de670c1c2821b01ce15242cf85bd15f5039e58e944f00321ba40958b950b6a253c15b920a81c303840028b930682002c00c80e700f607ec10d8b1d0da2091407e859f2aa626b44728aff0dd257ac2a2854713ba13b427794ac81cf1c2ca7b40e18eb202f60dd81b715b603844f880bd068200140af94ed046602ec08f810505dd03861a0801901c25eb458e80fd23ca0adc4cf92cc81c30d04002815f163a027c07080572972086cb55868b029a19b2070c019013e513c09581e501a7479415b92cc817b2ab417640bba9da08ccc7e40a584ea0a4a003c15f000d026e2018559080d02560008b1c811b001400540898416236a040c2350136120c13d40658002132a025c46b001a2f6a003c01b30e2006cbde8341000202540008005011201fc032952300365ef44f983410d1e088c05280bb01ce015c116954f2f6a034c0258091124a0234b048081000e02f2046c0010119012e2e281f70bb2553c11680572f7a00044f980070a7208ec557804b01020382073c0a500365ef41a0810c81771c8c2a88002814b0224032800529ca1a3c111807f2a46006cbde8341014a0bba04ac151163d02261a0801b2f7a04cc02b813102160224b238094814b015c04ac019000203ea044c01b017604cc05283410262042c032801b2f7a000408281212f4a198c044854d0aa66844b8980e681130d04002956701125c4c1e98185012a4e3a044c057011104861a097ad133e04cc09881050036042c02b80652f7a001400c800b0b7a04842358091124a0ce463e40e1a70603845f0410d8006153458f40fb81221ef40468924814b006c30e83410262042c02b8065000200147468d1901765eb4082899f02aa052c66e921310f61d82032c01b068204344ca401b80365cdc00d80ef024e140417f812902620aac17e80a505be0d04543800105b2048ca8f9a1102b2517cb558245004e642c09d854d2c8e019407d4123800200140b48275003603bc0528341150e056c0914169803603bc093812902620b7c55582ef0b96299a0adc1710aea26ba099c13105dd049e052801b025204c41a0800105b20014093834101de2a1c00c94ff02650566bd283e88267297c52d817f132d049e077800102a20ae40598027024e1802094c00100360b64002812931ee5aaa094c00100360b641169a5c814b000400d815905b1006e09480e90682029400c8001048a006c56080908253048c0528341025104c609980012c3a04c40acc341014a52e4b554133868204cc00c41559d1a3374909814b0482357c645414ba666489416992e682670bac111807b06820014c38810d0176027468c81332c2e5fd40618a4e82670244bde8001124a2c7cbfa87bd011b0ce4046413185d6670c1a0801902530004122809100362eec56040a586820004002805707d20bbcce1961d042a088ca5c812b003204a40528a61013a2a52052d44f0002054423a942728360294354980a8253672c0a882dc814b09140008005014a177453089cb02a201444f7412386820062085c10b021b000400280bb0466047c177810d020a09d208fc07b07b90436000800505de015c074810d021663f4119809e8217042c177410d85de015c082809e8217015ca76809e821307c4a42949c820b0014bd681f103ea08cca768cb730ea03a41bf808481ff24dc5d88fa481fb51ac08440f583be070c34194592f625792076c5f11da5039ebe9827701ce66246f240e780ae039c7d38f371c5a110ca1e40e7ab7e231446488430f8203d4076832101ce110c6fb40ed8daa4fa42218df71e42047407640f58daa38a47b78321023a47d4076c18d0939039e8fa809502fe63ac94240e1a6f648dc0cb915c81b70394070910681b3194459b86cb09ee65b2055c32d05421bd417b40a38dfa2622045c22901161dfc0ad40518156028c05380508187154c001405180024a3c04e805081475ef405580a301760c9458f40bb800205da057c32502ed02ae1e58c8081531dac29899be813f) (q (ReplayFast.packedGroup 6 0x13637a8c10806b009405c8c60801f01ac02a854d0a4a1284026918724aa133401a8923251e0404250853f0aa6154407793e927e6037c1d180f902925f343d89967001e07ec9ee97d3331a06e446f40358a9a4a3c080804d099a2ae488785530aa200d44ac93e927e600141d181490016659c10594ff26e101ae02a854d009a244a02ac54d00aa4a3c0269187032a4ee202ac54d02a600140058553099212f4250853f037601ac385800727d21cac072839d27e64dc4026883500aa082c0a784cd30cd01ae2a685250a46154c0dd815309921484b25813927d2009c08799a727ba461c55c840d159603ca034c12f299e0e1c290815c80a300946308c63184e02ac6084025804a0142032d62b1d11015e11387d910760932029c06b0b41013ecc68276806f1bf42b2402d81263a32012c09d00ae01a4032802d006e013c0028acf010202b401285970ffa09dc1608052815b019402b8037159e00b404082770ef6092a040cc6b1979014e7ca8ed500a60202032d5bb2fa6153428986e30c6e013c03298b7016a200a049cc2b092a3122045c61f0e7e23243be84450a8d0226b4d884a810f592c5aa407f8dfe169203cd3fb0a7e146429f805080db1464028c05100d300040274051805a00dc04e89d100a2190cbd1827680a30274034802d006e274413b9a3900a21512034c09d0861014601b802d0dd2217c42d886b2806541cb39968b0b523a3463d805a80230514008404f805a00dc04e8ad0806f013c5cf8037009e097c76d4037806e013c1e5825f005a000481185671a1206647178c130a15013e2c0804f006e097c0288e551966029c18b80011b82022c6084051809e00dc02883cb04be00b428b81990a9a1254af7957b1aae21a4769404f8b02013c01b825f00ae0004001957b00d239546088d4319660cbc0814069809e015c001957b2bde01a4a27830f000200dc12f802d0e2201b46e98ed31aae309c65e82e103d20304b1f86eb0b5201fc76a406d800201b44b98bfb17ca0f5c62d406d993e34041eb8c8480d3000401b825f1da231644b98cfe809f00dc12f802d00ae013c13b849500d215342c0957b000237046a18079062608ac0c580a7196501a60288580809f00dc12f802d00ae02dc7688dd31aae513cadd86d104ee1604187854d023a32f40008e5534a21c44af780a70c5e089c17080c11da629bcc25963e806f097c01b804f00d201b472a806d010e144c650408780da16040008057000657bcabd8ed31ba6355c016805705c20a6c1ff80c12c7e16a403f85b11da901fe002890e80db00b4036849504ed01b62c0800100ae3a24371958902ee01e42f040698b023aac0348001005a015c13b84951b76134c08e81672fa602bc8cc4069a89e37a41898018809f31fc01b825f1dca3ac4371958904be2d34000817702ea00b402b800317e63b14d1c9288806f097c01b8edb1d5615b40168057009e160403480032bde55c47694069809e00b4a5c9589061e1aa4a288d571daa374c3138cbc806f097c02b8c7f0b0201a401b806d0a2601fa040ce290506340a03fc00102ee01e4947406d8b0200042b6802d00ae000caf785dd02ee01b42da929500f3059c1ff406dabde00047468053092a3d7c2d69290806f01a46f28581000200b414e803705c2333c38a89cd065616d461a4037995e3a346048167006d01a62c08057009e01e431980050cae1a242d4802d00ae03ac13b830f092a13c48c68cae809f160402b8e1700f100de14e8a3704520c44ce4402d80ae2e6c016809d00ae00040718177006e144c2f04037813a00040bb805701c638ac13b811d2fa64652016c09d005a015c76b402d805a015c682402d80ae2e6c0168057014e09dc7158001062e08a417880e3031500b602b8f06804b1fcc7834021804a01bc00080370042009400c8005001665d400a81b10366063c052802d13f208fc02781a100d260cc0439805259a485c89d92610c1e096c06e81810f7101a6c029552809f002c12180a51766425caa990f904b6070c583806914cd00de010802532ea06c41f281a7036600040d88085043600540028bb30bf200b6580807f15f900860128015036600b40d3806f004206ba016c025003206dc00281b1036601bc1758001012a0e5405280f5015a4b7cbe982b7240d009600a81b7000a0d0401281a1034e00b402b803f008a1cac1aa86e10a320d2c81281f2805b00940d381a1036e00041a08015009e00b400280a528b20202016c1b30362001401281a7036e000401b804f32ea01b401681a1116e0944296818f196e152428c95fb017e055a036c00500162c1c28c8059a772096c8c3404f806e0ddc01281a70a5a06dc0008b9332ea0d0400281b103660c9404a800b014a2e7c0278b0703ee66b4be9805901ce0a141988aec809f002c5cf802d0a922e6c5c986e933de234c435804f30ee68e41b2404f888a19bca838b5c806f00940d380010942013c01b81b3036200140168b0701060d0400a818f001602942258211012a5f4c0739a9304b609fc8c1912700da4562040c0050a325f4c5854037800a00040db9975001600942968083179a013c0fd81a717260d042508015031e0254be980e700b200dc222866f16d62d740888b6e806f2c0c9b4917f249a47e49f284e909ca037416480370d2501667d28b69177a1ddc5bd404f836e) (ReplayFast.packedGroup 6 0x4401d8015036605ccbe9816114d2026428483b3075a0f0c1b1955700da12ea01dc1730a0d00ae00081732d69008e9de9189032e495a009cc15160d0046008802d01f100460b0801101ee0edc04282eb057a0046011802b06e60d040208053002605840119667001600acbe996f705b61c2c175800700c20214521839307660a2402a807f00220124bed95b101b6010c08693bf07ea479498993ab028a163401d4011ad52002c34782db08d600440238a8529aa0b4c6a880b91a8223fc69f4055810a587c0f8837f2f5a14ec0778055277901860748b1d014a27c403080d080a700ac03b951f00265bdc0b080232cce1a3c02997a50cc65a9c1c7804680a700ac0118372808f5aa4b0f8e8d08d636b46c684c517cd004e015801328a21bf44f440138682008c0158373008209440b080232cce002c01597d32dee0b6c023827501d20bac04280bb07660a2400880e701de0ce4009404780461c6c0b096672dee009410a97ad29da567c1528a67290a042404b8053334d004608693ad277e4794023801080c736346d68d730632360a02dd7db158100ae003802b02c2008cb33903d01d22c1c005806d00b1015602d80e680570d040b080232cce00ac03d80e904ea0094bd6810880570584015808305d61442015c39502c5008e01089e9004600140d981af000e0d0426c80250766098c01580bf00aa02cc3b88062817f00ac036986a80c72d5c77f80bf16b623fc13b40238682018c0124017802e00d40698c5f004630e40728c4101e600b462740f38d96680a072c01701a600d462f8c512b7e231439886ed09be11fc07282a917f503965c2907a8047005c62f803501a609dc62888bd2bba16a4bfd8c58802f034c01a8c5f0d96008c22e80172aee09dc62d88c71fae0c04acc8c588047008c56d40e18dd21ccc23f84ab32020b1445040d3986600b46318467000a34a4347865b0caa16a45f28c5b03b63042068c0d30031032e14780cb023502f605e806e813f1a54b164089850a32ca03ec1b701e9015e39982270c8e0a1431194190dae62fc46395e304921f643f088850d361bc40e8824d04ba0f6433b805730c20954573403780964072016c037005a55ec148807d0aa6027a01bc02d28a2012c33297a512aa0ffc016945100961b9c33297a52a3e68441de8037011203cc13b408981ca09dc20a854b0aba11fc06880e11d1e3e7c150808881c309dcc37847681a33b4cc378ed680fb00b44aa86652a3e0ef403e808301a215ba04fc02d0cca5e94a8f868d039a1a3c10b8ad6805b06dc1de80e1203a00b4b538104805b0384aa7901d009600b404f88aa81c3040ca8f9a11077a0384746409faa3e5154a72854d077a43f404f40e181c23172081c107000a040a083da11020e0ef40c796a7021e53842ad4105b422063c0824107877a063cb539a110a9a1dac082c10f009605da081c1b717ca002c1428bd081c33dbc6cb8f3302de3e7204fc00507a5012e08581b7013e012c16d810b00de0c0c07083bd0e061c14a70959b000a5d7c0fc800d08d6350a070c10b077a1c0c33280e08097027c08583bd0e06012c332823301c32554081975f0209012e08581b70d72042c1de870529c2566c025800501c20c141a0936522b2065c91940e182160ef4acd87030c1a22e41819409014a1534b7781070285012e08583bd2b361ae43818705000a2b6c02588b9060611ac00c820301c1012e182804b2ebe07e204fc10b077a1c0c38286b92d1a2a04183830d013e22e4087804b800a5aa41a0804a821f5aa4560410da6ca5e14921410b81ea1bf4382800300da141c0c393f2813f027cacd830c820b07d443e410380f60a34c9f406980022e2a00bc069002d033600280cd131a171444b4101800e01ba07fca35022e0f4c102408f8802023cc3540fbac962ae207cc0070179027e11995fc804b009404f40f5804a6932009c025002503ce01281ee81df00942bb40ed804a29fa075c0251379039e012902081cb009497440e3804a36ba070c02517d5037e0128bbe81bb00945ce40d9804a2bfa063c025167103060128bb4817f00945ac40b9804a353a05bc0251d4902d60128ea0815f00947e540ad804a36da055c0251f4d02760128dc8812700946544091804a18f2040c0251b5101ae012851c80ab009428d4043804a264201dc20d0b7500c60b0803a805b317c13b800b00aa00c4021802d010201ac1428bce8103073cd28402d98a6073c016406b97c61db452040438a463142018c4df0016015404095ef008601ac01699e90061010e012957b0085020601284df094201542a68091010231ca048c0550a9a137c250806b005a020603b93f280d7137c250951f077a2b6c035854d27e6179425093f300ee0e3cd3d8c6e80d70094a8f84a10eda0244b4a88c7118a546442180c703b1015601a827718be539432b94f10a9a314426f86ed27e6153c34783690d1900d60128c60806303b460b4023804630e2004c00f09f61c040dc81bb000e525400480310e560ebc09c85cd2b55008ed088025001e128429f8c63006a008c27d93fb27ea156428e827727d65f4c1d195c524120fe408c880309ea187492b402398be00d4631400f8a42153400780230c3a61d42ad4023804a149400781770a4614846308c631872193c01a8c5f090a3174011861f0daa1cfc45f94030eb6))) (q (ReplayFast.packedGroup 6 0x231c5838fd701020194213808280ab00845c18025000a015401a81b71726015ca5e95590ca22c1ca4f8b1d0a962dac5779419118a2ca443582ac80af01541858b2f11a21de4a25803511a21de4469886b109a01545788afd013e038202ac03500421cc458e8a5100aa015c468877928322bc4659809f0bd1015e005803500aa52f4aac8651160e02445b040558016008458e86d7006a29445968af30c5a0c7cb7c833716be0244583402180422cbc58e8035001259cc468877928322bd201ac025006e2e7a005c00b006a2c740f199ed11a21de4ba080dc806b015c012400b804a015401a800b0042022403693fb0a72032ca7381bd207a26fcb4f80a1026e01ca044c02100aa5d7c01a800b01aa017e11981b9000a03e40dd872b053e017c1868a1331f90156010802500aa015e0058b9e80ab002458380350e16037419d8055163a1b5c02b87f7196501561878b1d31b60024583833b00aa01bc07e93db01a1015606e8b1d0dae0024583805501b900d601a800b011100d65a2803507fa2e7a04ac61d004d022658e80ed173e03745cd83ef15e901265278048810b152caa8407b80460022035c33b067202e202ad10100a9018e2a68026806b002c012402d80c60184042402b861a18143068233097d009e015964b004e049494980350011009e9de80f5005a00ac949800900d6009c01a406b801201ac5a2402ba526002401593bc804f009c119804c80d70ccc2b34051993a2c5467d404d8c3a633cb06403d831e25846e583351a6d00d69de819523110076b9b8ab8802f14e4007853c80130134016804d0012005c01a83cd001300740268051007a002456d4051809a01dc028801d09f62b6c007800900f606ec07c861d053e1124565830d01f6181430b809b00d5007656d804d006a01dc5fd8c63012a26e419088bf2806007437a8a0e809b013401b8024810716a4024404d98c61d64026805181de0142032c065196501365fd8083187200d436b8bd10c5a0c7c02696f8810700d45fd875915b658d445f94031822536c04c8537296a020c0028bd117ca08cc50b8088813300d45fd8adb2c6a3044462886b118e3f5c04c8bd118b659e41c385a92c561a9c62c95e518bd026601a8bfb15b65de4b1a4095806a1b5c36a8bf6803b67b4607400b8cd6002a00bc01700390246066801c8117107400e4089a9e6007200fc01f0039020e21c801c8103271400e407f8cd6623203ec66b01d501ee33581e080ef08b400e40759b3e0072039c66b2b1501c6058801c80d3173c00e40638b920072030c5c70039016632d801c80a719ac2f3404b8cd60242024c68f003900de01b800a807f0124659400b807e014c583800b005a012c001876a80a7002c02c804b00a600b4025876b0006007402c853500e202540468251050a099406c8aef0da2022a02cd51f32ea007402c803518be316c2828c1080b3012c016876b0006547c58e80590182031c06f85b1036901665978b970a0a2e6a029d561015101061d780c88073153401c401d84ee2e640008c5d1d1a00747d480ab0daa0ce4b2496ba8077683cb39401d803a002c7d2401db4a63b5400e853f34721c2c62e80411d1a00ec2838535009602ac36a87312be657bc9d8833500c60a6c699403b89ae007429f870b00750106746956b1ede317400e853f34721c2cab5850700a621ec9d78335025a493c0208d96803b007402c8e8d00c201a40398fa8803b38a403080591d1a01a47d486f308fe02ac36a829b2cb23e745cc801d10a2576403a8f9480c301847b740758abe189437d407390c63e92034c02d1f1501865cc80611a0638a40559691118a1fbc1918f8b1d1a0a6cd2c895703a601d401e8f9480c301645cc8e8d00c23ea405586d51e66588446887792ca50186d088f8a80b32e6400080591d1a300414d811d01560c845e9862d2d2227b446282db0fde01bcd2c81d318d21b84343804518de65546294059800202ac7d28c01064258cc46287ef01e101060a094e12d1900fe0259450802766ec5cd400b805a547caa786fd28a200fc009800b00ee36347bf8e8318ae07a4989833500d2314a005d54f001600fc009804118a6547c7bf86fd28a2363474189e308090106aa7803f002601a4005c6fd002600fca288005001601040009919160d010637e803f005a66fa009c01300810156044800a802700fc009404180821bf43b4866328a2591ca8f800513c611ac0d396a680831bf4a28802d1b2200fc02080770dfa5144a8f805500c201642d485ab0146020486a8d7e80c3038c86a8d8080b3111420780731151015637e94510ed2198c6b740418dfa5144aa78d96807f00fcb23852f0dfa1da433194512a3e01bcb0f806f2d4e001c020403f805a591c297954f2a3e00fa008c01100dd00fe01f834129ce5874a3a804480a7012c94d404986720cd464840478d1e1cac23c4027802a03a4b068027019d010e358829f008a004a01dc003173100c6009802102e600fc5f9402b8326495a009c02b007600c40b98161037a03a4b0e80050025010600280a480270094258975f021209d40094031805600ec0b980110062026403687dd004a001403e968d034e2c1c02c800a806305cc03681b3008205cc01d834b149200c400a80050022063c03e81a704ea03fa020c02b03660014020803100fa069c0524041804a) (q (ReplayFast.packedGroup 5 0x4c5608015031e00ba00ac01d0015004e007818f0026005c0054013831e5aa2007c00b001a063c01380030e76001c0378043061a00ac11c8ac13066021a006c021001a003c0af81a10036002a007c00d0682005401b80090032002c0098323007d00360118021001e005401b806f061e00a4018800b0012000c395808d007a004c01f85a9050a26e445f84692806003419c950b003e17046a4400d8e5601bc6d58d510dc2170402289e32d520032011c021001e005401b80290012008c03780310016000c3958069007a004c01f85a908d23a2419c83351b55008e003800a804300540148027001226540108022801f003c0058001004e002400a89950046003c010c00b0002025200fccb300ca3a2441091e7118a5d22007c00b001e06dc004854d0372005409f801f132a156a00fc1b9036e002c007813f0012005402d854d0012002c560802f157100560028014802f003c0134015805200241198017002a007cbde80d6803f08cc01a800b000e005c00a80310066007c021830d0052587401098750059008601a830f0062002c003801704660054019801f0e5616a41ac8021006e00a4477961d0012199c03380391d120ce402e8cb11eb900e6343975f03e9007e00580070052539cb0e82330e76000c020802730ea199c00f8039018a01fc1a8403980a601f41f08046803f00a40058003004e022ca61801e8067002c00b8033000601e459a4033806a00c400b803300da01e44398f40806700d4119800b000e010c186802900625b3401c804e802f00a401b817300665d7c02f8016806700d401b80f9037605cc0dc8233002a002c1878021005200240138165319a63f4a61805f0a960104c3a809704e600cc08a93fb0ab2011c509976b089604bc030958334c6044c4648eff0f820624053805119650106014807a806b0404005402daebe63a2010c0210053000400540218016001cbaf8233002a001401b806f00620084395805f2d9a010cb0e830d31d203a4c7e81bd0082220c25880f480435d7c010801780165d7c1198005006e1cec00180c3002e15340dc81bb0cce046c21580670092294c509844b011e170c025802c804300dc00480210016001c03780310466005401388cf2f7a15a40148b0f0139008605783390169005600a804c802701ac0568335016d002e06e800b00aa00d43ac80210a6e03d2005c035001601cc187807715ea18b402b8013160d015e005807715ea18b403981bb00420094187800500aa00d439d875900b2019c0388b9b300a61b4d4886490a7a015c5cb4073806a1d6405e40578016001431680550012009401a8075163a152c042966d31a2) (ReplayFast.packedGroup 2 0xb00020024012818f2ebe003c001800b000e004c002800d006e004403797bd0e560c3cc38856900da1a8c26380931956326c01d8cb2802300c400840038026003400580032779004e009800d2771004e2a6800d2779003e0c7800f00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36099 : (runProg 6 (evenMask 217) (s36099,get4 s36099 0) p36099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36099 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,(R (R Z6232 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R Z4392 u45 45) u109 109),(R (R Z7166 u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z1972,(R Z4948 u90 90),Z1972,Z1972⟩,⟨(R u117 Z2739 117),(R Z5370 u90 90),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3795,(R (R (R Z6706 u47 47) u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1182,(R (R Z4633 u45 45) u109 109),(R Z7373 u46 46),Z1182⟩,⟨(R u57 Z2091 57),(R Z5061 u86 86),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2898,(R Z5476 u91 91),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R Z6862 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1479,(R (R Z4767 u78 78) u86 86),(R (R Z7587 u64 64) u128 128),Z1479⟩,⟨Z2278,(R (R (R Z5167 u45 45) u86 86) u109 109),Z2278,Z2278⟩,⟨(R u121 Z3028 121),(R (R Z5680 u45 45) u109 109),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z660,Z4234,(R Z7027 u46 46),Z660⟩,⟨Z1799,(R (R Z4867 u78 78) u106 106),(R (R (R Z7740 u64 64) u95 95) u128 128),Z1799⟩,⟨Z2607,(R Z5272 u106 106),Z2607,Z2607⟩,⟨Z3351,Z5813,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R Z6440 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z4490,Z7225,(R u68 Z1015 68)⟩,⟨Z2009,Z4968,Z2009,Z2009⟩,⟨(R u53 Z2756 53),(R Z5389 u90 90),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,Z3835,(R Z6739 u95 95),Z225⟩,⟨(R u57 Z1248 57),Z4678,Z7506,(R u57 Z1248 57)⟩,⟨Z2189,(R (R Z5081 u86 86) u90 90),Z2189,Z2189⟩,⟨(R u57 Z2926 57),(R Z5506 u91 91),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z462,Z4085,(R (R Z6900 u64 64) u128 128),Z462⟩,⟨Z1519,(R (R Z4793 u78 78) u90 90),(R (R (R Z7629 u46 46) u64 64) u128 128),Z1519⟩,⟨Z2432,(R Z5194 u90 90),Z2432,Z2432⟩,⟨Z3094,(R (R Z5717 u45 45) u109 109),Z3094,Z3094⟩⟩,⟨⟨(R u80 Z735 80),(R Z4277 u90 90),Z7087,(R u80 Z735 80)⟩,⟨(R u4 Z1834 4),(R Z4883 u78 78),(R Z7766 u47 47),(R u4 Z1834 4)⟩,⟨Z2660,Z5293,Z2660,Z2660⟩,⟨Z3412,(R (R Z5830 u45 45) u109 109),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3708,(R (R Z6565 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z4552,(R (R Z7262 u47 47) u95 95),Z1088⟩,⟨Z2032,(R Z5012 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2807 53),(R Z5408 u90 90),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,Z3874,Z6795,Z304⟩,⟨Z1313,Z4722,(R Z7528 u47 47),Z1313⟩,⟨Z2225,(R Z5109 u86 86),Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R Z5544 u106 106),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4142 u86 86),(R Z6967 u46 46),(R Z545 u91 91)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z4816 u78 78) u106 106),Z7661,(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5213 u91 91),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3180 u64 64),(R (R (R Z5761 u45 45) u106 106) u109 109),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4308 u90 90),(R Z7115 u47 47),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),(R Z4902 u78 78),(R Z7799 u46 46),(R u117 Z1900 117)⟩,⟨Z2694,(R (R (R (R Z5319 u45 45) u90 90) u91 91) u109 109),Z2694,Z2694⟩,⟨Z3456,Z5862,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3761,(R (R Z6669 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1146,(R Z4586 u106 106),(R (R Z7319 u64 64) u128 128),Z1146⟩,⟨Z2066,(R (R Z5034 u45 45) u109 109),Z2066,Z2066⟩,⟨(R u117 Z2845 117),(R Z5443 u91 91),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3977 u78 78) u86 86),Z6829,(R u4 Z346 4)⟩,⟨Z1398,(R Z4748 u78 78),(R (R (R Z7565 u47 47) u64 64) u128 128),Z1398⟩,⟨Z2247,(R (R Z5148 u86 86) u106 106),Z2247,Z2247⟩,⟨(R u121 Z2974 121),Z5571,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4187 u86 86),(R (R Z7000 u64 64) u128 128),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1744,(R (R (R Z4851 u45 45) u78 78) u109 109),(R Z7699 u95 95),Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5233,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z5780 u106 106),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4346 u91 91),(R (R Z7141 u46 46) u95 95),(R Z914 u90 90)⟩,⟨Z1951,(R Z4927 u106 106),(R (R Z7832 u64 64) u128 128),Z1951⟩,⟨Z2715,(R Z5352 u90 90),Z2715,Z2715⟩,⟨Z3540,(R (R Z6100 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R Z6278 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),Z4404,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1976,(R Z4954 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2743 117),(R (R (R (R Z5374 u45 45) u90 90) u106 106) u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3803,Z6713,(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),(R (R Z4641 u45 45) u109 109),(R Z7389 u47 47),(R Z1207 u32 32)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5068 u86 86),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z2907 u128 128),(R (R (R Z5482 u45 45) u91 91) u109 109),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4030 u78 78),(R (R Z6877 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1497 u95 95),(R Z4777 u78 78),(R (R Z7596 u64 64) u128 128),(R Z1497 u95 95)⟩,⟨(R Z2290 u106 106),(R (R (R Z5171 u45 45) u86 86) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3050 u91 91),(R (R Z5685 u45 45) u109 109),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4246,(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R Z676 u16 16) u46 46)⟩,⟨Z1813,(R Z4871 u78 78),(R (R Z7747 u64 64) u128 128),Z1813⟩,⟨Z2611,(R Z5276 u106 106),Z2611,Z2611⟩,⟨Z3357,(R (R Z5818 u45 45) u109 109),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z6469,(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z4509,(R (R Z7237 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨Z2014,Z4972,Z2014,Z2014⟩,⟨(R u53 Z2760 53),(R (R (R Z5393 u45 45) u90 90) u109 109),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,Z3841,(R (R Z6747 u64 64) u128 128),Z249⟩,⟨Z1291,Z4689,(R (R Z7511 u64 64) u128 128),Z1291⟩,⟨(R Z2210 u47 47),(R (R Z5086 u86 86) u90 90),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2930 121),Z5523,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4097,Z6927,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1564,(R (R Z4802 u78 78) u91 91),Z7635,Z1564⟩,⟨Z2437,(R Z5199 u90 90),Z2437,Z2437⟩,⟨(R Z3101 u128 128),Z5722,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z744,(R (R (R Z4284 u45 45) u90 90) u109 109),Z7093,Z744⟩,⟨(R u68 Z1848 68),(R Z4889 u78 78),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u68 Z1848 68)⟩,⟨Z2666,Z5301,Z2666,Z2666⟩,⟨Z3420,(R (R Z5834 u45 45) u109 109),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R Z6581 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R (R (R Z4559 u45 45) u106 106) u109 109),(R (R Z7277 u64 64) u128 128),Z1098⟩,⟨Z2044,(R Z5017 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2817 53),(R Z5412 u90 90),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z316,Z3878,(R (R Z6805 u64 64) u128 128),Z316⟩,⟨Z1347,(R (R Z4733 u78 78) u86 86),(R (R Z7535 u46 46) u95 95),Z1347⟩,⟨Z2233,(R Z5114 u86 86),Z2233,Z2233⟩,⟨Z2946,Z5552,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4157 u45 45) u86 86) u109 109),Z6976,(R u4 Z555 4)⟩,⟨Z1659,(R Z4822 u78 78),(R (R Z7677 u64 64) u128 128),Z1659⟩,⟨Z2481,(R Z5217 u91 91),Z2481,Z2481⟩,⟨Z3201,(R (R (R Z5765 u45 45) u106 106) u109 109),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z849 65),(R Z4322 u91 91),Z7120,(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),(R (R Z4906 u86 86) u91 91),(R (R Z7807 u64 64) u128 128),(R u117 Z1913 117)⟩,⟨Z2699,(R (R Z5325 u90 90) u91 91),Z2699,Z2699⟩,⟨Z3493,Z5871,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,(R Z6673 u46 46),(R u68 Z160 68)⟩,⟨Z1156,Z4596,(R (R Z7342 u64 64) u128 128),Z1156⟩,⟨Z2071,Z5043,Z2071,Z2071⟩,⟨Z2857,(R Z5449 u91 91),Z2857,Z2857⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R (R Z3986 u78 78) u90 90),(R (R Z6838 u64 64) u128 128),(R u80 (R u68 Z365 68) 80)⟩,⟨(R Z1420 u32 32),(R (R (R Z4752 u78 78) u86 86) u90 90),(R Z7569 u95 95),(R Z1420 u32 32)⟩,⟨Z2255,(R (R Z5153 u86 86) u106 106),Z2255,Z2255⟩,⟨(R u57 Z3000 57),Z5583,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z605,(R Z4194 u91 91),(R Z7007 u95 95),Z605⟩,⟨(R Z1762 u106 106),(R Z4855 u78 78),(R (R Z7722 u64 64) u128 128),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5251,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z5789 u45 45) u109 109),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z935,(R Z4354 u91 91),Z7147,Z935⟩,⟨Z1957,Z4934,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1957⟩,⟨(R u53 Z2721 53),(R Z5357 u90 90),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3550,Z6130,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,Z6358,(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z4418,Z7202,(R u68 Z999 68)⟩,⟨Z2000,(R (R (R Z4958 u45 45) u91 91) u109 109),Z2000,Z2000⟩,⟨(R u117 Z2748 117),(R (R Z5380 u90 90) u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,Z6725,(R u65 Z206 65)⟩,⟨(R u96 Z1217 96),(R (R Z4648 u45 45) u109 109),(R Z7395 u47 47),(R u96 Z1217 96)⟩,⟨Z2151,(R Z5072 u86 86),Z2151,Z2151⟩,⟨(R Z2911 u128 128),(R (R (R Z5486 u45 45) u91 91) u109 109),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4044 u78 78),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1505,(R (R (R Z4784 u78 78) u90 90) u91 91),(R Z7603 u95 95),Z1505⟩,⟨(R Z2294 u106 106),(R Z5183 u86 86),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3074 u64 64),Z5697,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z716,Z4252,Z7057,Z716⟩,⟨Z1817,(R Z4875 u78 78),(R Z7756 u47 47),Z1817⟩,⟨Z2635,(R (R Z5285 u45 45) u109 109),Z2635,Z2635⟩,⟨Z3376,(R (R Z5822 u45 45) u109 109),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R (R Z6492 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z4520,(R Z7244 u46 46),(R u117 Z1062 117)⟩,⟨Z2023,Z4978,Z2023,Z2023⟩,⟨(R u117 Z2780 117),(R Z5397 u90 90),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3860,(R Z6761 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨Z1299,Z4698,Z7517,Z1299⟩,⟨(R Z2215 u47 47),(R (R Z5093 u86 86) u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2934 121),Z5531,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z515,Z4120,Z6949,Z515⟩,⟨Z1568,(R (R Z4807 u78 78) u91 91),(R (R Z7642 u64 64) u128 128),Z1568⟩,⟨Z2447,(R Z5203 u90 90),Z2447,Z2447⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z5727 u45 45) u109 109),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4291 u90 90),Z7099,(R u96 (R u80 Z790 80) 96)⟩,⟨(R u68 Z1857 68),(R Z4894 u78 78),(R (R Z7788 u47 47) u95 95),(R u68 Z1857 68)⟩,⟨Z2671,Z5306,Z2671,Z2671⟩,⟨Z3427,Z5838,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R (R Z6628 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z4566 u106 106),(R (R Z7286 u64 64) u128 128),Z1129⟩,⟨Z2056,(R (R Z5021 u45 45) u109 109),Z2056,Z2056⟩,⟨(R u53 Z2821 53),(R Z5417 u90 90),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z329,Z3882,(R (R Z6817 u64 64) u128 128),Z329⟩,⟨Z1355,(R Z4737 u78 78),(R Z7542 u46 46),Z1355⟩,⟨Z2237,(R Z5131 u86 86),Z2237,Z2237⟩,⟨(R u57 Z2950 57),(R (R Z5560 u45 45) u109 109),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4166 u86 86),(R (R Z6981 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),(R (R (R Z4841 u45 45) u78 78) u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z1692 65)⟩,⟨(R u80 Z2487 80),(R Z5221 u91 91),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨(R Z3206 u128 128),(R Z5770 u106 106),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z875,(R (R Z4330 u91 91) u106 106),(R Z7128 u95 95),Z875⟩,⟨Z1937,(R (R (R Z4913 u45 45) u86 86) u109 109),(R (R (R Z7816 u47 47) u64 64) u128 128),Z1937⟩,⟨Z2704,(R Z5331 u90 90),Z2704,Z2704⟩,⟨Z3505,(R Z6014 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R Z6679 u47 47),(R u68 Z164 68)⟩,⟨Z1167,Z4611,(R Z7358 u46 46),Z1167⟩,⟨Z2077,Z5048,Z2077,Z2077⟩,⟨(R Z2880 u64 64),(R (R (R Z5456 u45 45) u91 91) u109 109),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3996 u78 78),(R (R Z6847 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1447,(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R Z7577 u64 64) u128 128),Z1447⟩,⟨Z2264,(R (R (R Z5157 u45 45) u86 86) u109 109),Z2264,Z2264⟩,⟨(R u57 Z3010 57),Z5657,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z639,Z4217,Z7014,Z639⟩,⟨Z1782,(R (R Z4859 u78 78) u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),Z1782⟩,⟨Z2581,Z5261,Z2581,Z2581⟩,⟨Z3317,(R (R Z5793 u45 45) u109 109),Z3317,Z3317⟩⟩,⟨⟨(R Z964 u91 91),(R Z4368 u91 91),(R (R Z7151 u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1963,(R Z4938 u90 90),(R Z7844 u46 46),Z1963⟩,⟨(R u53 Z2726 53),(R Z5361 u90 90),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3568,(R (R Z6165 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z6377,(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z4474 u106 106),Z7217,(R u68 Z1008 68)⟩,⟨Z2004,(R Z4963 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2752 117),(R Z5385 u90 90),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,Z6734,(R u65 Z213 65)⟩,⟨Z1235,Z4668,Z7491,Z1235⟩,⟨(R Z2159 u46 46),(R (R Z5077 u86 86) u90 90),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2918 57),(R Z5490 u91 91),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z447,(R Z4064 u91 91),Z6896,Z447⟩,⟨Z1509,(R (R (R Z4789 u78 78) u90 90) u106 106),(R (R Z7617 u64 64) u128 128),Z1509⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5188 u86 86),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3087,(R (R (R Z5709 u45 45) u106 106) u109 109),Z3087,Z3087⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4266 u90 90),(R (R Z7067 u64 64) u128 128),(R (R Z729 u16 16) u47 47)⟩,⟨(R u4 Z1827 4),(R (R (R Z4879 u45 45) u78 78) u109 109),(R (R Z7762 u64 64) u128 128),(R u4 Z1827 4)⟩,⟨Z2648,(R (R Z5289 u45 45) u109 109),Z2648,Z2648⟩,⟨Z3384,(R (R Z5826 u45 45) u109 109),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,(R Z6524 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4529,(R Z7254 u47 47),(R u117 Z1069 117)⟩,⟨Z2027,(R (R Z5004 u45 45) u109 109),Z2027,Z2027⟩,⟨(R u117 Z2785 117),(R Z5404 u90 90),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,Z3864,(R Z6775 u46 46),Z281⟩,⟨Z1308,Z4708,(R Z7522 u95 95),Z1308⟩,⟨Z2220,(R Z5103 u86 86),Z2220,Z2220⟩,⟨(R u121 Z2938 121),Z5536,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4129 u86 86) u91 91),Z6957,(R Z540 u91 91)⟩,⟨Z1572,(R (R Z4811 u78 78) u91 91),Z7650,Z1572⟩,⟨(R Z2451 u109 109),(R Z5208 u91 91),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z5744,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4298 u90 90),Z7108,(R u96 (R u80 Z803 80) 96)⟩,⟨(R u68 Z1863 68),(R Z4898 u78 78),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u68 Z1863 68)⟩,⟨Z2690,(R (R Z5313 u90 90) u91 91),Z2690,Z2690⟩,⟨Z3446,Z5855,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,(R (R Z6652 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1135,(R Z4578 u106 106),(R (R Z7292 u64 64) u128 128),Z1135⟩,⟨Z2060,(R (R Z5030 u45 45) u109 109),Z2060,Z2060⟩,⟨(R u117 Z2835 117),(R Z5425 u91 91),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z334,Z3886,Z6824,Z334⟩,⟨Z1367,(R Z4742 u78 78),(R Z7557 u46 46),Z1367⟩,⟨Z2241,(R Z5139 u86 86),Z2241,Z2241⟩,⟨(R u57 Z2954 57),(R (R Z5564 u45 45) u109 109),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4178 u86 86),(R (R Z6991 u64 64) u128 128),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1712,(R Z4847 u78 78),Z7689,Z1712⟩,⟨(R u80 Z2495 80),Z5228,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3211,(R Z5776 u106 106),Z3211,Z3211⟩⟩,⟨⟨Z889,(R (R (R Z4338 u45 45) u91 91) u109 109),(R (R Z7136 u64 64) u128 128),Z889⟩,⟨Z1947,(R Z4921 u90 90),(R Z7823 u46 46),Z1947⟩,⟨Z2709,(R Z5336 u90 90),Z2709,Z2709⟩,⟨Z3531,Z6077,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R Z6694 u46 46),(R u68 Z168 68)⟩,⟨Z1178,(R (R Z4626 u45 45) u109 109),(R (R Z7366 u46 46) u95 95),Z1178⟩,⟨Z2081,Z5055,Z2081,Z2081⟩,⟨Z2891,(R (R Z5472 u91 91) u106 106),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4010 u78 78) u106 106),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u68 Z379 68)⟩,⟨Z1470,(R (R Z4763 u78 78) u86 86),Z7582,Z1470⟩,⟨Z2273,(R Z5163 u86 86),Z2273,Z2273⟩,⟨(R u57 Z3014 57),(R (R (R Z5664 u45 45) u106 106) u109 109),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4224 u45 45) u109 109),Z7020,(R (R Z649 u78 78) u109 109)⟩,⟨Z1790,(R (R Z4863 u78 78) u106 106),(R Z7736 u95 95),Z1790⟩,⟨Z2599,(R Z5268 u106 106),Z2599,Z2599⟩,⟨Z3331,Z5798,Z3331,Z3331⟩⟩,⟨⟨(R Z969 u91 91),Z4386,(R (R Z7162 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1968,(R Z4943 u90 90),(R (R Z7849 u46 46) u47 47),Z1968⟩,⟨(R u53 Z2735 53),(R Z5366 u90 90),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3575,(R Z6218 u46 46),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,Z6266,(R u1 Z5 1)⟩,⟨(R u4 Z980 4),Z4394,(R (R Z7167 u46 46) u47 47),(R u4 Z980 4)⟩,⟨Z1973,(R Z4950 u90 90),Z1973,Z1973⟩,⟨(R u117 Z2740 117),(R Z5371 u90 90),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3797,(R (R (R Z6708 u47 47) u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1185,(R (R Z4634 u45 45) u109 109),(R (R Z7382 u64 64) u128 128),Z1185⟩,⟨(R u57 Z2093 57),(R (R Z5063 u86 86) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2901,(R Z5477 u91 91),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z402 1),(R Z4022 u78 78),(R (R Z6868 u64 64) u128 128),(R u1 Z402 1)⟩,⟨Z1481,(R (R Z4768 u78 78) u90 90),(R Z7588 u95 95),Z1481⟩,⟨Z2285,(R (R (R Z5168 u45 45) u86 86) u109 109),Z2285,Z2285⟩,⟨(R u121 Z3036 121),(R (R Z5681 u45 45) u109 109),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,Z4237,(R (R Z7030 u64 64) u128 128),Z669⟩,⟨Z1802,(R (R (R Z4868 u45 45) u78 78) u109 109),(R Z7744 u46 46),Z1802⟩,⟨Z2608,(R Z5273 u106 106),Z2608,Z2608⟩,⟨Z3352,Z5814,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z6445 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z4494,(R (R Z7226 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z2010,(R Z4969 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2757 53),(R (R (R Z5390 u45 45) u90 90) u109 109),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,Z3837,Z6742,Z228⟩,⟨(R u121 Z1279 121),Z4682,(R Z7508 u46 46),(R u121 Z1279 121)⟩,⟨Z2191,(R (R Z5082 u86 86) u90 90),Z2191,Z2191⟩,⟨(R u57 Z2927 57),(R Z5507 u91 91),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,(R (R Z4089 u45 45) u109 109),Z6903,Z464⟩,⟨Z1520,(R (R Z4795 u78 78) u90 90),(R (R (R Z7631 u47 47) u64 64) u128 128),Z1520⟩,⟨Z2433,(R Z5196 u90 90),Z2433,Z2433⟩,⟨Z3098,Z5719,Z3098,Z3098⟩⟩,⟨⟨(R u80 Z736 80),(R Z4278 u90 90),Z7090,(R u80 Z736 80)⟩,⟨(R u4 Z1836 4),(R Z4884 u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z1836 4)⟩,⟨Z2661,Z5294,Z2661,Z2661⟩,⟨Z3413,(R (R Z5831 u45 45) u109 109),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R (R Z6566 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R Z4554 u106 106),(R (R (R Z7264 u64 64) u95 95) u128 128),Z1090⟩,⟨Z2033,(R (R (R Z5013 u45 45) u106 106) u109 109),Z2033,Z2033⟩,⟨(R u53 Z2808 53),(R Z5409 u90 90),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z307,Z3875,Z6796,Z307⟩,⟨Z1343,Z4726,(R (R Z7530 u64 64) u128 128),Z1343⟩,⟨Z2226,(R Z5111 u86 86),Z2226,Z2226⟩,⟨(R u121 Z2943 121),(R Z5547 u106 106),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R Z4143 u86 86),(R Z6968 u47 47),Z546⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z4817 u78 78),(R (R Z7666 u64 64) u128 128),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R (R Z5214 u45 45) u91 91) u109 109),(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R (R Z2476 u16 16) u46 46) u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z5762 u45 45) u106 106) u109 109),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4310 u90 90),(R (R Z7117 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z4903 u78 78),Z7803,(R u117 Z1903 117)⟩,⟨Z2695,(R (R Z5320 u90 90) u91 91),Z2695,Z2695⟩,⟨Z3462,Z5865,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,(R (R Z6670 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1151,(R (R Z4589 u45 45) u109 109),(R (R Z7331 u64 64) u128 128),Z1151⟩,⟨Z2067,(R (R Z5035 u45 45) u109 109),Z2067,Z2067⟩,⟨(R u117 Z2846 117),(R Z5445 u91 91),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3978 u78 78) u86 86),Z6831,(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),(R Z4749 u78 78),(R (R Z7566 u64 64) u128 128),(R Z1415 u32 32)⟩,⟨Z2248,(R (R (R (R Z5149 u45 45) u86 86) u106 106) u109 109),Z2248,Z2248⟩,⟨(R u121 Z2977 121),Z5573,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4188 u86 86),(R Z7004 u95 95),(R u68 Z592 68)⟩,⟨Z1750,(R Z4852 u78 78),(R (R Z7701 u46 46) u95 95),Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5234,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3237 u47 47),(R Z5781 u106 106),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4350 u91 91),(R (R Z7142 u47 47) u95 95),(R (R Z915 u86 86) u90 90)⟩,⟨Z1952,Z4928,Z7835,Z1952⟩,⟨Z2716,(R Z5354 u90 90),Z2716,Z2716⟩,⟨Z3542,Z6101,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z6282 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z4406,(R (R Z7172 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1977,(R Z4955 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2744 117),(R (R Z5375 u90 90) u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3805,Z6714,(R u1 Z180 1)⟩,⟨(R Z1208 u32 32),(R (R Z4642 u45 45) u109 109),(R (R Z7391 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨Z2138,(R Z5069 u86 86),Z2138,Z2138⟩,⟨Z2908,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R Z4034 u78 78),(R (R Z6878 u46 46) u47 47),(R u65 Z422 65)⟩,⟨Z1498,(R Z4779 u78 78),(R Z7597 u95 95),Z1498⟩,⟨(R Z2291 u106 106),(R Z5172 u86 86),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R (R Z5686 u45 45) u109 109),Z3052,Z3052⟩⟩,⟨⟨(R Z677 u46 46),Z4248,(R (R Z7036 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1814,(R Z4872 u78 78),(R Z7751 u47 47),Z1814⟩,⟨Z2613,(R (R Z5277 u45 45) u109 109),Z2613,Z2613⟩,⟨Z3359,(R (R Z5819 u45 45) u109 109),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z6471,(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z4510,Z7238,(R u53 Z1038 53)⟩,⟨Z2018,Z4975,Z2018,Z2018⟩,⟨(R u53 Z2761 53),(R (R (R Z5394 u45 45) u90 90) u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,Z3854,Z6748,Z250⟩,⟨Z1293,Z4690,Z7512,Z1293⟩,⟨(R Z2212 u47 47),(R (R Z5087 u86 86) u90 90),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2931 121),(R (R Z5524 u45 45) u109 109),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4105,(R Z6928 u46 46),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1565,(R (R (R Z4803 u78 78) u91 91) u106 106),(R Z7639 u46 46),Z1565⟩,⟨Z2444,(R (R (R Z5200 u45 45) u90 90) u109 109),Z2444,Z2444⟩,⟨(R Z3103 u128 128),Z5723,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z746,(R Z4288 u90 90),(R (R Z7094 u64 64) u128 128),Z746⟩,⟨(R u68 Z1851 68),(R Z4890 u78 78),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z1851 68)⟩,⟨Z2667,Z5302,Z2667,Z2667⟩,⟨Z3422,(R (R Z5835 u45 45) u109 109),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R (R (R Z6598 u64 64) u95 95) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,(R Z4562 u106 106),(R Z7279 u46 46),Z1099⟩,⟨Z2047,(R Z5018 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2818 53),(R Z5413 u90 90),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z317,Z3879,Z6808,Z317⟩,⟨Z1349,(R Z4734 u78 78),(R (R Z7536 u47 47) u95 95),Z1349⟩,⟨Z2234,(R Z5127 u86 86),Z2234,Z2234⟩,⟨(R u57 Z2947 57),Z5555,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z6978 u46 46),(R u4 Z560 4)⟩,⟨(R u1 Z1663 1),(R Z4823 u78 78),(R Z7678 u46 46),(R u1 Z1663 1)⟩,⟨Z2482,(R Z5218 u91 91),Z2482,Z2482⟩,⟨Z3203,(R (R (R Z5766 u45 45) u106 106) u109 109),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z851 65),(R Z4325 u91 91),(R Z7124 u46 46),(R u65 Z851 65)⟩,⟨Z1924,(R Z4907 u86 86),Z7810,Z1924⟩,⟨Z2700,(R (R Z5326 u90 90) u91 91),Z2700,Z2700⟩,⟨Z3495,Z5872,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,(R Z6674 u46 46),(R u68 Z161 68)⟩,⟨Z1158,Z4597,Z7343,Z1158⟩,⟨Z2072,Z5044,Z2072,Z2072⟩,⟨Z2859,(R Z5450 u91 91),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3988 u78 78) u90 90),(R Z6839 u95 95),(R u68 Z366 68)⟩,⟨(R u96 Z1438 96),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z7574 u46 46),(R u96 Z1438 96)⟩,⟨Z2256,(R (R Z5154 u86 86) u106 106),Z2256,Z2256⟩,⟨(R u57 Z3001 57),Z5585,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z607,(R Z4196 u91 91),(R (R (R Z7008 u64 64) u95 95) u128 128),Z607⟩,⟨(R Z1763 u106 106),(R Z4856 u78 78),(R Z7723 u46 46),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5257,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z5790 u45 45) u109 109),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z938,(R Z4358 u91 91),(R Z7148 u46 46),Z938⟩,⟨Z1959,Z4935,(R (R (R Z7841 u47 47) u64 64) u128 128),Z1959⟩,⟨(R u53 Z2722 53),(R Z5358 u90 90),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3563,(R Z6134 u95 95),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z6362,(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z4420,Z7205,(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),(R Z4959 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2749 117),(R (R Z5381 u90 90) u106 106),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,Z6726,(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),Z4656,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u96 Z1226 96)⟩,⟨Z2156,(R (R (R Z5073 u86 86) u90 90) u91 91),Z2156,Z2156⟩,⟨(R u57 Z2914 57),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4046 u78 78),(R (R Z6883 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1506,(R (R Z4785 u78 78) u90 90),(R (R (R Z7604 u64 64) u95 95) u128 128),Z1506⟩,⟨Z2388,(R Z5184 u86 86),Z2388,Z2388⟩,⟨(R Z3075 u64 64),Z5699,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z717,(R (R Z4254 u90 90) u91 91),(R Z7059 u95 95),Z717⟩,⟨Z1818,(R (R (R Z4876 u45 45) u78 78) u109 109),(R (R Z7758 u64 64) u128 128),Z1818⟩,⟨Z2639,(R (R Z5286 u45 45) u109 109),Z2639,Z2639⟩,⟨Z3378,(R (R Z5823 u45 45) u109 109),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z6494,(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z4521 u45 45) u109 109),(R (R Z7247 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z2024,(R (R Z4994 u45 45) u109 109),Z2024,Z2024⟩,⟨(R u117 Z2781 117),(R Z5399 u90 90),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3861,(R (R Z6763 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1300,Z4702,(R Z7518 u46 46),Z1300⟩,⟨Z2216,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2935 121),Z5533,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z517,(R Z4122 u86 86),Z6952,Z517⟩,⟨Z1569,(R (R Z4808 u78 78) u91 91),(R Z7643 u95 95),Z1569⟩,⟨(R Z2448 u109 109),(R Z5204 u90 90),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z5728 u45 45) u109 109),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R Z4294 u90 90),Z7100,(R u96 (R u80 Z792 80) 96)⟩,⟨(R u68 Z1859 68),(R Z4895 u78 78),(R Z7789 u95 95),(R u68 Z1859 68)⟩,⟨Z2675,Z5309,Z2675,Z2675⟩,⟨Z3428,Z5839,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R Z6638 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R Z4567 u106 106),(R (R Z7287 u46 46) u47 47),Z1130⟩,⟨Z2057,Z5025,Z2057,Z2057⟩,⟨(R u53 Z2822 53),(R Z5419 u91 91),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z330,Z3883,Z6818,Z330⟩,⟨Z1358,(R Z4739 u78 78),(R (R Z7545 u64 64) u128 128),Z1358⟩,⟨Z2238,(R Z5133 u86 86),Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R (R Z5561 u45 45) u109 109),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4170 u86 86),Z6985,(R u80 (R u68 Z577 68) 80)⟩,⟨(R u65 Z1694 65),(R Z4842 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z1694 65)⟩,⟨(R u80 Z2489 80),Z5224,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨(R Z3207 u128 128),(R Z5773 u106 106),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z882,(R Z4333 u91 91),Z7132,Z882⟩,⟨Z1943,(R Z4917 u86 86),(R (R Z7817 u64 64) u128 128),Z1943⟩,⟨Z2705,(R (R (R Z5332 u45 45) u90 90) u109 109),Z2705,Z2705⟩,⟨Z3527,(R Z6018 u47 47),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R (R Z6685 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1174,(R (R Z4621 u45 45) u109 109),(R Z7359 u47 47),Z1174⟩,⟨Z2078,Z5052,Z2078,Z2078⟩,⟨(R Z2881 u64 64),(R (R (R (R Z5465 u45 45) u91 91) u106 106) u109 109),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4002 u78 78),(R Z6851 u95 95),(R u68 Z373 68)⟩,⟨Z1450,(R (R Z4759 u78 78) u86 86),Z7578,Z1450⟩,⟨Z2266,(R Z5160 u86 86),Z2266,Z2266⟩,⟨(R u57 Z3011 57),Z5658,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4220,(R (R Z7015 u64 64) u128 128),(R Z646 u78 78)⟩,⟨Z1787,(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),(R (R (R Z7731 u47 47) u64 64) u128 128),Z1787⟩,⟨Z2582,Z5264,Z2582,Z2582⟩,⟨Z3319,(R (R Z5794 u45 45) u109 109),Z3319,Z3319⟩⟩,⟨⟨Z966,Z4374,(R (R Z7157 u64 64) u128 128),Z966⟩,⟨Z1965,(R Z4940 u90 90),(R (R (R Z7845 u46 46) u64 64) u128 128),Z1965⟩,⟨(R u53 Z2728 53),(R Z5362 u90 90),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3569,(R (R Z6166 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z6398 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z4478,Z7220,(R u68 Z1010 68)⟩,⟨Z2005,(R Z4964 u91 91),Z2005,Z2005⟩,⟨Z2753,(R Z5386 u90 90),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),Z3830,Z6736,(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),Z4670,(R Z7492 u95 95),(R u57 Z1239 57)⟩,⟨Z2160,(R (R (R Z5078 u86 86) u90 90) u106 106),Z2160,Z2160⟩,⟨(R u57 Z2920 57),(R Z5493 u91 91),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z453,Z4066,(R Z6897 u46 46),Z453⟩,⟨Z1510,(R (R Z4790 u78 78) u90 90),(R Z7619 u46 46),Z1510⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5189 u86 86),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3088,(R Z5713 u106 106),Z3088,Z3088⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4269 u90 90),Z7082,(R (R Z730 u16 16) u47 47)⟩,⟨(R u4 Z1828 4),(R (R (R Z4880 u45 45) u78 78) u109 109),(R (R Z7763 u46 46) u47 47),(R u4 Z1828 4)⟩,⟨Z2649,(R (R Z5290 u45 45) u109 109),Z2649,Z2649⟩,⟨Z3385,(R (R Z5827 u45 45) u109 109),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,(R (R Z6529 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),Z4537,(R (R Z7256 u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z2028,Z5008,Z2028,Z2028⟩,⟨(R u117 Z2787 117),(R Z5405 u90 90),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z301,Z3866,Z6777,Z301⟩,⟨Z1310,Z4714,Z7523,Z1310⟩,⟨Z2221,(R Z5104 u86 86),Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z5538,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z541,(R (R Z4130 u86 86) u91 91),(R (R Z6958 u64 64) u128 128),Z541⟩,⟨Z1573,(R (R Z4812 u78 78) u91 91),(R (R Z7651 u64 64) u128 128),Z1573⟩,⟨Z2452,(R Z5210 u91 91),Z2452,Z2452⟩,⟨(R u121 (R u117 Z3149 117) 121),Z5746,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4302 u90 90),Z7112,(R u96 (R u80 Z804 80) 96)⟩,⟨(R u68 Z1864 68),(R Z4899 u78 78),(R (R Z7794 u47 47) u95 95),(R u68 Z1864 68)⟩,⟨Z2691,(R (R Z5315 u90 90) u91 91),Z2691,Z2691⟩,⟨Z3451,Z5856,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3758,(R Z6657 u46 46),(R u4 Z151 4)⟩,⟨Z1137,(R Z4579 u106 106),Z7307,Z1137⟩,⟨Z2061,(R (R Z5031 u45 45) u109 109),Z2061,Z2061⟩,⟨(R u117 Z2836 117),(R Z5428 u91 91),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3934 u106 106),(R Z6825 u46 46),(R u4 Z335 4)⟩,⟨Z1394,(R (R (R Z4743 u45 45) u78 78) u109 109),(R (R Z7560 u64 64) u128 128),Z1394⟩,⟨Z2242,(R (R (R Z5140 u45 45) u86 86) u109 109),Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R (R Z5565 u45 45) u109 109),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4182 u86 86),(R Z6992 u95 95),(R u68 Z586 68)⟩,⟨Z1729,(R Z4848 u78 78),Z7692,Z1729⟩,⟨(R u80 Z2498 80),Z5229,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z5777 u106 106),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z890,(R (R (R Z4340 u45 45) u91 91) u109 109),(R Z7138 u95 95),Z890⟩,⟨(R Z1948 u46 46),(R Z4922 u91 91),(R (R Z7826 u64 64) u128 128),(R Z1948 u46 46)⟩,⟨Z2710,(R Z5337 u90 90),Z2710,Z2710⟩,⟨Z3534,(R Z6086 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,(R (R (R Z6697 u46 46) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1179 u95 95),(R (R Z4628 u45 45) u109 109),(R (R Z7367 u47 47) u95 95),(R Z1179 u95 95)⟩,⟨Z2082,(R (R Z5057 u86 86) u90 90),Z2082,Z2082⟩,⟨Z2892,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2892,Z2892⟩⟩,⟨⟨Z387,(R Z4014 u78 78),Z6857,Z387⟩,⟨Z1471,(R (R Z4764 u78 78) u86 86),Z7583,Z1471⟩,⟨Z2274,(R Z5164 u86 86),Z2274,Z2274⟩,⟨(R u57 Z3015 57),(R Z5670 u106 106),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4228,(R (R Z7021 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1794,(R (R Z4864 u78 78) u106 106),(R (R Z7737 u46 46) u95 95),Z1794⟩,⟨Z2602,(R (R (R Z5269 u45 45) u106 106) u109 109),Z2602,Z2602⟩,⟨Z3333,Z5803,Z3333,Z3333⟩⟩,⟨⟨Z970,(R (R Z4389 u45 45) u109 109),(R Z7163 u46 46),Z970⟩,⟨Z1969,(R (R (R Z4944 u45 45) u90 90) u109 109),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z1969⟩,⟨(R u53 Z2736 53),(R Z5367 u90 90),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3577,(R Z6222 u47 47),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,Z6270,(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4398,(R Z7168 u46 46),(R u4 Z982 4)⟩,⟨Z1974,(R Z4951 u90 90),Z1974,Z1974⟩,⟨(R u117 Z2741 117),(R Z5372 u90 90),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3799,(R (R Z6710 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1186,(R (R Z4637 u45 45) u109 109),(R Z7384 u46 46),Z1186⟩,⟨(R u121 Z2123 121),(R (R (R Z5065 u45 45) u86 86) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,(R Z5478 u91 91),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),(R Z4024 u78 78),(R Z6870 u46 46),(R u65 Z415 65)⟩,⟨(R Z1495 u95 95),(R (R Z4769 u78 78) u91 91),Z7589,(R Z1495 u95 95)⟩,⟨Z2287,(R (R (R Z5169 u45 45) u86 86) u109 109),Z2287,Z2287⟩,⟨(R u121 Z3037 121),(R (R Z5683 u45 45) u109 109),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4238,(R (R Z7031 u46 46) u47 47),(R (R Z674 u16 16) u46 46)⟩,⟨Z1803,(R Z4869 u78 78),(R Z7745 u47 47),Z1803⟩,⟨Z2609,(R Z5274 u106 106),Z2609,Z2609⟩,⟨Z3353,Z5815,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z6446 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1018,Z4498,Z7228,Z1018⟩,⟨Z2011,Z4970,Z2011,Z2011⟩,⟨(R u53 Z2758 53),(R (R (R Z5391 u45 45) u90 90) u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z236,Z3839,(R Z6744 u46 46),Z236⟩,⟨(R u121 Z1280 121),Z4683,(R Z7509 u47 47),(R u121 Z1280 121)⟩,⟨Z2198,(R (R Z5084 u86 86) u90 90),Z2198,Z2198⟩,⟨(R u57 Z2928 57),(R Z5508 u91 91),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4090 u45 45) u109 109),Z6912,(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1530 96),(R (R Z4798 u78 78) u90 90),(R (R Z7632 u64 64) u128 128),(R u96 Z1530 96)⟩,⟨Z2434,(R Z5197 u90 90),Z2434,Z2434⟩,⟨(R Z3099 u128 128),Z5720,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 Z738 80),(R (R (R Z4281 u45 45) u90 90) u109 109),(R Z7091 u46 46),(R u80 Z738 80)⟩,⟨(R u4 Z1837 4),(R Z4885 u78 78),(R (R Z7768 u64 64) u128 128),(R u4 Z1837 4)⟩,⟨Z2663,Z5297,Z2663,Z2663⟩,⟨Z3417,(R (R Z5832 u45 45) u109 109),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3713,(R (R Z6567 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1092,(R (R (R Z4557 u45 45) u106 106) u109 109),(R (R Z7271 u64 64) u128 128),Z1092⟩,⟨Z2038,(R Z5014 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2809 53),(R Z5410 u90 90),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z310,Z3876,Z6800,Z310⟩,⟨Z1344,Z4730,(R Z7533 u95 95),Z1344⟩,⟨Z2230,(R Z5112 u86 86),Z2230,Z2230⟩,⟨(R u121 Z2944 121),(R Z5550 u106 106),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4150 u86 86) u106 106),Z6969,(R u4 Z548 4)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R (R Z4818 u45 45) u78 78) u109 109),(R (R Z7672 u64 64) u128 128),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z5215 u91 91),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z5763 u45 45) u106 106) u109 109),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4312 u90 90),Z7118,(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z4904 u86 86),(R Z7804 u46 46),(R u117 Z1907 117)⟩,⟨Z2697,(R (R Z5321 u90 90) u91 91),Z2697,Z2697⟩,⟨Z3465,Z5867,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R (R Z6671 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1153,(R (R Z4590 u45 45) u109 109),Z7338,Z1153⟩,⟨Z2068,Z5041,Z2068,Z2068⟩,⟨(R u117 Z2847 117),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3979 u78 78) u86 86),Z6833,(R u4 Z353 4)⟩,⟨Z1418,(R Z4750 u78 78),Z7567,Z1418⟩,⟨Z2253,(R (R Z5150 u86 86) u106 106),Z2253,Z2253⟩,⟨(R (R Z2998 u90 90) u106 106),Z5576,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z599,(R Z4190 u90 90),(R (R Z7005 u46 46) u95 95),Z599⟩,⟨(R Z1760 u106 106),(R Z4853 u78 78),(R (R (R Z7704 u64 64) u95 95) u128 128),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5247,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3254,(R Z5785 u106 106),Z3254,Z3254⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4352 u91 91),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨Z1954,(R (R Z4929 u45 45) u109 109),(R (R Z7836 u64 64) u128 128),Z1954⟩,⟨Z2717,(R (R (R Z5355 u45 45) u90 90) u109 109),Z2717,Z2717⟩,⟨Z3545,Z6114,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,Z6286,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z4410,Z7183,(R u4 Z989 4)⟩,⟨Z1984,(R (R Z4956 u91 91) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2745 117),(R (R Z5378 u90 90) u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3806,Z6717,(R u1 Z186 1)⟩,⟨(R u96 Z1213 96),(R (R Z4645 u45 45) u109 109),(R (R Z7392 u46 46) u47 47),(R u96 Z1213 96)⟩,⟨Z2140,(R Z5070 u86 86),Z2140,Z2140⟩,⟨(R Z2909 u128 128),(R (R (R Z5484 u45 45) u91 91) u109 109),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4038 u78 78),(R Z6879 u46 46),(R u65 Z424 65)⟩,⟨(R Z1499 u95 95),(R Z4782 u78 78),(R Z7599 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2292 u106 106),(R Z5173 u86 86),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,Z5693,Z3072,Z3072⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4249,Z7048,(R (R Z678 u16 16) u46 46)⟩,⟨Z1815,(R Z4873 u78 78),(R (R Z7753 u64 64) u128 128),Z1815⟩,⟨Z2623,Z5281,Z2623,Z2623⟩,⟨Z3373,(R (R Z5820 u45 45) u109 109),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,(R Z6484 u47 47),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R Z4513 u106 106),(R Z7239 u95 95),(R u53 Z1041 53)⟩,⟨Z2020,Z4976,Z2020,Z2020⟩,⟨(R u53 Z2762 53),(R (R (R Z5395 u45 45) u90 90) u109 109),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,Z3858,Z6754,Z251⟩,⟨Z1294,Z4692,(R Z7513 u95 95),Z1294⟩,⟨Z2213,(R (R Z5088 u86 86) u91 91),Z2213,Z2213⟩,⟨(R u121 Z2932 121),Z5525,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,Z4114,(R (R Z6931 u64 64) u128 128),Z512⟩,⟨Z1566,(R (R Z4804 u78 78) u91 91),(R Z7640 u47 47),Z1566⟩,⟨Z2445,(R Z5201 u90 90),Z2445,Z2445⟩,⟨(R Z3104 u128 128),(R (R Z5725 u45 45) u109 109),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z749,(R Z4289 u90 90),Z7097,Z749⟩,⟨(R u68 Z1853 68),(R Z4891 u78 78),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z1853 68)⟩,⟨Z2668,Z5303,Z2668,Z2668⟩,⟨Z3424,(R (R Z5836 u45 45) u109 109),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z6623,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R Z4563 u106 106),(R (R Z7282 u64 64) u128 128),Z1100⟩,⟨Z2052,(R Z5019 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2819 53),(R Z5414 u90 90),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z327,Z3880,(R Z6809 u95 95),Z327⟩,⟨Z1351,(R (R Z4735 u78 78) u90 90),(R (R (R Z7538 u64 64) u95 95) u128 128),Z1351⟩,⟨Z2235,(R Z5129 u86 86),Z2235,Z2235⟩,⟨(R u57 Z2948 57),Z5556,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4160 u45 45) u86 86) u109 109),(R Z6979 u47 47),(R u4 Z561 4)⟩,⟨(R u1 Z1668 1),(R Z4825 u78 78),(R (R Z7681 u64 64) u128 128),(R u1 Z1668 1)⟩,⟨(R u80 Z2484 80),(R Z5219 u91 91),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3204,(R (R (R Z5767 u45 45) u106 106) u109 109),Z3204,Z3204⟩⟩,⟨⟨Z864,(R Z4326 u91 91),(R Z7125 u47 47),Z864⟩,⟨Z1928,(R Z4909 u86 86),(R (R Z7812 u46 46) u47 47),Z1928⟩,⟨Z2701,(R Z5328 u90 90),Z2701,Z2701⟩,⟨Z3501,Z5966,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,(R Z6677 u47 47),(R u68 Z162 68)⟩,⟨Z1161,Z4605,(R Z7349 u46 46),Z1161⟩,⟨Z2073,Z5046,Z2073,Z2073⟩,⟨Z2875,(R Z5453 u91 91),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3990 u78 78) u91 91),(R Z6844 u46 46),(R u68 Z367 68)⟩,⟨(R u96 Z1439 96),(R (R Z4754 u78 78) u86 86),(R Z7575 u47 47),(R u96 Z1439 96)⟩,⟨Z2259,(R (R Z5155 u86 86) u106 106),Z2259,Z2259⟩,⟨(R u57 Z3002 57),Z5586,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z620,Z4206,Z7009,Z620⟩,⟨(R Z1764 u106 106),(R Z4857 u78 78),(R (R Z7726 u64 64) u128 128),(R Z1764 u106 106)⟩,⟨Z2560,Z5259,Z2560,Z2560⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z5791 u45 45) u109 109),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z950,(R Z4362 u91 91),(R Z7149 u47 47),Z950⟩,⟨Z1961,Z4936,(R (R Z7842 u64 64) u128 128),Z1961⟩,⟨(R u53 Z2724 53),(R Z5359 u90 90),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3564,(R Z6154 u46 46),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z6366 u95 95),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z4470,(R Z7212 u47 47),(R u68 Z1004 68)⟩,⟨(R Z2002 u47 47),(R Z4960 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2750 117),(R (R (R Z5382 u45 45) u90 90) u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R Z6727 u46 46),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),Z4662,(R (R Z7397 u64 64) u128 128),(R u96 Z1228 96)⟩,⟨(R Z2157 u46 46),(R (R Z5074 u86 86) u90 90),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2916 57),(R Z5488 u91 91),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4047 u78 78),(R Z6892 u95 95),(R u65 Z431 65)⟩,⟨Z1507,(R (R Z4787 u78 78) u90 90),Z7610,Z1507⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5185 u86 86),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3076,Z5701,Z3076,Z3076⟩⟩,⟨⟨Z719,(R Z4258 u90 90),(R Z7064 u46 46),Z719⟩,⟨(R u4 Z1822 4),(R (R (R Z4877 u45 45) u78 78) u109 109),(R Z7759 u46 46),(R u4 Z1822 4)⟩,⟨Z2645,(R (R Z5287 u45 45) u109 109),Z2645,Z2645⟩,⟨Z3380,(R (R Z5824 u45 45) u109 109),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,(R Z6498 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4522 u45 45) u109 109),(R Z7248 u95 95),(R u117 Z1065 117)⟩,⟨Z2025,Z4998,Z2025,Z2025⟩,⟨(R u117 Z2782 117),(R Z5401 u90 90),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3862,Z6768,(R (R Z279 u78 78) u86 86)⟩,⟨Z1302,Z4704,Z7520,Z1302⟩,⟨Z2217,(R (R Z5100 u86 86) u91 91),Z2217,Z2217⟩,⟨(R u121 Z2936 121),(R (R Z5534 u45 45) u109 109),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z518,(R (R Z4125 u86 86) u90 90),Z6953,Z518⟩,⟨Z1570,(R (R Z4809 u78 78) u91 91),(R Z7648 u46 46),Z1570⟩,⟨(R Z2449 u109 109),(R Z5206 u90 90),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z5729 u45 45) u109 109),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u80 Z793 80),(R Z4296 u90 90),(R Z7103 u46 46),(R u80 Z793 80)⟩,⟨(R u68 Z1860 68),(R Z4896 u78 78),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z1860 68)⟩,⟨Z2677,Z5311,Z2677,Z2677⟩,⟨Z3430,Z5848,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3726,(R Z6642 u47 47),(R u4 Z148 4)⟩,⟨Z1132,(R Z4570 u106 106),(R (R (R Z7289 u46 46) u64 64) u128 128),Z1132⟩,⟨Z2058,Z5026,Z2058,Z2058⟩,⟨(R u117 Z2833 117),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z332,Z3884,Z6821,Z332⟩,⟨Z1363,(R Z4740 u78 78),(R Z7554 u47 47),Z1363⟩,⟨Z2239,(R Z5134 u86 86),Z2239,Z2239⟩,⟨(R u57 Z2952 57),(R (R Z5562 u45 45) u109 109),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4172 u86 86),(R Z6989 u47 47),(R u68 Z580 68)⟩,⟨(R u65 Z1698 65),(R Z4843 u78 78),(R (R Z7687 u64 64) u128 128),(R u65 Z1698 65)⟩,⟨Z2491,(R Z5225 u106 106),Z2491,Z2491⟩,⟨(R Z3208 u128 128),(R Z5774 u106 106),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z885,(R Z4334 u91 91),(R Z7133 u46 46),Z885⟩,⟨(R Z1945 u46 46),(R Z4919 u86 86),Z7821,(R Z1945 u46 46)⟩,⟨Z2706,(R Z5333 u90 90),Z2706,Z2706⟩,⟨Z3528,(R (R Z6026 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R (R Z6686 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1176 u95 95),(R (R Z4624 u45 45) u109 109),(R (R Z7361 u64 64) u128 128),(R Z1176 u95 95)⟩,⟨Z2079,Z5053,Z2079,Z2079⟩,⟨Z2882,(R (R Z5466 u91 91) u106 106),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4008 u78 78),(R (R Z6852 u46 46) u95 95),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1455,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R Z7579 u95 95),Z1455⟩,⟨Z2267,(R Z5161 u86 86),Z2267,Z2267⟩,⟨(R u57 Z3012 57),Z5659,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4221 u45 45) u109 109),Z7017,(R (R Z647 u78 78) u109 109)⟩,⟨Z1788,(R (R Z4861 u78 78) u106 106),(R (R Z7732 u64 64) u128 128),Z1788⟩,⟨Z2585,Z5265,Z2585,Z2585⟩,⟨Z3323,(R (R Z5795 u45 45) u109 109),Z3323,Z3323⟩⟩,⟨⟨(R Z967 u91 91),(R Z4382 u106 106),(R Z7159 u46 46),(R Z967 u91 91)⟩,⟨Z1966,(R Z4941 u90 90),(R (R (R Z7847 u47 47) u64 64) u128 128),Z1966⟩,⟨(R u53 Z2729 53),(R (R Z5363 u90 90) u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3570,(R (R Z6168 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z6400 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R (R Z4481 u45 45) u109 109),Z7221,(R u68 Z1012 68)⟩,⟨Z2007,(R Z4965 u91 91),Z2007,Z2007⟩,⟨(R u53 Z2754 53),(R Z5387 u90 90),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3831,Z6737,(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),Z4672,(R (R Z7500 u64 64) u128 128),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R (R Z5079 u86 86) u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),(R Z5497 u91 91),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z459,Z4074,(R Z6898 u47 47),Z459⟩,⟨Z1517,(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),(R (R Z7622 u64 64) u128 128),Z1517⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5192 u86 86),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3092,(R Z5714 u106 106),Z3092,Z3092⟩⟩,⟨⟨(R u80 Z732 80),(R (R Z4273 u90 90) u106 106),Z7085,(R u80 Z732 80)⟩,⟨(R u4 Z1831 4),(R (R (R Z4881 u45 45) u78 78) u109 109),(R Z7764 u46 46),(R u4 Z1831 4)⟩,⟨Z2658,(R (R Z5291 u45 45) u109 109),Z2658,Z2658⟩,⟨Z3386,(R (R Z5828 u45 45) u109 109),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,(R (R Z6530 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,Z4546,(R Z7259 u95 95),Z1079⟩,⟨Z2029,Z5009,Z2029,Z2029⟩,⟨(R Z2805 u86 86),(R Z5406 u90 90),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z302,Z3868,(R (R Z6778 u64 64) u128 128),Z302⟩,⟨Z1311,Z4717,Z7526,Z1311⟩,⟨Z2222,(R (R (R Z5107 u45 45) u86 86) u109 109),Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z5539,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4134 u86 86),Z6961,(R Z543 u91 91)⟩,⟨(R Z1574 u32 32),(R Z4814 u78 78),(R (R Z7656 u46 46) u95 95),(R Z1574 u32 32)⟩,⟨(R Z2453 u109 109),(R Z5211 u91 91),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3158,(R (R (R Z5753 u45 45) u106 106) u109 109),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4303 u90 90),Z7113,(R u80 (R Z806 u78 78) 80)⟩,⟨Z1871,(R Z4900 u78 78),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z1871⟩,⟨Z2692,(R (R Z5316 u90 90) u91 91),Z2692,Z2692⟩,⟨Z3452,Z5859,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,(R Z6658 u46 46),(R u4 Z153 4)⟩,⟨Z1141,(R Z4582 u106 106),Z7310,Z1141⟩,⟨Z2064,(R (R Z5032 u45 45) u109 109),Z2064,Z2064⟩,⟨(R u117 Z2843 117),(R Z5429 u91 91),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3963,Z6827,(R u4 Z340 4)⟩,⟨Z1396,(R Z4744 u78 78),(R (R Z7561 u46 46) u47 47),Z1396⟩,⟨Z2243,(R Z5144 u86 86),Z2243,Z2243⟩,⟨(R u57 Z2956 57),Z5568,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4185 u86 86),(R Z6997 u46 46),(R u68 Z587 68)⟩,⟨Z1734,(R (R Z4849 u78 78) u106 106),(R Z7693 u46 46),Z1734⟩,⟨(R Z2501 u128 128),Z5231,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z3233 u64 64),(R Z5778 u106 106),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4344 u91 91),(R Z7139 u95 95),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1949 u46 46),Z4923,(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z1949 u46 46)⟩,⟨Z2713,(R Z5338 u90 90),Z2713,Z2713⟩,⟨Z3538,(R Z6092 u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3793,(R (R (R Z6698 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1180 u95 95),(R (R Z4629 u45 45) u109 109),(R Z7368 u95 95),(R Z1180 u95 95)⟩,⟨Z2083,(R (R Z5058 u86 86) u91 91),Z2083,Z2083⟩,⟨Z2895,(R Z5474 u91 91),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4017 u45 45) u78 78) u109 109),(R Z6859 u46 46),(R u1 Z389 1)⟩,⟨Z1472,(R (R Z4765 u78 78) u86 86),(R Z7584 u46 46),Z1472⟩,⟨Z2275,(R (R (R Z5165 u45 45) u86 86) u109 109),Z2275,Z2275⟩,⟨(R u121 Z3026 121),(R Z5671 u106 106),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z657,Z4229,(R Z7023 u46 46),Z657⟩,⟨Z1796,(R (R Z4865 u78 78) u106 106),(R (R Z7738 u47 47) u95 95),Z1796⟩,⟨Z2605,(R Z5270 u106 106),Z2605,Z2605⟩,⟨Z3337,Z5804,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4390 u45 45) u109 109),(R Z7164 u47 47),(R u4 Z973 4)⟩,⟨Z1970,(R Z4946 u90 90),(R (R (R Z7851 u46 46) u64 64) u128 128),Z1970⟩,⟨(R u117 Z2737 117),(R Z5368 u90 90),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3581,(R Z6224 u47 47),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z6274,(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4402,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1975,(R Z4952 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2742 117),(R (R Z5373 u90 90) u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z175,Z3801,(R (R Z6712 u64 64) u128 128),Z175⟩,⟨Z1198,(R (R Z4638 u45 45) u109 109),(R (R Z7387 u64 64) u128 128),Z1198⟩,⟨(R u121 Z2125 121),(R Z5066 u86 86),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),(R (R (R Z5481 u45 45) u91 91) u109 109),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4026 u78 78),(R (R Z6873 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1496 u95 95),(R (R (R Z4776 u45 45) u78 78) u109 109),(R Z7593 u46 46),(R Z1496 u95 95)⟩,⟨(R Z2289 u106 106),(R (R (R Z5170 u45 45) u86 86) u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3039 121),(R (R Z5684 u45 45) u109 109),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4242,(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z675 u16 16) u46 46)⟩,⟨Z1808,(R Z4870 u78 78),Z7746,Z1808⟩,⟨Z2610,(R Z5275 u106 106),Z2610,Z2610⟩,⟨Z3355,(R (R Z5817 u45 45) u109 109),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R (R Z6448 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z4506,(R Z7235 u47 47),(R u53 Z1027 53)⟩,⟨Z2012,(R (R Z4971 u45 45) u109 109),Z2012,Z2012⟩,⟨(R u53 Z2759 53),(R (R (R Z5392 u45 45) u90 90) u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,Z3840,Z6746,Z248⟩,⟨(R (R Z1282 u90 90) u91 91),Z4686,Z7510,(R (R Z1282 u90 90) u91 91)⟩,⟨Z2209,(R (R Z5085 u86 86) u90 90),Z2209,Z2209⟩,⟨(R u57 Z2929 57),Z5521,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4092 u45 45) u109 109),(R (R Z6916 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z4799 u78 78) u91 91),Z7633,(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2435,(R (R Z5198 u90 90) u106 106),Z2435,Z2435⟩,⟨(R Z3100 u128 128),Z5721,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 Z740 80),(R (R (R Z4282 u45 45) u90 90) u109 109),(R Z7092 u47 47),(R u80 Z740 80)⟩,⟨(R u4 Z1838 4),(R Z4887 u78 78),(R (R Z7773 u47 47) u95 95),(R u4 Z1838 4)⟩,⟨Z2665,Z5300,Z2665,Z2665⟩,⟨Z3418,(R (R Z5833 u45 45) u109 109),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3715,(R (R Z6568 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R (R Z4558 u45 45) u106 106) u109 109),(R Z7274 u46 46),Z1093⟩,⟨Z2041,(R Z5016 u106 106),Z2041,Z2041⟩,⟨(R u53 Z2810 53),(R Z5411 u90 90),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,Z3877,(R Z6802 u46 46),Z315⟩,⟨Z1346,Z4732,(R Z7534 u95 95),Z1346⟩,⟨Z2232,(R Z5113 u86 86),Z2232,Z2232⟩,⟨(R u121 Z2945 121),(R (R Z5551 u45 45) u109 109),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4155 u86 86),(R (R Z6970 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z4820 u78 78),(R Z7674 u46 46),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z5216 u91 91),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R Z3183 u46 46),(R (R (R Z5764 u45 45) u106 106) u109 109),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4314 u91 91),(R Z7119 u95 95),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),(R (R Z4905 u86 86) u90 90),Z7806,(R u117 Z1909 117)⟩,⟨Z2698,(R (R Z5322 u90 90) u91 91),Z2698,Z2698⟩,⟨Z3489,Z5868,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3775,(R (R Z6672 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1155,Z4595,(R Z7339 u46 46),Z1155⟩,⟨Z2070,Z5042,Z2070,Z2070⟩,⟨(R u117 Z2848 117),(R Z5448 u91 91),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3985 u78 78) u90 90),(R Z6835 u46 46),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R (R Z4751 u78 78) u86 86),Z7568,(R Z1419 u32 32)⟩,⟨Z2254,(R (R Z5151 u86 86) u106 106),Z2254,Z2254⟩,⟨Z2999,Z5582,Z2999,Z2999⟩⟩,⟨⟨Z602,(R Z4193 u91 91),(R (R Z7006 u47 47) u95 95),Z602⟩,⟨Z1761,(R Z4854 u78 78),(R Z7719 u46 46),Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5250 u45 45) u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3258 u128 128),(R Z5787 u106 106),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z917,(R Z4353 u91 91),Z7145,Z917⟩,⟨Z1955,Z4933,(R (R Z7837 u46 46) u47 47),Z1955⟩,⟨Z2718,(R Z5356 u90 90),Z2718,Z2718⟩,⟨Z3548,Z6126,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,Z6350,(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z4414,(R (R Z7187 u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),(R Z4957 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2747 117),(R (R Z5379 u90 90) u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3808,Z6721,(R u65 Z202 65)⟩,⟨(R u96 Z1216 96),(R (R Z4646 u45 45) u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u96 Z1216 96)⟩,⟨Z2145,(R Z5071 u86 86),Z2145,Z2145⟩,⟨(R Z2910 u128 128),(R (R (R Z5485 u45 45) u91 91) u109 109),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4042 u78 78),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1500,(R Z4783 u78 78),(R (R Z7601 u46 46) u95 95),Z1500⟩,⟨Z2293,(R Z5176 u86 86),Z2293,Z2293⟩,⟨(R Z3073 u64 64),Z5695,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z705,Z4250,(R (R Z7052 u64 64) u128 128),Z705⟩,⟨Z1816,(R Z4874 u78 78),(R Z7755 u46 46),Z1816⟩,⟨Z2634,Z5282,Z2634,Z2634⟩,⟨Z3375,(R (R Z5821 u45 45) u109 109),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R (R Z6490 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z4514 u106 106),Z7242,(R u53 Z1043 53)⟩,⟨Z2021,Z4977,Z2021,Z2021⟩,⟨(R u53 Z2763 53),(R (R (R Z5396 u45 45) u90 90) u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z258,Z3859,Z6759,Z258⟩,⟨Z1296,Z4694,Z7514,Z1296⟩,⟨(R Z2214 u47 47),(R (R Z5090 u86 86) u91 91),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2933 121),Z5528,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z514,Z4118,Z6946,Z514⟩,⟨Z1567,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z7641,Z1567⟩,⟨Z2446,(R Z5202 u90 90),Z2446,Z2446⟩,⟨Z3105,(R (R Z5726 u45 45) u109 109),Z3105,Z3105⟩⟩,⟨⟨(R Z757 u95 95),(R Z4290 u90 90),(R Z7098 u95 95),(R Z757 u95 95)⟩,⟨(R u68 Z1854 68),(R Z4893 u78 78),(R (R Z7787 u46 46) u95 95),(R u68 Z1854 68)⟩,⟨Z2670,Z5305,Z2670,Z2670⟩,⟨Z3425,(R (R Z5837 u45 45) u109 109),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R (R Z6626 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z4565 u106 106),(R Z7283 u46 46),Z1101⟩,⟨Z2053,(R Z5020 u106 106),Z2053,Z2053⟩,⟨(R u53 Z2820 53),(R Z5416 u90 90),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z328,Z3881,Z6812,Z328⟩,⟨Z1353,(R (R Z4736 u78 78) u91 91),Z7541,Z1353⟩,⟨Z2236,(R (R (R Z5130 u45 45) u86 86) u109 109),Z2236,Z2236⟩,⟨(R u57 Z2949 57),(R (R Z5559 u45 45) u109 109),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4162 u86 86),Z6980,(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R Z4838 u78 78),(R (R Z7682 u46 46) u47 47),(R u65 Z1689 65)⟩,⟨Z2485,(R Z5220 u91 91),Z2485,Z2485⟩,⟨(R Z3205 u128 128),(R Z5768 u106 106),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z869,(R (R Z4329 u91 91) u106 106),(R (R Z7127 u64 64) u128 128),Z869⟩,⟨Z1931,(R Z4912 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),Z1931⟩,⟨Z2703,(R Z5329 u90 90),Z2703,Z2703⟩,⟨Z3503,Z6010,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,(R Z6678 u47 47),(R u68 Z163 68)⟩,⟨Z1165,Z4606,(R (R Z7352 u64 64) u128 128),Z1165⟩,⟨Z2076,Z5047,Z2076,Z2076⟩,⟨Z2878,(R Z5455 u91 91),Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z3994 u78 78),(R Z6845 u47 47),(R u80 (R u68 Z371 68) 80)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z4757 u78 78) u86 86),Z7576,(R (R Z1444 u90 90) u91 91)⟩,⟨Z2261,(R (R Z5156 u86 86) u106 106),Z2261,Z2261⟩,⟨(R u57 Z3003 57),Z5654,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z637,(R Z4213 u106 106),Z7010,Z637⟩,⟨Z1765,(R Z4858 u78 78),(R (R Z7727 u46 46) u47 47),Z1765⟩,⟨Z2576,(R (R Z5260 u45 45) u109 109),Z2576,Z2576⟩,⟨(R Z3263 u95 95),(R (R Z5792 u45 45) u109 109),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z956,(R Z4366 u91 91),Z7150,Z956⟩,⟨Z1962,(R (R Z4937 u90 90) u91 91),(R (R Z7843 u46 46) u47 47),Z1962⟩,⟨(R u53 Z2725 53),(R Z5360 u90 90),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3566,(R Z6158 u47 47),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z6371,(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z4473 u106 106),(R (R Z7214 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R Z2003 u47 47),(R Z4961 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2751 117),(R Z5384 u90 90),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R (R Z6730 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R Z1231 u86 86),Z4663,Z7490,(R Z1231 u86 86)⟩,⟨(R Z2158 u46 46),(R (R Z5076 u86 86) u90 90),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),(R Z5489 u91 91),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,Z4056,Z6895,Z436⟩,⟨Z1508,(R (R Z4788 u78 78) u90 90),Z7613,Z1508⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5186 u86 86),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3086,(R Z5708 u106 106),Z3086,Z3086⟩⟩,⟨⟨Z722,(R Z4260 u90 90),Z7066,Z722⟩,⟨(R u4 Z1825 4),(R (R (R Z4878 u45 45) u78 78) u109 109),(R Z7760 u47 47),(R u4 Z1825 4)⟩,⟨Z2646,(R (R Z5288 u45 45) u109 109),Z2646,Z2646⟩,⟨Z3382,(R (R Z5825 u45 45) u109 109),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z6501,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4528,(R Z7253 u46 46),(R u117 Z1067 117)⟩,⟨Z2026,Z4999,Z2026,Z2026⟩,⟨(R u117 Z2784 117),(R Z5403 u90 90),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3863,Z6774,(R (R Z280 u78 78) u86 86)⟩,⟨Z1305,Z4706,(R (R Z7521 u64 64) u128 128),Z1305⟩,⟨Z2219,(R (R Z5101 u86 86) u91 91),Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z5535,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z532,(R (R Z4126 u86 86) u90 90),(R Z6956 u47 47),Z532⟩,⟨Z1571,(R (R Z4810 u78 78) u91 91),(R Z7649 u47 47),Z1571⟩,⟨(R Z2450 u109 109),(R Z5207 u90 90),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z5730 u45 45) u109 109),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4297 u90 90),(R (R Z7106 u64 64) u128 128),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u68 Z1862 68),(R Z4897 u78 78),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z1862 68)⟩,⟨Z2681,Z5312,Z2681,Z2681⟩,⟨Z3441,Z5849,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3729,Z6646,(R u4 Z149 4)⟩,⟨Z1134,(R Z4574 u106 106),(R (R (R Z7291 u47 47) u64 64) u128 128),Z1134⟩,⟨Z2059,(R (R Z5029 u45 45) u109 109),Z2059,Z2059⟩,⟨(R u117 Z2834 117),(R Z5424 u91 91),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z333,Z3885,Z6823,Z333⟩,⟨Z1364,(R (R Z4741 u78 78) u106 106),(R (R Z7556 u64 64) u128 128),Z1364⟩,⟨Z2240,(R Z5137 u86 86),Z2240,Z2240⟩,⟨(R u57 Z2953 57),(R (R Z5563 u45 45) u109 109),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4174 u86 86),Z6990,(R u68 Z581 68)⟩,⟨Z1706,(R Z4845 u78 78),(R Z7688 u95 95),Z1706⟩,⟨(R u80 Z2493 80),(R (R Z5227 u45 45) u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3209,(R Z5775 u106 106),Z3209,Z3209⟩⟩,⟨⟨Z887,(R (R (R Z4337 u45 45) u91 91) u109 109),(R Z7134 u47 47),Z887⟩,⟨(R Z1946 u46 46),(R Z4920 u86 86),(R (R Z7822 u64 64) u128 128),(R Z1946 u46 46)⟩,⟨Z2707,(R Z5334 u90 90),Z2707,Z2707⟩,⟨Z3530,(R (R Z6028 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R (R Z6688 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1177 u95 95),(R (R Z4625 u45 45) u109 109),(R Z7365 u95 95),(R Z1177 u95 95)⟩,⟨Z2080,Z5054,Z2080,Z2080⟩,⟨(R Z2883 u64 64),(R (R Z5471 u91 91) u106 106),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R Z4009 u78 78) u106 106),(R (R Z6853 u47 47) u95 95),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1469,(R (R Z4761 u78 78) u86 86),Z7580,Z1469⟩,⟨Z2268,(R Z5162 u86 86),Z2268,Z2268⟩,⟨(R u57 Z3013 57),Z5662,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4222 u45 45) u109 109),(R Z7018 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨Z1789,(R (R Z4862 u78 78) u106 106),(R Z7733 u95 95),Z1789⟩,⟨Z2598,Z5267,Z2598,Z2598⟩,⟨Z3325,Z5797,Z3325,Z3325⟩⟩,⟨⟨(R Z968 u91 91),(R Z4384 u106 106),(R Z7160 u47 47),(R Z968 u91 91)⟩,⟨Z1967,(R (R Z4942 u90 90) u106 106),(R (R Z7848 u64 64) u128 128),Z1967⟩,⟨(R u53 Z2732 53),(R (R (R Z5365 u45 45) u90 90) u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3574,Z6170,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z6425,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z4482 u45 45) u109 109),(R Z7223 u46 46),(R u68 Z1013 68)⟩,⟨Z2008,Z4967,Z2008,Z2008⟩,⟨(R u53 Z2755 53),(R Z5388 u90 90),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,Z6738,(R u65 Z219 65)⟩,⟨(R u57 Z1244 57),Z4674,Z7501,(R u57 Z1244 57)⟩,⟨(R Z2162 u46 46),(R (R (R (R Z5080 u45 45) u86 86) u90 90) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),(R Z5505 u91 91),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z461,(R Z4082 u106 106),Z6899,Z461⟩,⟨Z1518,(R (R Z4792 u78 78) u90 90),(R (R Z7626 u64 64) u128 128),Z1518⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5193 u90 90) u91 91),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3093,(R Z5715 u106 106),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z733 80),(R (R Z4274 u90 90) u106 106),(R Z7086 u95 95),(R u80 Z733 80)⟩,⟨(R u4 Z1833 4),(R (R (R Z4882 u45 45) u78 78) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z1833 4)⟩,⟨Z2659,Z5292,Z2659,Z2659⟩,⟨Z3390,(R (R Z5829 u45 45) u109 109),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3707,(R (R Z6532 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z4549,(R Z7260 u95 95),Z1087⟩,⟨Z2030,Z5011,Z2030,Z2030⟩,⟨Z2806,(R Z5407 u90 90),Z2806,Z2806⟩⟩,⟨⟨Z303,Z3873,Z6793,Z303⟩,⟨Z1312,Z4718,(R Z7527 u46 46),Z1312⟩,⟨Z2224,(R Z5108 u86 86),Z2224,Z2224⟩,⟨(R u121 Z2941 121),(R (R (R Z5543 u45 45) u106 106) u109 109),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4141 u86 86),Z6965,(R Z544 u91 91)⟩,⟨(R u96 Z1643 96),(R Z4815 u78 78),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u96 Z1643 96)⟩,⟨Z2454,(R (R Z5212 u91 91) u106 106),Z2454,Z2454⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z5758 u106 106),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z811,(R Z4306 u90 90),(R Z7114 u46 46),Z811⟩,⟨(R u53 Z1874 53),(R Z4901 u78 78),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u53 Z1874 53)⟩,⟨Z2693,(R (R Z5318 u90 90) u91 91),Z2693,Z2693⟩,⟨Z3454,Z5861,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,Z6666,(R u4 Z154 4)⟩,⟨Z1143,(R Z4584 u106 106),(R Z7317 u47 47),Z1143⟩,⟨Z2065,(R (R Z5033 u45 45) u109 109),Z2065,Z2065⟩,⟨(R u117 Z2844 117),(R Z5430 u91 91),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3970,(R (R Z6828 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1397,(R Z4747 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),Z1397⟩,⟨Z2245,(R Z5147 u86 86),Z2245,Z2245⟩,⟨(R u121 Z2973 121),Z5570,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z4186 u86 86),Z6999,(R u80 (R u68 Z589 68) 80)⟩,⟨Z1736,(R Z4850 u78 78),(R (R Z7696 u64 64) u128 128),Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5232,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z5779 u106 106),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4345 u91 91),(R Z7140 u95 95),(R Z913 u86 86)⟩,⟨(R Z1950 u46 46),Z4925,(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z1950 u46 46)⟩,⟨Z2714,(R Z5339 u90 90),Z2714,Z2714⟩,⟨Z3539,(R (R Z6098 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3794,(R (R (R Z6700 u46 46) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1181 u95 95),(R (R Z4630 u45 45) u109 109),(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z1181 u95 95)⟩,⟨(R u57 Z2086 57),(R Z5059 u86 86),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2897,(R Z5475 u91 91),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4018 u45 45) u78 78) u109 109),Z6861,(R u1 Z392 1)⟩,⟨Z1473,(R (R Z4766 u78 78) u86 86),Z7586,Z1473⟩,⟨Z2276,(R (R (R Z5166 u45 45) u86 86) u109 109),Z2276,Z2276⟩,⟨(R u121 Z3027 121),(R (R Z5672 u45 45) u109 109),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z658,Z4230,(R (R Z7026 u64 64) u128 128),Z658⟩,⟨Z1797,(R (R Z4866 u78 78) u106 106),(R Z7739 u95 95),Z1797⟩,⟨Z2606,(R Z5271 u106 106),Z2606,Z2606⟩,⟨Z3341,Z5807,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4391 u45 45) u109 109),Z7165,(R u4 Z976 4)⟩,⟨Z1971,(R Z4947 u90 90),(R (R (R Z7852 u47 47) u64 64) u128 128),Z1971⟩,⟨(R u117 Z2738 117),(R Z5369 u90 90),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3582,(R (R Z6229 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36099 ok36099)
