import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s21587 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9150512904345811009594) (lf 548875) (lf 548875)) (node (lf 103915460010125) (lf 792714904586289172) (lf 103915460010125) (lf 103915460010125)) (lf 1071971074416656582) (lf 16712130793)) (node (node (lf 5435957261) (lf 9371927887421373104206) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 936831192174034966) (lf 31339638464533) (lf 31339638464533)) (lf 1558312547387064394) (lf 3178773)) (node (node (lf 7969822190145161576596) (lf 990883186882166796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107757) (lf 7674674287159932289060) (lf 8389107757) (lf 8389107757)) (lf 16175145161) (lf 3391845)) (node (node (lf 99517413499043) (lf 8560027918612425900046) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028807) (lf 990910677626060856) (lf 7047028807) (lf 7047028807)) (lf 62129454063665) (lf 95669054717996))) (node (node (node (lf 1384601) (lf 138552156323916) (lf 1384601) (lf 1384601)) (node (lf 105015240155307) (lf 7969849205141493235732) (lf 105015240155307) (lf 105015240155307)) (lf 14027432137) (lf 1024123)) (node (node (lf 1543675923) (lf 792710506875322380) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 990883188224344096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 52232641437727) (lf 3260709)) (node (node (lf 4093911053) (lf 7969840193544191967244) (lf 4093911053) (lf 4093911053)) (node (lf 4228243487) (lf 990888686185218086) (lf 4228243487) (lf 4228243487)) (lf 109412288176133264657432618) (lf 3408249)) (node (node (lf 2751782949) (lf 990895281644470286) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 7969930291925018607676) (lf 1663051) (lf 1663051)) (lf 958563) (lf 98967723868206))) (node (node (node (lf 5167751181) (lf 119861129461846) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 6789122477532624715798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52232775721031) (lf 16980484285)) (node (node (lf 1237015) (lf 6051198665889813790732) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 7010609512704666730528) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 827491) (lf 3350935)) (node (node (lf 10805829783) (lf 1044956069225103372) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 6936804530807277813808) (lf 14161584323) (lf 14161584323)) (lf 8389501029) (lf 3506559)) (node (node (lf 15637749925) (lf 5903633724897170210836) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 936856480941473860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056403) (lf 102266661453876))) (node (node (node (lf 113811198713999) (lf 138555109113976) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961229026328744) (lf 7010591492808599076886) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1777753) (lf 2072825)) (node (node (lf 2214797333) (lf 8559964867118130970636) (lf 2214797333) (lf 2214797333)) (node (lf 12685107379) (lf 990900780410650656) (lf 12685107379) (lf 12685107379)) (lf 16577798311) (lf 3227993)) (node (node (lf 2617548835) (lf 675618015739559950) (lf 2617548835) (lf 2617548835)) (node (lf 125358017413317) (lf 8560172052492199690288) (lf 125358017413317) (lf 125358017413317)) (lf 7584211023) (lf 136350046027806)) (node (node (lf 33538393350181) (lf 720657310548230164) (lf 33538393350181) (lf 33538393350181)) (lf 8707800064226900869260) (lf 1135043461982748852) (lf 131953475846196)))) (node (node (node (node (lf 1597579) (lf 139650460008506) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 7969822183543728963604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1071970524325265550) (lf 136905775456441)) (node (node (lf 9731956877) (lf 136353804124246) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 1044917583902130198) (lf 103916265447603) (lf 103916265447603)) (lf 1126020867820241098) (lf 3162391)) (node (node (lf 14698143883) (lf 7674638245168773726220) (lf 14698143883) (lf 14698143883)) (node (lf 139100905971885) (lf 7674692301558441803812) (lf 139100905971885) (lf 139100905971885)) (lf 132506789388457) (lf 3457387)) (node (node (lf 125906229502117) (lf 6936768483318561112078) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 7674701321951836094524) (lf 5973352521) (lf 5973352521)) (lf 16175194321) (lf 112161729380396))) (node (node (node (lf 1006739467) (lf 119860592590926) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 990900779605344276) (lf 131403519221927) (lf 131403519221927)) (lf 16174948497) (lf 2072827)) (node (node (lf 14161191059) (lf 828759095103651888) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 7305703374689027883040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 12913288357382577635358) (lf 3260721)) (node (node (lf 1302559) (lf 7674701295563557027852) (lf 1302559) (lf 1302559)) (node (lf 105015911243935) (lf 990893084231794726) (lf 105015911243935) (lf 105015911243935)) (lf 1941675) (lf 3219847)) (node (node (lf 3288670245) (lf 855762000834707470) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 972880879913992252) (lf 13893214411) (lf 13893214411)) (lf 974931) (lf 113261375242286))) (node (node (node (lf 112159850864778) (lf 138552827412566) (lf 112159850864778) (lf 112159850864778)) (node (lf 62125695672337) (lf 7969714098252183502870) (lf 62125695672337) (lf 62125695672337)) (lf 119311441748167) (lf 69826438225983)) (node (node (lf 118208171548823) (lf 7010429357724455305228) (lf 118208171548823) (lf 118208171548823)) (node (lf 136351858458792) (lf 990895282852429856) (lf 136351858458792) (lf 136351858458792)) (lf 134706081112293) (lf 3260741)) (node (node (lf 105014166282391) (lf 7305577264003856629774) (lf 105014166282391) (lf 105014166282391)) (node (lf 945866985711370435) (lf 8560118009296671146032) (lf 945866985711370435) (lf 945866985711370435)) (lf 7315497005) (lf 95668115193886)) (node (node (lf 3154485291) (lf 7674521155976508391444) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849541) (lf 120959433162820) (lf 121509793849541) (lf 121509793849541)) (lf 2007157) (lf 117659824472116))) (node (node (node (lf 783713206245908618) (lf 117661569302606) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 434227) (lf 7010609507207108591638) (lf 434227) (lf 434227)) (lf 1549304248486395928) (lf 3416479)) (node (node (lf 5972959257) (lf 7010483400919983849484) (lf 5972959257) (lf 5972959257)) (node (lf 12550824107) (lf 8560226086891635212320) (lf 12550824107) (lf 12550824107)) (lf 135255904026822) (lf 3359067)) (node (node (lf 11476983971) (lf 6936696425724523053070) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 1044956071641022512) (lf 118211393167559) (lf 118211393167559)) (lf 7449731119) (lf 113260301500446)) (node (node (lf 90673421238059478307651596) (lf 990882087907393556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1695823) (lf 1040503) (lf 8855419039062914973748)))) (node (node (node (node (lf 106663500726410) (lf 9372062984415078187066) (lf 106663500726410) (lf 106663500726410)) (node (lf 8707709974640019669132) (lf 7010609506107596963860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12396576851988690042896) (lf 16712114361)) (node (node (lf 10805715085) (lf 139654889193596) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 7674584212968361459744) (lf 103916265447589) (lf 103916265447589)) (lf 138553297944780) (lf 3326231)) (node (node (lf 102265185779850) (lf 6936804511016068513804) (lf 102265185779850) (lf 102265185779850)) (node (lf 138551150149804) (lf 990896382632509476) (lf 138551150149804) (lf 138551150149804)) (lf 909421) (lf 3408241)) (node (node (lf 1026919682631049378) (lf 6936804512115580141582) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027399367) (lf 8560145037491505184828) (lf 14027399367) (lf 14027399367)) (lf 132507057856689) (lf 119858310889516))) (node (node (node (lf 13624254603) (lf 139651802185806) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 936830092662407188) (lf 105015105904783) (lf 105015105904783)) (lf 14698602707) (lf 1711436586065756268)) (node (node (lf 1466515) (lf 5903597691702104670220) (lf 1466515) (lf 1466515)) (node (lf 3825524759) (lf 8560081971703559094304) (lf 3825524759) (lf 3825524759)) (lf 1810641) (lf 3227961)) (node (node (lf 34636831121423) (lf 7674737324360576057356) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015844126878) (lf 990895283255083046) (lf 105015844126878) (lf 105015844126878)) (lf 2056363) (lf 3441021)) (node (node (lf 7046832169) (lf 882783598598979598) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1044938474623057980) (lf 13893198019) (lf 13893198019)) (lf 679987) (lf 125356003328046))) (node (node (node (lf 43432789811215) (lf 136354072559706) (lf 43432789811215) (lf 43432789811215)) (node (lf 11216124826914660876304) (lf 6789149499130388987926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 135804250415255) (lf 14093884496544365527102)) (node (node (lf 117657945956498) (lf 8559955859918876213260) (lf 117657945956498) (lf 117657945956498)) (node (lf 1116994424494424216) (lf 7969849211738563002400) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 128108474179749) (lf 3260743)) (node (node (lf 12819095695) (lf 666610816484802574) (lf 12819095695) (lf 12819095695)) (node (lf 1459221259950293061) (lf 7674692308155511570480) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 16980484325) (lf 102265185058846)) (node (node (lf 11611234467) (lf 6051252713483388846100) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 120959567380550) (lf 114912724033677) (lf 114912724033677)) (lf 8389566565) (lf 138550545711156))) (node (node (node (lf 927837191354310794) (lf 138552290541646) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12148170915) (lf 990895282181341206) (lf 12148170915) (lf 12148170915)) (lf 136903762043081) (lf 3211529)) (node (node (lf 12416393367) (lf 8560009903114404757516) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 1044956070567280672) (lf 4094124085) (lf 4094124085)) (lf 135255903748262) (lf 3490139)) (node (node (lf 1351717) (lf 7969714093854136991758) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 7969840217733447778360) (lf 13893165251) (lf 13893165251)) (lf 16175194287) (lf 117658348077086)) (node (node (lf 95119232770189) (lf 6936723450620822208532) (lf 95119232770189) (lf 95119232770189)) (lf 52232104501263) (lf 2089207) (lf 1523770)))) (node (node (node (node (lf 1188989886728962064) (lf 119860458373196) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 26941189316623) (lf 990895282047123476) (lf 26941189316623) (lf 26941189316623)) (lf 132505178595533) (lf 16712016057)) (node (node (lf 14027071633) (lf 9372062999808240975958) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 8560027928508030550048) (lf 134702591025317) (lf 134702591025317)) (lf 69825364451407) (lf 3211553)) (node (node (lf 119859250872458) (lf 828739303558807564) (lf 119859250872458) (lf 119859250872458)) (node (lf 8523341883) (lf 1044956070835716132) (lf 8523341883) (lf 8523341883)) (lf 909387) (lf 3359091)) (node (node (lf 11745435815) (lf 828740403070435342) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 882808887366418492) (lf 14564270277) (lf 14564270277)) (lf 16175145137) (lf 138550008840236))) (node (node (node (lf 1400971) (lf 1966192) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 1044956069761974292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698569875) (lf 14020088513050675347516)) (node (node (lf 98966248267922) (lf 6936615359831718608908) (lf 98966248267922) (lf 98966248267922)) (node (lf 1515577) (lf 7969822190140798730272) (lf 1515577) (lf 1515577)) (lf 14564335777) (lf 3440955)) (node (node (lf 52228882882575) (lf 990906276626694156) (lf 52228882882575) (lf 52228882882575)) (node (lf 139650795946142) (lf 990896382766727206) (lf 139650795946142) (lf 139650795946142)) (lf 7584194661) (lf 3383707)) (node (node (lf 12416524455) (lf 972855591146553358) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 120959030509630) (lf 14698504331) (lf 14698504331)) (lf 2007219) (lf 139649654702126))) (node (node (node (lf 9961593105863934074890) (lf 139653278580836) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 132503030849705) (lf 6936768487716607623190) (lf 132503030849705) (lf 132503030849705)) (lf 972895731106496662) (lf 1148555360443678910)) (node (node (lf 1677910037) (lf 7674521151578461880332) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751533025091626) (lf 7674728328156437577760) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1099008066820014244) (lf 3260753)) (node (node (lf 10805829785) (lf 6936651389728249266190) (lf 10805829785) (lf 10805829785)) (node (lf 112163609419970) (lf 8560136023695180660784) (lf 112163609419970) (lf 112163609419970)) (lf 16980484269) (lf 117658348077086)) (node (node (lf 12550791339) (lf 7010483405318030360596) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 1044949469739335760) (lf 130305886822541) (lf 130305886822541)) (lf 16712114357) (lf 7896134304032744914996))) (node (node (node (lf 3288473615) (lf 9298122896727891165262) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 855766398881218582) (lf 837768498751226002) (lf 837768498751226002)) (lf 1794139) (lf 3326217)) (node (node (lf 14563877013) (lf 738667311011233804) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 6936768495413189017636) (lf 8389107771) (lf 8389107771)) (lf 16175145189) (lf 3318163)) (node (node (lf 10773348923201055662114) (lf 6789140487533087719438) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1646665) (lf 990896383974686776) (lf 1646665) (lf 1646665)) (lf 17114718415) (lf 8855401012569777553438)) (node (node (lf 130304007577765) (lf 6936768486617095995412) (lf 130304007577765) (lf 130304007577765)) (lf 114912858267791) (lf 66527500640313) (lf 136351925076026))))) (node (node (node (node (node (lf 548899) (lf 9371873833230728282170) (lf 548899) (lf 548899)) (node (lf 130304812884133) (lf 8560081965106489327636) (lf 130304812884133) (lf 130304812884133)) (lf 936862535504150670) (lf 16712130777)) (node (node (lf 3288604689) (lf 9372062995410194464846) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 990910675344359446) (lf 33538661720085) (lf 33538661720085)) (lf 14832853203) (lf 3195157)) (node (node (lf 12550660243) (lf 6789194529629104635916) (lf 12550660243) (lf 12550660243)) (node (lf 103916399665325) (lf 990893084097576996) (lf 103916399665325) (lf 103916399665325)) (lf 16712016073) (lf 3424613)) (node (node (lf 125905692565667) (lf 6936723447322287325198) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 120958627856440) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510992464) (lf 98967589650476))) (node (node (node (lf 1646745) (lf 139651667968076) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 990896381558767636) (lf 97318524510351) (lf 97318524510351)) (lf 16174948557) (lf 1040507)) (node (node (lf 10134659219) (lf 138003474382860) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 6789194540624220913696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825364418591) (lf 3309861)) (node (node (lf 4093812749) (lf 990895281510252556) (lf 4093812749) (lf 4093812749)) (node (lf 8523341871) (lf 8560081975002093977638) (lf 8523341871) (lf 8523341871)) (lf 1958125) (lf 3424633)) (node (node (lf 3288670247) (lf 846754801579950094) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 990906279847919676) (lf 5302231115) (lf 5302231115)) (lf 958547) (lf 102266258800686))) (node (node (node (lf 112711552835723) (lf 125358687682646) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 6936696430122569564182) (lf 1450033) (lf 1450033)) (lf 52232775720983) (lf 16980353213)) (node (node (lf 5838725143) (lf 6493920523659648335884) (lf 5838725143) (lf 5838725143)) (node (lf 136901614280873) (lf 7231970441589584003104) (lf 136901614280873) (lf 136901614280873)) (lf 1876069) (lf 3547567)) (node (node (lf 10805829775) (lf 5903624714399380570126) (lf 10805829775) (lf 10805829775)) (node (lf 13624729795) (lf 7674674293757002055728) (lf 13624729795) (lf 13624729795)) (lf 7315693613) (lf 3539327)) (node (node (lf 12416589993) (lf 6789077440436839301140) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 8560226106682844512324) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056371) (lf 112162266251316))) (node (node (node (lf 113810124955787) (lf 139654620758136) (lf 113810124955787) (lf 113810124955787)) (node (lf 1080961229026328720) (lf 7674674279463350894614) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1549287205854838808) (lf 2072817)) (node (node (lf 3825410069) (lf 6493974566855176880140) (lf 3825410069) (lf 3825410069)) (node (lf 12685107371) (lf 7969930276531855818784) (lf 12685107371) (lf 12685107371)) (lf 15637995687) (lf 3277145)) (node (node (lf 11208532131) (lf 8559964868217642598414) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512367419458) (lf 936845485825196080) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 7584210991) (lf 138549069316126)) (node (node (lf 26941055082509) (lf 8560009907512451268628) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898132620) (lf 8523817079) (lf 136351522422836)))) (node (node (node (node (lf 1335443) (lf 9371909862027747311674) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 990893083023835156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 62127843434573) (lf 136905775325369)) (node (node (lf 10805715087) (lf 139652339056726) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 6493992592248802672672) (lf 101716973740197) (lf 101716973740197)) (lf 14832853197) (lf 3211543)) (node (node (lf 14698373279) (lf 990888684440387596) (lf 14698373279) (lf 14698373279)) (node (lf 103916332548268) (lf 7969840206738331500580) (lf 103916332548268) (lf 103916332548268)) (lf 136905372803273) (lf 3539307)) (node (node (lf 810742502202319010) (lf 7674638246268285353998) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7047094345) (lf 7969849227131725791292) (lf 7047094345) (lf 7047094345)) (lf 16175194289) (lf 113261241024556))) (node (node (node (lf 9597722763) (lf 131955220676686) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 891794096388620308) (lf 105015240155279) (lf 105015240155279)) (lf 8855378520966094717072) (lf 2089211)) (node (node (lf 1237139) (lf 1130506872374657072) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424645268) (lf 7674638256163890004000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832836817) (lf 3309873)) (node (node (lf 18144022421519) (lf 7969849200743446724620) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866543) (lf 8560118003799113007142) (lf 140200551866543) (lf 140200551866543)) (lf 1958091) (lf 3375485)) (node (node (lf 3825541157) (lf 7305793436785970806798) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 8560262131081817030716) (lf 13758980291) (lf 13758980291)) (lf 974899) (lf 1425454))) (node (node (node (lf 918828891648401546) (lf 139652339056726) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 990879889018322966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311441748119) (lf 14093884496544902529118)) (node (node (lf 118208171532435) (lf 7674512144379207122956) (lf 118208171532435) (lf 118208171532435)) (node (lf 136351858458776) (lf 846764697184600096) (lf 136351858458776) (lf 136351858458776)) (lf 130307766132901) (lf 3342661)) (node (node (lf 105014166282383) (lf 7674512145478718750734) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 7010609521500759752752) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 7527055295275178770462)) (node (node (lf 3959791659) (lf 7969669061156398088212) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 990906280519008326) (lf 112713566560397) (lf 112713566560397)) (lf 8389599349) (lf 119858847760436))) (node (node (node (lf 927828394321764490) (lf 119860592590926) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959857203) (lf 7305757412386998288406) (lf 3959857203) (lf 3959857203)) (lf 14564384969) (lf 3514795)) (node (node (lf 5973155865) (lf 7674566187574735667212) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 990910676015448096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 135255904026790) (lf 3391835)) (node (node (lf 12013854883) (lf 7010483402019495477262) (lf 12013854883) (lf 12013854883)) (node (lf 13893181639) (lf 7010609525898806263864) (lf 13893181639) (lf 13893181639)) (lf 1974511) (lf 8855364983772758523934)) (node (node (lf 97318390292645) (lf 8560027921910960783380) (lf 97318390292645) (lf 97318390292645)) (lf 52232238784583) (lf 974935) (lf 9150566944242804670516)))) (node (node (node (node (lf 335889) (lf 113263388508236) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 7231970434992514236436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12396716465226540187664) (lf 136905641238745)) (node (node (lf 11879456909) (lf 9150566962934502342742) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 7969732118148251156512) (lf 103916265447573) (lf 103916265447573)) (lf 52232909938767) (lf 3490077)) (node (node (lf 119857371824266) (lf 7674674273965792755724) (lf 119857371824266) (lf 119857371824266)) (node (lf 1564735) (lf 891802892481642532) (lf 1564735) (lf 1564735)) (lf 893027) (lf 3441009)) (node (node (lf 1026919682631073957) (lf 7010591488410552565774) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14564270279) (lf 7674728343549600366652) (lf 14564270279) (lf 14564270279)) (lf 16175177937) (lf 125355869110316))) (node (node (node (lf 1171595) (lf 1753174) (lf 1171595) (lf 1171595)) (node (lf 105015105872015) (lf 990910675210141716) (lf 105015105872015) (lf 105015105872015)) (lf 14430134467) (lf 14020088513050675347516)) (node (node (lf 1728659) (lf 6124958620587021942796) (lf 1728659) (lf 1728659)) (node (lf 4228177943) (lf 6936804522011184791584) (lf 4228177943) (lf 4228177943)) (lf 14832771233) (lf 3277113)) (node (node (lf 52229017165839) (lf 7969885229540465754124) (lf 52229017165839) (lf 52229017165839)) (node (lf 139650796044462) (lf 846767995719483430) (lf 139650796044462) (lf 139650796044462)) (lf 1663147) (lf 3473789)) (node (node (lf 7046897705) (lf 7969885230639977381902) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 990899682912272446) (lf 14698537163) (lf 14698537163)) (lf 111830139851395718072385586) (lf 131953073193006))) (node (node (node (lf 43433863667727) (lf 138553095848026) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526761) (lf 6936723451720333836310) (lf 97318524526761) (lf 97318524526761)) (lf 118211661586583) (lf 115457101795695841518534718)) (node (node (lf 117658348617879) (lf 6493929530858903093260) (lf 117658348617879) (lf 117658348617879)) (node (lf 1531963) (lf 990896382364074016) (lf 1531963) (lf 1531963)) (lf 1099008067021611204) (lf 3457357)) (node (node (lf 855771900802154638) (lf 5903633721598635327502) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 112713432342723) (lf 7969840213335401267248) (lf 112713432342723) (lf 112713432342723)) (lf 15906676941) (lf 102265185058846)) (node (node (lf 12550774955) (lf 6493974571253223391252) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 972891875030270032) (lf 121510062301325) (lf 121510062301325)) (lf 8389566517) (lf 139650057355316))) (node (node (node (lf 1187857) (lf 139651802185806) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 846759199626461206) (lf 12148170899) (lf 12148170899)) (lf 16711885001) (lf 3227913)) (node (node (lf 14563877015) (lf 6936714439023520940044) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 1044923081460269088) (lf 68723570860085) (lf 68723570860085)) (lf 1908841) (lf 3539291)) (node (node (lf 55528894308389) (lf 990879888481452046) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430036163) (lf 990895284463042616) (lf 14430036163) (lf 14430036163)) (lf 2089199) (lf 136350046027806)) (node (node (lf 103915460059277) (lf 7969741118750436147220) (lf 103915460059277) (lf 103915460059277)) (lf 114912858300615) (lf 17114783959) (lf 117660227125306)))) (node (node (node (node (lf 1253521) (lf 125358016593996) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 846758100114833428) (lf 34637904994319) (lf 34637904994319)) (lf 14027448521) (lf 16711884985)) (node (node (lf 14027202705) (lf 9372081014206750490710) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 6789149504627947126816) (lf 134702591025301) (lf 134702591025301)) (lf 52232909873183) (lf 3244321)) (node (node (lf 981886983952547978) (lf 7010609501709550452748) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 34638576082975) (lf 1044925280483524644) (lf 34638576082975) (lf 34638576082975)) (lf 909355) (lf 3391859)) (node (node (lf 11745419427) (lf 8560117990604973473806) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 7969885255928744820796) (lf 15638012101) (lf 15638012101)) (lf 16174948529) (lf 139649520484396))) (node (node (node (lf 1663115) (lf 2031736) (lf 1663115) (lf 1663115)) (node (lf 8781442908838841073806) (lf 1044916484390502420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 981902380672499858) (lf 16980549853)) (node (node (lf 10201768082) (lf 7010402336126691033100) (lf 10201768082) (lf 10201768082)) (node (lf 3825639465) (lf 990893083829141536) (lf 3825639465) (lf 3825639465)) (lf 1777825) (lf 3473723)) (node (node (lf 52231030431767) (lf 936825694615896076) (lf 52231030431767) (lf 52231030431767)) (node (lf 4765294659) (lf 891803991993270310) (lf 4765294659) (lf 4765294659)) (lf 8389533805) (lf 3408255)) (node (node (lf 15637749927) (lf 120955809284110) (lf 15637749927) (lf 15637749927)) (node (lf 8043708269824413548682) (lf 7674737355146901635140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056439) (lf 112161863598126))) (node (node (node (lf 9961593105864873607183) (lf 136355548954736) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 132503030833321) (lf 990888685111476246) (lf 132503030833321) (lf 132503030833321)) (lf 1108004270019068054) (lf 2089213)) (node (node (lf 2214797335) (lf 7969669056758351577100) (lf 2214797335) (lf 2214797335)) (node (lf 11585104750433446281258) (lf 990899680899006496) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 16040927431) (lf 3342673)) (node (node (lf 10805829777) (lf 7010438366023221690382) (lf 10805829777) (lf 10805829777)) (node (lf 1026932878649893058) (lf 990896383437815856) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 15906480301) (lf 119857371365406)) (node (node (lf 12550758563) (lf 7674566191972782178324) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 120960775340120) (lf 130306960629901) (lf 130306960629901)) (lf 16980549861) (lf 8043708256622689763380))) (node (node (node (lf 5435957263) (lf 9371909873022863589454) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 882787996645490710) (lf 1482805) (lf 1482805)) (lf 12765696389844703002698) (lf 3162383)) (node (node (lf 12416458905) (lf 6936723446222775697420) (lf 12416458905) (lf 12416458905)) (node (lf 4094074925) (lf 990888686051000356) (lf 4094074925) (lf 4094074925)) (lf 16712016101) (lf 3342687)) (node (node (lf 10773348927599102173218) (lf 7305649321597894688782) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4899528773) (lf 855785090578890808) (lf 4899528773) (lf 4899528773)) (lf 17114718383) (lf 9298122870339612098590)) (node (node (lf 103915728511117) (lf 7010555462912068419604) (lf 103915728511117) (lf 103915728511117)) (lf 131405666967695) (lf 13872496543863466164312) (lf 138550948364346))))) (node (node (node (node (node (lf 1204363) (lf 125356808634426) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 6936804515414115024916) (lf 130303739076749) (lf 130303739076749)) (lf 1071971074416656526) (lf 16712130745)) (node (node (lf 5436088337) (lf 119861129461846) (lf 5436088337) (lf 5436088337)) (node (lf 64325524299813) (lf 972859989193064470) (lf 64325524299813) (lf 64325524299813)) (lf 14832853195) (lf 3277077)) (node (node (lf 14698143891) (lf 6936768482219049484300) (lf 14698143891) (lf 14698143891)) (node (lf 139100906021045) (lf 8560118002699601379364) (lf 139100906021045) (lf 139100906021045)) (lf 16712016041) (lf 3457381)) (node (node (lf 125906229436579) (lf 990883187016384526) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 1044956072177893432) (lf 5973286981) (lf 5973286981)) (lf 13577312605488510992432) (lf 7896017206044386557996))) (node (node (node (lf 1646761) (lf 1687630) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 855765299369590804) (lf 105015240155303) (lf 105015240155303)) (lf 14027432081) (lf 1007707)) (node (node (lf 1220755) (lf 138003474448404) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424759956) (lf 6936768493214165762080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825364353055) (lf 3375405)) (node (node (lf 156134677938188) (lf 846753702068322316) (lf 156134677938188) (lf 156134677938188)) (node (lf 8523341855) (lf 6936804525309719674918) (lf 8523341855) (lf 8523341855)) (lf 2056429) (lf 3449251)) (node (node (lf 3825541159) (lf 8560136005003482988558) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 936852082894962748) (lf 6107537483) (lf 6107537483)) (lf 958515) (lf 102266258800686))) (node (node (node (lf 112711552868493) (lf 131955757547606) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688749) (lf 7010483406417541988374) (lf 62125695688749) (lf 62125695688749)) (lf 48934106488855) (lf 9335178535360133824700)) (node (node (lf 10256777031044749778962) (lf 6789068428839538032652) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 136901614280857) (lf 7674692299359418548256) (lf 136901614280857) (lf 136901614280857)) (lf 57731139018789) (lf 3178821)) (node (node (lf 12819112095) (lf 6789068429939049660430) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 990893084902883376) (lf 14161600707) (lf 14161600707)) (lf 8389501005) (lf 94568603549726)) (node (node (lf 15637815465) (lf 6936651393026784149524) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 972885277960503364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1728691) (lf 113261777895476))) (node (node (node (lf 113811198697611) (lf 139654889193596) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 990893083158052886) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12691900403601495359512) (lf 2040049)) (node (node (lf 5972893717) (lf 6789122472035066576908) (lf 5972893717) (lf 5972893717)) (node (lf 12819325107) (lf 990906277968871456) (lf 12819325107) (lf 12819325107)) (lf 16040648871) (lf 3293529)) (node (node (lf 11476967587) (lf 6493974567954688507918) (lf 11476967587) (lf 11476967587)) (node (lf 1468220762355195970) (lf 8560226095687728234544) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 8523735119) (lf 139648580960286)) (node (node (lf 33538393350157) (lf 6789140490831622602772) (lf 33538393350157) (lf 33538393350157)) (lf 8707854107422429315212) (lf 991351) (lf 8412679166894570913844)))) (node (node (node (node (lf 1597587) (lf 9371927876426256826426) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 828743701605318676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 44535523155985) (lf 16712114409)) (node (node (lf 11879456911) (lf 136355548954736) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 6789140497428692369440) (lf 103915996995749) (lf 103915996995749)) (lf 16980353243) (lf 3227927)) (node (node (lf 14698373267) (lf 792710506539778060) (lf 14698373267) (lf 14698373267)) (node (lf 138551150198964) (lf 990895283120865316) (lf 138551150198964) (lf 138551150198964)) (lf 136905372803241) (lf 3285391)) (node (node (lf 1026915284316102818) (lf 990888684574605326) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7047159881) (lf 990896384243122236) (lf 7047159881) (lf 7047159881)) (lf 16175177961) (lf 1409068))) (node (node (node (lf 1155211) (lf 136353267253326) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 7969930269934786052116) (lf 131404458762415) (lf 131404458762415)) (lf 1728595) (lf 2056411)) (node (node (lf 12013723795) (lf 96763667791920) (lf 12013723795) (lf 12013723795)) (node (lf 4228325415) (lf 990888685782564896) (lf 4228325415) (lf 4228325415)) (lf 1810649) (lf 3424565)) (node (node (lf 34636831121431) (lf 990896381021896716) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551866527) (lf 7010609516003201613862) (lf 140200551866527) (lf 140200551866527)) (lf 1958059) (lf 3391869)) (node (node (lf 7046766629) (lf 7674728318260832927758) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 120958896291900) (lf 14698520779) (lf 14698520779)) (lf 811091) (lf 117659421818926))) (node (node (node (lf 112161729912970) (lf 125358956118106) (lf 112161729912970) (lf 112161729912970)) (node (lf 91882494582086001678942224) (lf 720658410059857942) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 135804250415303) (lf 14093884496544902529086)) (node (node (lf 86871620378770) (lf 990873291277369356) (lf 86871620378770) (lf 86871620378770)) (node (lf 1116994424494424216) (lf 8560136014899087638560) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 134705812644037) (lf 3162439)) (node (node (lf 10671546511) (lf 7969660050658608447502) (lf 10671546511) (lf 10671546511)) (node (lf 1459208065542299714) (lf 7231970450385677025328) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 16175177933) (lf 95668115193886)) (node (node (lf 3959808043) (lf 990874391325884436) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 990910678565584966) (lf 121509793849485) (lf 121509793849485)) (lf 8121131109) (lf 131953475846196))) (node (node (node (lf 927837190414786698) (lf 131955220676686) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 483379) (lf 7674692293861860409366) (lf 483379) (lf 483379)) (lf 16711885015) (lf 3383707)) (node (node (lf 10268893333) (lf 990879888347234316) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 972865486751203360) (lf 1548349) (lf 1548349)) (lf 130857454583974) (lf 3440987)) (node (node (lf 12013887651) (lf 7305631307199385174030) (lf 12013887651) (lf 12013887651)) (node (lf 14430052551) (lf 7231970454783723536440) (lf 14430052551) (lf 14430052551)) (lf 17114734831) (lf 9298086841542593069086)) (node (node (lf 103915728511147) (lf 6494001592850987663380) (lf 103915728511147) (lf 103915728511147)) (lf 44535523106831) (lf 2040055) (lf 112162668904506)))) (node (node (node (node (lf 335897) (lf 1671244) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 7674692292762348781588) (lf 1433647) (lf 1433647)) (lf 12396716465226405969936) (lf 136905641238713)) (node (node (lf 14026940557) (lf 9298140915524447191126) (lf 14026940557) (lf 14026940557)) (node (lf 134702859493557) (lf 990882088712699936) (lf 134702859493557) (lf 134702859493557)) (lf 69825364451415) (lf 3522847)) (node (node (lf 119859250970770) (lf 7969822179145682452492) (lf 119859250970770) (lf 119859250970770)) (node (lf 4228341807) (lf 972867685774458916) (lf 4228341807) (lf 4228341807)) (lf 893003) (lf 3457393)) (node (node (lf 1368103) (lf 7305739393590442262542) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 7969876248729490063420) (lf 15638012103) (lf 15638012103)) (lf 16175177905) (lf 131952938975276))) (node (node (node (lf 11476787339) (lf 1785946) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 972858889681436692) (lf 131403384938639) (lf 131403384938639)) (lf 14430134419) (lf 1711436586065756220)) (node (node (lf 1243022086067363858) (lf 6493893502061884063756) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 11437512784544570687526) (lf 7010591498306157215776) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 1810593) (lf 3359035)) (node (node (lf 52231030448159) (lf 990900779068473356) (lf 52231030448159) (lf 52231030448159)) (node (lf 139650796044446) (lf 8560136018197622521894) (lf 139650796044446) (lf 139650796044446)) (lf 1126030764565676202) (lf 3506557)) (node (node (lf 11342766245) (lf 990900779202691086) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 990906279982137406) (lf 13893197963) (lf 13893197963)) (lf 2023669) (lf 136351119769646))) (node (node (node (lf 9961448981879765196810) (lf 139652607492186) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 97318524526737) (lf 7674593214670058078230) (lf 97318524526737) (lf 97318524526737)) (lf 135804116066455) (lf 17114783935)) (node (node (lf 117658348609682) (lf 6936651388628737638412) (lf 117658348609682) (lf 117658348609682)) (node (lf 94905178124558541550665770) (lf 855771896439357472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1099008067021611172) (lf 3178833)) (node (node (lf 1318945) (lf 6493929531958414721038) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 990895283926171696) (lf 125907840311491) (lf 125907840311491)) (lf 15906676909) (lf 113260301500446)) (node (node (lf 11611234443) (lf 6789122476433113088020) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 8560262142076933308496) (lf 130306155323533) (lf 130306155323533)) (lf 7852564533) (lf 8043699249423435006004))) (node (node (node (lf 1140973581) (lf 8855401038958056620110) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 7674701301061115166742) (lf 12550824099) (lf 12550824099)) (lf 16711884953) (lf 3260681)) (node (node (lf 10805780629) (lf 7969732107153134878732) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 6789149506826970382372) (lf 4094124077) (lf 4094124077)) (lf 66528037642341) (lf 3162463)) (node (node (lf 55528894341157) (lf 720654012013346830) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430101703) (lf 846777891324133432) (lf 14430101703) (lf 14430101703)) (lf 1958095) (lf 138549069316126)) (node (node (lf 103915728511141) (lf 990883187419037716) (lf 103915728511141) (lf 103915728511141)) (lf 114912858300559) (lf 2023639) (lf 119859250413626)))) (node (node (node (node (lf 1384593) (lf 131955086458956) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 8560136008302017871892) (lf 34637770711055) (lf 34637770711055)) (lf 16174948559) (lf 136904835801273)) (node (node (lf 7674638256168252850316) (lf 9372063002007264231514) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460773) (lf 6936723457217891975200) (lf 134702859460773) (lf 134702859460773)) (lf 69825364451359) (lf 3277089)) (node (node (lf 2214764557) (lf 7231970430594467725324) (lf 2214764557) (lf 2214764557)) (node (lf 69823216705583) (lf 6789194543922755797030) (lf 69823216705583) (lf 69823216705583)) (lf 811051) (lf 3424627)) (node (node (lf 95668787273890) (lf 7010609502809062080526) (lf 95668787273890) (lf 95668787273890)) (node (lf 15638077641) (lf 990900782289698876) (lf 15638077641) (lf 15638077641)) (lf 8892402629997261095088) (lf 8412679162496524402732))) (node (node (node (lf 1155085) (lf 2064508) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 6125039690877872898070) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1761367) (lf 16980549821)) (node (node (lf 12080816274) (lf 7674485122781442850828) (lf 12080816274) (lf 12080816274)) (node (lf 8120639541) (lf 828750298675085344) (lf 8120639541) (lf 8120639541)) (lf 1712289) (lf 3506491)) (node (node (lf 52231030431759) (lf 990910674673270796) (lf 52231030431759) (lf 52231030431759)) (node (lf 13356277955) (lf 990906278371524646) (lf 13356277955) (lf 13356277955)) (lf 7584194637) (lf 3441023)) (node (node (lf 11879653541) (lf 1044956069359321102) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 891820484667686980) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 117659421818926))) (node (node (node (lf 96217938927759) (lf 138554572243056) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030833297) (lf 792716004097916950) (lf 132503030833297) (lf 132503030833297)) (lf 1108004270018969750) (lf 2089209)) (node (node (lf 3825410071) (lf 990874390789013516) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909034) (lf 7674737335355692335136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16040927399) (lf 3178841)) (node (node (lf 88521290481808) (lf 7969669057857863204878) (lf 88521290481808) (lf 88521290481808)) (node (lf 125357748953282) (lf 7674728336952530599984) (lf 125357748953282) (lf 125357748953282)) (lf 9298240007367613317292) (lf 125354929586206)) (node (node (lf 12550758539) (lf 7969714097152671875092) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1044953867785846872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980549813) (lf 9150512901047276126260))) (node (node (node (lf 2214731789) (lf 9150566958536455831630) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 990900779739562006) (lf 33538930286629) (lf 33538930286629)) (lf 1558312547588464722) (lf 3244303)) (node (node (lf 14563942553) (lf 7010510422517748121612) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 792723700679311396) (lf 68723570810925) (lf 68723570810925)) (lf 15638241449) (lf 3514795)) (node (node (lf 95119098552483) (lf 7969732108252646506510) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416071) (lf 990899682509619256) (lf 5436416071) (lf 5436416071)) (lf 16040714415) (lf 9371909846634584522782)) (node (node (lf 130304812916909) (lf 7674638249566820237332) (lf 130304812916909) (lf 130304812916909)) (lf 113813078204559) (lf 13872496543863466164280) (lf 139650460008506))))) (node (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (node (lf 130304812884109) (lf 7674674278363839266836) (lf 130304812884109) (lf 130304812884109)) (lf 1071971074416623758) (lf 136905775456473)) (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 120956346155030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14698569931) (lf 3326229)) (node (node (lf 12550660235) (lf 7010555458514021908492) (lf 12550660235) (lf 12550660235)) (node (lf 139100906021037) (lf 7010609514903689986084) (lf 139100906021037) (lf 139100906021037)) (lf 132506789388489) (lf 3359083)) (node (node (lf 99517413531813) (lf 747675609777618958) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028805) (lf 7231979464182001549372) (lf 7047028805) (lf 7047028805)) (lf 16175194345) (lf 102266124582956))) (node (node (node (lf 109962438312080) (lf 117661569302606) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318524477583) (lf 7969876226739257507860) (lf 97318524477583) (lf 97318524477583)) (lf 16174948553) (lf 1007675)) (node (node (lf 12013707411) (lf 138003474546720) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7010555469509138186272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12913148743045081579550) (lf 3244337)) (node (node (lf 156134677839884) (lf 8560136003903971360780) (lf 156134677839884) (lf 156134677839884)) (node (lf 69823216607263) (lf 7674674288259443916838) (lf 69823216607263) (lf 69823216607263)) (lf 1941707) (lf 3187075)) (node (node (lf 7046766631) (lf 990896381156114446) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 990910677894496316) (lf 6107553867) (lf 6107553867)) (lf 974947) (lf 112161863598126))) (node (node (node (lf 94567664820362) (lf 136353804124246) (lf 94567664820362) (lf 94567664820362)) (node (lf 62125695672361) (lf 7674566193072293806102) (lf 62125695672361) (lf 62125695672361)) (lf 52232641372183) (lf 2089087)) (node (node (lf 118207768879251) (lf 6936642381429482881036) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 7969840204539308245024) (lf 101716906541208) (lf 101716906541208)) (lf 107598678076773038304280612) (lf 3195205)) (node (node (lf 88521357582479) (lf 7010429358823966933006) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161633475) (lf 828759094768107568) (lf 14161633475) (lf 14161633475)) (lf 8389500973) (lf 6641611579735509680158)) (node (node (lf 15637881001) (lf 7010438369321756573716) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 8560262135479863541828) (lf 114912724082829) (lf 114912724082829)) (lf 1126035163149123762) (lf 1474612))) (node (node (node (lf 113811198828687) (lf 9298185946023162839116) (lf 113811198828687) (lf 113811198828687)) (node (lf 1080961228892078224) (lf 828744801116946454) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 12691900403601495359512) (lf 139654890193136)) (node (node (lf 3825475609) (lf 6936696424625011425292) (lf 3825475609) (lf 3825475609)) (node (lf 12819325099) (lf 936836689732173856) (lf 12819325099) (lf 12819325099)) (lf 16577519783) (lf 3342681)) (node (node (lf 12013838499) (lf 6789122473134578204686) (lf 12013838499) (lf 12013838499)) (node (lf 1468220762757857351) (lf 120958090985520) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8523735087) (lf 112160789856286)) (node (node (lf 33538124849165) (lf 7674584206371291693076) (lf 33538124849165) (lf 33538124849165)) (lf 8707854109071898083468) (lf 8523800663) (lf 9150548929844295155764)))) (node (node (node (node (lf 1597603) (lf 8855464078357723643962) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 8560117993903508357140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 62127843434569) (lf 16712114393)) (node (node (lf 14026940559) (lf 139654620758136) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995733) (lf 6936714450018637217824) (lf 103915996995733) (lf 103915996995733)) (lf 16980353229) (lf 3277079)) (node (node (lf 14698373259) (lf 8560081960708442816524) (lf 14698373259) (lf 14698373259)) (node (lf 138551150198956) (lf 846766896207855652) (lf 138551150198956) (lf 138551150198956)) (lf 9150666052578913616040) (lf 3375473)) (node (node (lf 1026919682362613922) (lf 792711606051405838) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13490512069) (lf 855787289602146364) (lf 13490512069) (lf 13490512069)) (lf 132507057856721) (lf 117659287601196))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 990906277163565076) (lf 131403519221903) (lf 131403519221903)) (lf 6107619411) (lf 2056379)) (node (node (lf 14161207443) (lf 101161714303032) (lf 14161207443) (lf 14161207443)) (node (lf 4228325399) (lf 792721501656055840) (lf 4228325399) (lf 4228325399)) (lf 14832836769) (lf 3424567)) (node (node (lf 52229017165847) (lf 855760901323079692) (lf 52229017165847) (lf 52229017165847)) (node (lf 140200551768223) (lf 7674692302657953431590) (lf 140200551768223) (lf 140200551768223)) (lf 2056395) (lf 3416479)) (node (node (lf 3825606697) (lf 990899679691046926) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1044956072446328892) (lf 13758980235) (lf 13758980235)) (lf 811059) (lf 119858445107246))) (node (node (node (lf 112161729937549) (lf 131956025983066) (lf 112161729937549) (lf 112161729937549)) (node (lf 11216124826914795094032) (lf 8560009908611962896406) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 119311441649815) (lf 14093884496544902398014)) (node (node (lf 963857191877664914) (lf 666609716973174796) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 136351858360472) (lf 7674701306558673305632) (lf 136351858360472) (lf 136351858360472)) (lf 134705812644005) (lf 3211591)) (node (node (lf 12819095703) (lf 990873291411587086) (lf 12819095703) (lf 12819095703)) (node (lf 1459221259681833026) (lf 7305757426680649449520) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16175177901) (lf 98966650126366)) (node (node (lf 11745468587) (lf 8559964871516177481748) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 972886377472131142) (lf 121510062301381) (lf 121510062301381)) (lf 8121131061) (lf 136351522422836))) (node (node (node (lf 927837191354318991) (lf 136353267253326) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550840499) (lf 7969840199041750106134) (lf 12550840499) (lf 12550840499)) (lf 14564384921) (lf 3178761)) (node (node (lf 10805780631) (lf 720652912501719052) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 120957017243680) (lf 33539064504365) (lf 33539064504365)) (lf 135255501095078) (lf 3473755)) (node (node (lf 801734203301724323) (lf 7674566188674247294990) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 118211393151171) (lf 7674692312553558081592) (lf 118211393151171) (lf 118211393151171)) (lf 16175194319) (lf 9371873817837565493278)) (node (node (lf 97318390292621) (lf 6789149498030877360148) (lf 97318390292621) (lf 97318390292621)) (lf 52232238784527) (lf 16712130775) (lf 113262180548666)))) (node (node (node (node (lf 598057) (lf 117661435084876) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 7969840197942238478356) (lf 34637904994343) (lf 34637904994343)) (lf 14027448525) (lf 16712016089)) (node (node (lf 11879587985) (lf 9371927891819419615318) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 738678306127511584) (lf 101716973625493) (lf 101716973625493)) (lf 52232909938719) (lf 3178785)) (node (node (lf 119859250970762) (lf 990893082486964236) (lf 119859250970762) (lf 119859250970762)) (node (lf 4228341791) (lf 120957285679140) (lf 4228341791) (lf 4228341791)) (lf 892971) (lf 3482023)) (node (node (lf 11342766243) (lf 990893082621181966) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 990899682778054716) (lf 14027399365) (lf 14027399365)) (lf 16175145169) (lf 136350985551916))) (node (node (node (lf 13624270987) (lf 1867876) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 120956211937300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14698569923) (lf 1711436586065690684)) (node (node (lf 99516071190675) (lf 6789041407241773760524) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544570687510) (lf 7674674284960909033504) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1777873) (lf 3391803)) (node (node (lf 34636696838159) (lf 7969930265536739541004) (lf 34636696838159) (lf 34636696838159)) (node (lf 1144019321196232862) (lf 7674701309857208188966) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1941613) (lf 3359103)) (node (node (lf 11879653543) (lf 990906276760911886) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 990910678028714046) (lf 14698504387) (lf 14698504387)) (lf 2007251) (lf 138550143057966))) (node (node (node (lf 9961593097067841052682) (lf 138553766936676) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 132503030849709) (lf 990883187553255446) (lf 132503030849709) (lf 132503030849709)) (lf 1108004270019068102) (lf 17114718399)) (node (node (lf 1253401) (lf 7010438364923710062604) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091634) (lf 7305793446681575456800) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1099005867796758692) (lf 3244369)) (node (node (lf 1297054836638023696) (lf 6789077437138304417806) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125907840344261) (lf 846773493277622320) (lf 125907840344261) (lf 125907840344261)) (lf 16980484301) (lf 1294366)) (node (node (lf 11745452195) (lf 6936696429023057936404) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 120960238469200) (lf 121509793800333) (lf 121509793800333)) (lf 16712114405) (lf 113261777895476))) (node (node (node (lf 2214731791) (lf 9150548944137946316878) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 990896381692985366) (lf 12550824083) (lf 12550824083)) (lf 1117012018962432152) (lf 3293449)) (node (node (lf 12416393365) (lf 990882087370522636) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 6789194542823244169252) (lf 68723570860077) (lf 68723570860077)) (lf 66528037642281) (lf 3277151)) (node (node (lf 10773132750418941878306) (lf 8560009904213916385294) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 963883583378350274) (lf 7674701319752812838968) (lf 963883583378350274) (lf 963883583378350274)) (lf 1958063) (lf 139648580960286)) (node (node (lf 97318390243469) (lf 6789194534027151147028) (lf 97318390243469) (lf 97318390243469)) (lf 131405666967751) (lf 2039929) (lf 131953878499386)))) (node (node (node (node (lf 1646737) (lf 136353133035596) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 7674701299961603538964) (lf 97318524510375) (lf 97318524510375)) (lf 14027448465) (lf 9187586568371679461560)) (node (node (lf 1204243) (lf 9372081016405773746266) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7010510433512864399392) (lf 134702322458773) (lf 134702322458773)) (lf 69825364418639) (lf 3195173)) (node (node (lf 4093911061) (lf 7674692288364302270476) (lf 4093911061) (lf 4093911061)) (node (lf 69823216705567) (lf 6936768496512700645414) (lf 69823216705567) (lf 69823216705567)) (lf 614443) (lf 3252619)) (node (node (lf 1384489) (lf 7969840194643703595022) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 891816086621175868) (lf 15638143177) (lf 15638143177)) (lf 974965) (lf 8855419034664868462636))) (node (node (node (lf 3020038157) (lf 2080894) (lf 3020038157) (lf 3020038157)) (node (lf 8781505959783715618958) (lf 6493974572352735019030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 52232775721043) (lf 16980484317)) (node (node (lf 12080840853) (lf 990869992742436876) (lf 12080840853) (lf 12080840853)) (node (lf 8120639529) (lf 8560118000500578123808) (lf 8120639529) (lf 8120639529)) (lf 120960776274080) (lf 3522875)) (node (node (lf 10551960982613844549654) (lf 120955675066380) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 13624713411) (lf 936839988267057190) (lf 13624713411) (lf 13624713411)) (lf 7584194605) (lf 3473791)) (node (node (lf 12416524453) (lf 1044913185855619086) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 7969930296323065118788) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 131953073193006))) (node (node (node (lf 113810124972175) (lf 139654083887216) (lf 113810124972175) (lf 113810124972175)) (node (lf 797232803100295312) (lf 6936804516513626652694) (lf 797232803100295312) (lf 797232803100295312)) (lf 1108003719927611542) (lf 2089201)) (node (node (lf 5972893719) (lf 675616916227932172) (lf 5972893719) (lf 5972893719)) (node (lf 12819341499) (lf 7969885240535582031904) (lf 12819341499) (lf 12819341499)) (lf 16577798343) (lf 3211609)) (node (node (lf 1335331) (lf 990874390923231246) (lf 1335331) (lf 1335331)) (node (lf 125358017388738) (lf 990899681972748336) (lf 125358017388738) (lf 125358017388738)) (lf 8523751535) (lf 131951999451166)) (node (node (lf 1417261) (lf 990879888884105236) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 127558113624158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547829) (lf 125356405981236))) (node (node (node (lf 3288473613) (lf 9298140911126400680014) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 990906277297782806) (lf 33538930286613) (lf 33538930286613)) (lf 1558312547588464714) (lf 3260687)) (node (node (lf 14564139161) (lf 7969741114352389636108) (lf 14564139161) (lf 14564139161)) (node (lf 8389107765) (lf 8560081973902582349860) (lf 8389107765) (lf 8389107765)) (lf 16712081641) (lf 3375461)) (node (node (lf 125905424130211) (lf 990882087504740366) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973286983) (lf 990906279579484216) (lf 5973286983) (lf 5973286983)) (lf 1974385) (lf 9371927861033094037534)) (node (node (lf 130304007577741) (lf 990888684977258516) (lf 130304007577741) (lf 130304007577741)) (lf 131405532684431) (lf 113643491687329514818043960) (lf 9150503897146556252218))))))
set_option maxRecDepth 524288 in
private def p21587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3435046a98e1a1aa233fc70d0cfd1b4638686d88d871c34368468d8e3e1a3234ac6c30d291a4e37e86928e071c5c38446fb8e2e1c5237cc7250e451ab639286ac8deb1c9438146c18d821bea365c6c10d951b9e36086e68db71b0436d46ab8df21aaa351c6f90d451b1e39486c68cf31c9c37a45218e16148200cc679003119de33b80188ce319c400c466f8cde0062666c49d063e0b5c2d8862305b2147c2d5851b0ca61bae39d872f0dd611ea641c62319050b5631382d485bb189c16e42d78c4e0b5a16dc62705b518c631086308c6f188431b46538c46194a23fc62508fd11ee312847a88fb189423e44818c4a1202263c4c1098d32fe20c8cbe9943073c6504ccb836a3122632c1d318c9315e2be8c5698c315946304c478c5e311a61ec1b51879306e0168c1a8cb318ac32c44898c5a1222175c62f05d52fae3108bea8c8b18a43224cc980d200d401bc0370a69331e42e87b7048a1e62662c1dd03b6171c661c433086a0042660cb1f16820ac452c477b811e0fd401b806a8edb1db424f84a50ef51db63b684a310f113fe2f7856f09fe326a2d9c92d14460474569447388e616ca65fc56f07521012515ca37023a24fa4a8ca3112a20fb451546b58c421ad239bc6210e6d32f62e885410c6718843194cbb8ade107420346358c4218d20f6c1ed0a69312e217849508f91cde3198c4b0e6d304624a864a8d6b304435a44498892171a65cc627039a0c5416a47058e2e1c1265bc3250ea132960ab86d90e1a1a72339c71f0ce60062209c413194a006265ac7030e4a1cc2655c44f02a51b860ab86e108cd1c6e36e86898e4e1a222d9c475004d0bf607d8caa85ef1cbc38d85b285e70bdc3c382f30f050bde17b82fd0f81093e00c86730e3e1a9c1274cb38dbe1a0e3948682996302840624caf81e60332656c429004d1abe39286ae9947175438ec7250e3a16ca33dc7270cf51b86370871f0d3521fe43f8ca3112921fe24a849f10fd32ae04b80268ceb006433a86e2994b32943394ca9871203a42348415194f1b84652c71f0dad1bc62f38495085e11f437886fd0d7a1d0416c851b0ca5045e2e085bb1949045608b800502293296236845a9947126443c4ca184ae327e2b8823c993b10c41a283769817189c60546bf8d861afa627c6270632313a64dc37509d11cde39b86b50c9b188c32685ab05a932665fd872a992f023403545a988ba16a264ac1c305a1324e511811f15a532461d483dc991f19d400c46b18e3e1ac2374c55f0dd13236336864a9917157c32547098e121482606c57104711cb621b80108cd319a4396466d8c4a1cdc39d866d0cd21cac3758c0c9913076429a4c8780ce1012374c62508ba1ba42d44c858c5e0764195857b05d616fc32c46e98dd2192c336859f0e5618c239cc7390dd116a6312847f08fa14642d446518c461942641c5650ca132062b78c3698ff030c53c45a38bd2193a22ec6210e6e1cec33686690e561bac23f847d0a2a168c318426381560352130c263003a098222cc45d0b7a116263ec5670c4617a4191864c98f70ed41d8801098f315d41ba85f509e131de1d48c5c98eb06ec0da84d48e0f19b438385208c7318e4290872b0e721c1a335c66b0de131ce2a28c718932188c63786310e5619b4374873717e131be24c83a70aca188c2cf85a30c962fe423d4c6d8e5e1baa635c03b021a0edc00843af875e0eac0084bf997f21baa634c00d0225319e2e3834780760d1c059801098cb0c1c2ac820a98c7089413245a98b52192a630c5e7093e192a369c7170da5317e2c2872d0e5e1c42387cbe30e1d31762ad8c3698b7157c62cc6230c99315e03381d9065208f262ac1d90479314e2aa8c3698a3312c39b4c4f84da0b52325c6230c9531363748c4b8e721caa624c577033919d63868674855706d40b1818e85430a842dc82aa814f02a405385c6988f09bc1754c458bb202fa1fbc39107ee10aa621c5bf0b8a115a56fcc4315be0df45714c4386fe0e2456e4c4181ee009a61fc4e50a6930f60b1818c98770d0c1d48376823730dc29a862d02352b5e56b837d06f62b6256bcadd07062b5a61cc38f07220f7261bc62f03a614d261ac57518670ea429a4c27839e309a618c1b9004d30be05280b981ee02e2616c1cf0ab630ae1d68534985303ec0ae4c278aee08ea612c395004d308e16684fb031d30860fd8266983f18ac2f885c6983b0a6416485d7031d306e10080469833029414b80b8982f011c024855b04151a7e394869e8d9b1c9c3664c158842009a609c621181e11fc16b86e90b4a3046336872b0c71303e31086b50d7a19b4335872b0de2303623e847f0b46145431c4c0b85b616c42404c0983a6301e108820b180b00b4601c09300911c6631185e9064a194a35cc39d004d144e28986390e5619b435a871905aa14742d945138a26145c2d982d50e3a1c9435c4c01814602f25f6c62d17d92ffe2be840888e317bc238845697fb0414084801097f71ce435a4bf98cd21cea5fbc36f00212fd613782a897e71a3438f867c97e3188c2b283a70c9616a423d413f818604fa5f7c62d08622fb61d9848897d7174c2a382fd0c652fa639d86b78e5e1ada5f3c6230dd21bac33686690e561cec31885110c950b2e33d87270da90b26165802105912f9619e838f0bae0d725f1c7390e6d2f8600d802104cd) (ReplayFast.packedGroup 6 0x3d405f4e23818a1c6c2314e21814a02f270fc0db0189387628f84809c3707041064e018ce6380270cccd10495385e15582389c2b06fc1064e13838e0b1a708c6f30d7e0b5a707c5db0c8938362af85e318b1184e2ef86128ceb19d42314e0b8a4614a411e4e0986fe0cec1b284650d861b8a0b5c16b04f1381e2aa84d2889f03cc2274e05872611da701c33d06b911561d9840488a7114c22a85c69c031a6c0ab4dff82c6062a6fec21d163d37ee0c782ab038213aa6fcc27503b60baa6fbc4f119ce13a26fac55b042137ce4928b0f03c62d5a6f8c6050c22171a6f7c08b19b537b629981db0e5a1222203c0fb080d37ae2f48c589bd319ac3a08c609bcf33c43254c4d989a120266cc631189a1cba2fdccd90bf532be1ba8c9b1bc2117c2788caf0376002c0ce4de58862115a6f1c18117e937861ba85f508ad30462f38c109bbf15541074ddd89ea17ea6edc6bf0e8631626ecc3b308011c8639084c69baf06f412f470798b2146c16a46a58e0e1a926eac1c10325374627d861e99f3071c1674c91882e32423d8c53b19f21ec209fc325027d337639f873d0e0a1be426385fd02e233723d8c53b0f6218dc17c87a49b67374439f47b18a761ec4176863697eb09bc5fa82a301ee02ea3d8c53b0c6e18c469283010b92167c3d087810a76157c0e98c470626316439f86fb1b6613cc2c282430f6206242aa820a9b6736cc0c487b09b6736cc3d846d98db21c426e9c4f5098e17f4390c6d90e4135263828d489ba31bec2c24d298b7a187a309c5551a51181e30986070b8d031e0058005018e35ba6e7c0a71b69373614081769b970ddc61d8d5c815f0344056c0af015a171a6e4c02b0112011c02486bb00d2371e1d4857d1b5937160cd8dc38aee08e26e0c00b028e343a6dfc08b028605726dec0a1016936ee291852b07c1338e671850e87cf0f9c29383de9b730f6c1e685349b6f09c41634db581ea02ea6d9c55509a930ce1ae83590aa630ca6d8c0810cdd1aae294853307c5101e30c82d082e705cc1a7434d86760d32201c403080d19de2b98658849b19dc355824c9aab00846aa4daf8a4614ac1f14dad8ab634f26d5c0ab195d317e29d8c5e87030e043394da9804a09926d3c5270a66082a6d2c5591b4717743224da1878e0f5429a4d9f89b610126cec3f900d9366e058802d05c204626ccc167031d0a7e0e0800b014e0a7c6cbc4cf031d36560da819c9b2706ec013444f889e03426c8c0a50175363e30e82cc9b1b11b406844d189a20d7254fca9f05622ad26c5c02d009136262fa845a9b0f00e40894d8589f210aa02cc02900b11336266835c8d7700ac044806a8c9b189c6c287030d761cfc3264d858b4e16bc6c1cc5917d32fa416a4d81812a01225fbccc31ade115c0658bf69aff06f40c74c5f98be18c26becc7b1ab90bbe3e8879905de1fea6bdc43108b533fe24a8cfe9af301e403b8aaa9aef021403d89649aeb15bc2024d7381ee0aa26b8c023004a0b3a6b5c01d1ad51b0636086909adf330c22d4d6d8b7e171422d4d6b80360b3a6b4c6f90e79359e0b081768f3b15042a3879c9acb0c046b1c5470c6d358607c80be9abf022c0374d5d8aea14d26adc02d0225356601981129aaf172c31a4d55803609921e2c3a50789354e2f1864e887702cc21d80090225354666282ea9a9f151431b4d4d8bc634d26a5c45d0b4535260b884c6993715d42fa8c9a9a8f0e7c2874d4582ea175426345a3864a168a6a1c2690e3935060e7820e9a7f073c11e4d3d839e14d269dc57b0656196269cc189055134de17085c68d6331ec29a46a78d4e1ac41604c4b8bbe312a69ac63118a2193a699c5f50b8d145620b83a90aea1452698c5df09a534be2eb8c7499c717b427847e18ba61f82666c5d319c5303e17c8c0f199934b62e98be70b5134ae07680cc9a53062426a4d278bea13aa692c2ff0ba618d2446c5cb1119348e299820e9a4309b416b4d1f981e0b5a68ec4f309a9346e173853498cf195c32a8c67186d3466626847e9a2f03ec1674d15888a2f42689c26f0549344616f8114950b2a1409589b89a1f03bc0664d0d8312342e2aa84d89a1315f429a4d0785be0cd2682c1d305d5340e13785c69a0319ac3a0864e99ff178c2e5847a99fb1cec334863099f7150467cc5d10c6101c601a807099ef074c6234cf5805e011a679c18104152fc61d68bf098eb17b463a451586ea100223dcbe708f6145428c863118a2192a676cbe308f614643254c7589f613a427785230aee31d4676819c99e331443194cef8aee13a2676c16309a933ae19e837699d318cc64c82d699cf06ec0ce4ce581ee0b1a671c2ff0c6533861a686cb0031337e0ec824099bb0ae41514c218aa2308266dc03300d13366334872099af02ac66ac0f10199334e0e182c699a31aac33b4ccf83b20baa654c03300e1312e0c482a298471a243374c218bb6134a60ec03300d5306620b83a90801302e2a2863097e3122c24446398c42073417c86388e5f0e9c23d472981560332393c45908ae10d4066472588621222391c08d00dd100e29584028e3f06fc61145138c42144a38bc3a518151bc631386f08e2b0214654470d837e3072385c49917e10bf60e182fc8e13188c62545a38c46168a380c0f718311bf60498c2085b3189c16c464f8c46193a36cc72f0e011b2638686c88d43)) (q (ReplayFast.packedGroup 6 0x1a247338e4507d20fb4345404b809639b2060cb53015312bc5aa404b93f202a45a7839509ee2d34025838507062d4c5a880c1154a0a7c1c18b51012a0d92060c0fd0132009a025c0a9169e012c26f829f00360304002800b115618747398cc305160b3214fcc25031303fc060c0c1069d012e0548b4f09ee2d344fc800b16a60a7c025818b03122d0430484cb09860e5406c8013000a0034455868306a21b1c36586df0ce21a1c6de86c503e201246e5843d057a1192362c905041e020403a81cf16a236744c44683800a0ef40248905077e2d542588b508c13036400980730032323c37386851b7a0af423441898016062c26784c301b2004c0c480190d960d441de8683003602c445580b30c12171a341c005184a012407d8905023a2a920c4c395115601cc61280fb154a01f40428077120a2d444c481f107f2136c6d08d8480970a7c26784c313f202a45a784f7169a0364009800504f609cc0c48dbd054a1a143648c8f06a201cc1de8c25009603ec482807d15490a7e0548b4f13f2036406080130016063c13d8dbd0d0a323c14f834f89c6330214fc073184a002c0c78395001a22ac07d8aa5010a01dc26f8b5113120a2c1fc843506ed02a64fc800d0d0602a45a9829f00a3111406c8013013e0014005833b0d0236f413d818f09860d3c36286c70d9a1a2402886708d031114009809f000a1a0434286cd0d12323c028c3631c8a01cc1f480510d1704a4737468386f62d3427bc00d09a10a7e2688b4c802b03640098005073a0e6c5a88b4d1b62391c482401380262d040d98b5903562be40d28b1f11560054270829e802b004c5a081ab15f206cc5ac81a5163e002c0cf801509c2365c45581a1816202cc2e3417381fa0fea00ac013168206cc5ac89f9034a2c7c0558a5904f6138c5a7801516a602a62568b54802702ac52c819f00262d3c0b9827b034202a44fc801516a603fc30e82ce815306840b98273115602a414d8e570b8e138458f4015888a005c00a8cb31b7906860098b4f015629640cf800b001a2d6438681ad15f217b42fa81a1031a39f45a986830a9e156c27b86ce8d0702ac52c8013169e05cc13d800b0e1a2d640d68af9033e069c58f819d052e27e42f681a1031a39f45a981cf041e345c5528e5f0156296400a809f1c8a1a2c3418dbc8d9f0d7c5a646158286372227bc015088a382427b888683432d640d68af902e6062400580130e1a067c2f682cf16b205cc0d68af9052e27e400d80fb154a06841b2c11d12090686002804682e7004c0cf800b001a22ac30a817316b206b40d38af9163e062c0c78e07033a31242aa8c75039e0b34107853500460f2c1ac41738c2a004c5a7819f06ca2d4c0d081728c13182416641a198ea0b220b9c0ab14b2067c005800d1156063c57c81a1163e138405389f902e639e21b2c0ff1b1d05ce19d8017088a0d9436786830d8e05ca30ac013001616d4386861505911c360cf8b59034e2c7c62484e88027067c00580130e3e2d640d68af90e1a175c2ec818e8e1b067c005871f16b2069c58f819d035a2be43868e7f0316063c7038555039e0e3c735820f008a009a73fc0130e3e2d642f681ad15f222ac059828a8e3f1c3400985f70156296400b8015001622ac30486150c3a138c0538b53163e27e40d08af90e3e09ec6de86870dce3a2c232470d8026186400982c5033e002c4558b59035a069c57c8b1f0e1a062c0c78e07033a15540e78e851cd5004e0cf8e7f1d0e27e468b801315493a2e0558a591d13110c5ab4e87833e22ac07b80a7059a395c2738b1e9d0b083c1e58c3e802739f45a980ab14b200540098e810d2e1a247424e7f9cfe0b22742c0ab14b2027c5ab84431c3d3a0e0ce8b1e9d03055c08e8e5f120939fe2db85b511560a2c57c81a1035a2c7c2718b589cfb067c73dc0ff059d05ce00b801502e636f273ccb4d1cef0e6c1ae4e078316381c0c74e7587ae0122739c0ff0c3a0e7c23b4e7181220122737c06b131139b60558a589cd70cf41c783589cd317cc1fe4e6786fa0d8a732c14101a5398e014807500ad398605680ce9cbf22ac094812b1b92262234cc0ab01a10aee0508aa5003a1a6405a827b02ae1a6c33982bb059a2d0234cc6830d32055a72ec02b0112012272dc6bb065238b272cc1c11849395e0d281a116820a5c57c4e55805a305a71fc0a51c7d394e0b38278988b311405d4299814e02ea145c2990516171a728c37d07d61042622cc45014d393e1eb835899c30cec6704e4d8516063a70fc12f1c3d392e2ba84ea85270a4c617402f805e00c429a4e4987de04cc02b44d1873613426ffc1b51bfd36960a88cda87ff022402343fb8122009a1fac3f507f614d21fec5790cb10c261848da4845f0ff41ff85348447088c11785349c8f0de400f86c5069a0ef40244e45888a0312721c01f003a0d74720c00f031d32ce65984629c7f03e405d4c03800e01a201ac035044601b235cc09b0d7108461058c03042138f605e80bb052e03e430f4cb7996e1ff418b8764996f0c6465b46b3811200ac03442c1991e17e435982c09c770e641ae4e3981da028c05d4e37865e196242dc5f910b538d61e980489ae70b246b982ce9c6703dc6c84e31811a08ac1324e2f83860b3a716c02b00d938ae34780c49c53007400d82d09c4f008c01282d0829303bc0a4815c9c4b) (q (ReplayFast.packedGroup 6 0x13d46584c818a9e0ecc6404cc588622fc2352c55b1bea35fc10741e9800e002c08941c9848a072435281e89983001c0e8821099670c8c6588d691c1932b66788c58884f109c656426b84d60bc416b4cb1857a17942fe4c758c5e354261dc62f1a3513de29d84f683bb07746f64bd38c5e33123bfc5e90efd2f3e00d8d908d0f0e24343417b8bc605ea09fc4a3027d2d660518d2a8efb09b43be4b518abe37aa1a6c37f06992d3e0d58dcc8dcf024c37346cd81e61b321e7c305079d2d360448e5a968306fc726405980ea016258fc07b1af12be60438d768dfb036465846b983861bf21ffc0890d7100ae01583fe937303d46c848ab871e380a44bc0891c5919de2f88676910f177c6864881871e33aa43dc16319951dfe18c8ddb189d1df60e5831905a91dbe095812f133113de67e8dea84e709cc27b4743823a281238fc2571a811c6624c847e8e1b11fc28bcbf90ca5144628885171b051b9e0de81f704cd1b3e0e2850e8d9b1144068429b81ee02fc14d82988d970d64028835c8d93025402746c58aae191235cc02b0d7615f403446a98afa336a350c14d183913be2fa84ee8d3b037c3394695831634c40c640378bae135201ac08d00da00d401b46918a4e1012345c46d08b11a1e1f784108d0b153c2ce46838126084a340c08d19b50b2e03a802907de392416584108c1f148c296820a867f0cfc1ac460b8d521a72304c08f00d9181e0e286b88b1f00ec01c853489ef09c400844cd82c63652234c56f0752153429a4465821a0042203c62f1a050f06111808d19910e8e1d183c087bf0f7c3be876f09261dfa1efc3df10f6126c44b43df8942125c440423f81ea057211bc23f0a5a08da1e9c5511c1d0f3e62385dd0a5219121c0c73b0d6e348209fc13f0d2a1d0c38c416182c20f721bdc18302dd0d9e1ef83e30aa6380a1b2cbe5067a171c1a8c27500210d3e0458c1c867700240068110859b0244109c02d008d05ee2e58de682ef26e45e983ed179d05862ad804707cd02d62018e6b187615d4202400586b239ac19f8400800739b40028003004a10f401080b516a611dc3018005087a02d45a98003004a008423b88ab0c1e0682060ce4b06ed02d67448004802701d448240058026001425e8aa4802700145528b510026037c06040518aa61352009c013014a27e2025c1f10a69004e0018013001a012c35080b500a2323c5a6838b16b206ec0e081c7163e2be45a08161050205ec2618e76816b001455288ab010201ec48286151311012e3478cb1025200145528003002b008400e815c800b004c04f800d01b602cc058800516a202140258c8f0d1e0052002c0a513f2001416640a99b420122028c383191d000e052800280970de41c5837d16b22d3c4558383169a133426f85c6800702ac52c800316b202a45a9838d016a27e4009804b169e11140bb8aa500a22d34109807301160264337898916a21b341f6836680a302a45a9800316b20e3405a89f9067601443408af91b7a09ec1408b4101f60b1a109c21316a212cc5aa421380062d640548b53016a27e40028213069e241473a8b54869f000c5ac80a916a603ec5a085f9071a02d40098081053f323c371846484270e34009800516aa39d44828db10d1232c4094815c82ef2d645a9838d02ed012e52c800316b202a45a9838d016a27e4009804b07222d4474488ab08c619d436e808100f61a24109404b81520014005804b0bea35ba0bbc013023a24145aa81770ce9012e52c834f053e2d5c094812f027204ec55289891696022c66d82330096009a1a7c00d06ee000c5ac80a916a60e3405a8013000a1a3c3488c8f0dce01cc0138b5708860d3c5a883f9131201d4482804907a62d521a7c38d010a2a9423380fb0bf22d0214fca5901522d4c05a809f1d120312054c0b500062d644fc8013013e002c00688ab01522a9414f8b4f072612dc5a88085071602ac08e8a59120a397c337867b0d12031421e837707d215d41a7819d042a016c4c480671b910d3e66084eb01fe182c23b429f853e12dc5a842cd823a24145aa80951c690aee307860301590a7e009800316b202d44fc80a9154a02141c0869b01563a0452c4213920a32c44c481291b9106261de8358816b27e407080e501822a92025c0ef01f6330201fc39d0aaa163c28740159c3e2d5a001c04b15f227e40028015015629640018aa5023a24145aa80b3016200fc5a98177016a0e241c28b51169a0f3c6c040b581b2004c04f8c8f0d0a1b8c05a827b05022d0423485f7059105de03980851b160f4c5a8403f954a397c06c8013000a003445586071c9e2d340bb8b4f0312012400d803e83130dec1de83d319c202145a841779156181c0c4803f801a393c5a680d9004e01cc04a8b5107060aea001c9f9002a02ac52c804b15f22d540018027007e12bc5a9403f81322d4403980d90026027c1c48c8f0d0a02d413d8281080e2d02001c9f9009600540558a59053e24145aa80d915f2004c04f80fd01f62d4c5a08281016a1a14350803f02ee359c0018b1f0426138c5a7421386fe1a0201fc013007e323c1c484b316a10826104852904250a7e06c8af90026027c002800b07f6024402380fb182e077c5a081cf050202d434286a11ace3a0a00ace6d073e2d4c072839b169a0e545a7833b073a2d441bc801f013e001422280150d9a) (ReplayFast.packedGroup 6 0x3c2e2af86ea9e1319a467d4f078bc6192a782c1d71ae93c0e1b484029e0310d408c421f800e002c08c4055836e05a410f819c805300a402a4eff83f61a0a77ec0d3019a17bc05643c3874a152402083c307060f1277dc44d08053be604982669dd71534211859c9dbb15fc1e1894108261664043890a9a1307646844eb5885e124c3974cb59aa232d467d4031809a00ac364803108093ab616e883e9cfb17d47584c4f989e18ca644c62f191130b63168c2c9bd704746f54d758c5a39f2615c62d1855351620e8d748d0f01ec3434d3d8a963ad268ec5e71dd533763168edc98cf18a469e48678a76219a2a1c5431a892d060b38b40945718bc63346f38b9a3372376c01d0a1d17fe35686f9050e34742ff46bf94562bba28ec5f11d590b6e37686f30e3a1afc28e82da9c1b008c7064ee780ce2ffa706c01b08553266020892c989f32646274cb984da0c5c16b4c4f84da32e216ecc4f05ba0c647068e918cc620e23bec2570d090b7616e873b0d6e1df43c64e1d891a20d26eec48d08623b9c32242dd989e09b42f283190e761adc6368ddd0f8e0c2477c88350e120b7470e8833093210b474888249df3313c6ee87c7091a0c226eec3191bb9313e627883c9def07440ce405f80be027275ac56b1d691ac62b786b09c47037c7114ee9823e27326eec73b0d6e09aa627c2f9189d32c62e78cb08e1b17346ee451f8c523ba216ec2dd0a36147c38648958946225277ac1cf0ae2095c11c4ef38ae208ea627c5e50b96313a778c49f10813bae2b2849f0ca5313e13683190a2218cc6278eea9ddf073c11d4eed8bea15dc27541eb83d607e429a45018a0217d42b5836d09d10d562a983af06aa00426efc1d31bbd3b7e218862d0bea3b7476f845680a7014c25289a886ab0d541ee4eeb8a2232b2627c72b0a362fec62742d5839a0b52774c57d1a793b9e2da845a8d6b314467d42d58d6a0b520cac5730be20652772cd8109e13b8e29d86309dc309bc15480a517e90dbe1b78348807b00f41e14edf84e20dcc5fe4edd886234ca3bec2f50ef93b6e005811081ab02b406a4ed998a2318276bc55f09ed387670e82dc98231c245fc8c109dab157c6084ed38b1e0462768c3131c1939c60168e709d9f163c0884ecd80ce054a765c52d041d3b262a584d29d8f153c1064d2b9a4234ac2444ec58aca12943254ec38a9e083a760c7351a493afe2aa818e8d831b04254428d851a171a051c0ed01453af61ba85f50aea37da75dc5bf0cb122760e7854f04ae227275cc153006601b2644c5711911332e2b88cca9d6f06dc12f4da9803e36a2381c2e30a69106620c87029d6b13e42ce4eb387520f8268ec1710bb63472611cc2301893ac62c78e6e9d5f0c1c6824ead8ae613a269ec5591a7938de1cc836095a315ec71b492b92562b4408e8a209d57108c2a68ea989163a9e1d683e29d4b15c419c4ea3805e0132750c38d053d3a7e20b84be9d3b09cc2e34e9b88da17bc6bd4d8d88ea3632694c5b71a513a66265855c9d2f0e1414f4d97882e365a74ac5b90b7e187a749c43117de3a462568de09d1f14cc1064e8d8be63792745ce8b096a12c45734e8b97ae12f45774e89862619da268c4d10c3d3a1e05380bc8747102c1d14e8583420442741c3b30e2d017602e809c9d0310c42e34e7f8902147c16c4e7d8afa0ecc29a4e79805a0462561c35d07cd284e561811d142539d60a2815c9ce715f42004e6f83420462736c0230042143a733cd2117f91b6636c85828e5b2fc408481050e59340e1388d029cbf15cc2f884ea9cb715e41ec4e5787320d62727caf312ee04e45274d0383a2340a1ecc3a907b139360eb819b02dd0d9e1f3838f06cd06560ca84ea9c8f0d047234e49910e184c723c39b06b1219e29e853910cd391620b83a907c534e62ef8d389c6b2dfc1df89169c5b149c2ce4d438bca350a714c1331569383e7148c289c13008400d825e9c0f2864491811d1591380e0e1825e92e3292409c89709bdb25a45218139159537ae0918ac89bcf25cc525813915dd299e5338a7302662562533c12f0256268a3b7c76f157a290409c89668edf1dbc533813312ad33de1818cf687b3105c20243cb87960f6429a4ddb868630da6eac5ef08b5374e6aa8d789b9b14e46e948d1823e04844684dbd874a12026d9c02f009136c608f81211189367666281129b2f0ea438b404f8126013a6cac5230a560f726c7c557192134be27d8c698bda13aa36dc00918d1135e1948d688033006436d841089ab175c27d8d2f09aa135c1c7833d0aa60d626c2c01f004605726c1c4f302e213526c0c373002135fe04a82129af3025c0ae4d778aee066c0b78dd509d5325e01d802d07c522761078e5d1a7d226604d82669107227444184931131321e11c8c9704811c5e2be8c868e070ea42a68cbf00560f8a290c3a50a421c0c35f86ef0e2d1bae608842f092a1baa6b9c66b08fd3526016804c8d8b123c3624ce189ea173429c8ce11c1a090c39f8d49041533ce0e88cf29ad307646234d6780be100a051c0a3019d35462a085d1098d34c61d98c3a9a570ee40084d21886e0edc2444d1b875a317268cc3a51a3233ea686cd730545340e0c0816e985715346154c15884a30522d4c49d0b5133f62a78cf183a6082a675c1c70a1d33862af85391c1a13d46d94ccb839e153c29a45d58baa)))) (q (q (ReplayFast.packedGroup 6 0x3b860928ee080a70c9c0294d438b9e350a6e6c5cd1b992fd60928bf4874714f41d14ee783ee1a0a715c13901b2028422380011c553a0618082ff0f05334614a8c0a99730be465c4c39860e0f4a56dc1a319a23c22499c8ed15ca0efc56d4931860a0f4a440c131025a25821c9cbf1075a33144408c9d07220e4c61c83e7097e156c16643ff882e306420183ff1b5d1b0e0ed846486fb0c3c18882e1054f0494153436386c624dc1bf893086c70df41c4893280af023466d806b0752088a000c67f0d86015c000836299bf13143ef4cd980ea19ba1fcc3f900d530ce364804903fe00ba1cbc5290a4a148c1cb8c32923b019c2be832919bd117e2be85f506ea13c4773891d033631ec66180cb08bd1f8e2e987e28bcb181430881a081f303e474042b5885e124c66c41958df21abc2f282bd19620ad42798194931b086c10c8b38930b26344c28217134d0026004800d02313cfe0928303054537660788efd024a0b1a6cec02d1b3a362a6cfc0df01892ef60ec823882cb1564104820f02ca063a26ac5771a5e37fc26a4bb386ee367c06049b1976a24b41df8bb2935b13cc72f49ab977a26b44d883eb13551486312852093f715bc20e8dd8920f27ec483811d154d3cf614182811221167e18e81cd0b3d130613484c089ef157c19284f69e77157c2c24f37847a312411b4ca3874a1baa143c2bd04d20a1a260c4c1194507960f28afc9e6314ec31b4ae9951a0a0c5594ad995222ba42628ad89c23384423e4f2381ce28226bdc5f31af53c860478f209ccb39940ab4f2187220fe42154f1f844e08bc27280349e1308641254f07989234fc0ce4edd8f723ade18f87a29d03358409282989ceb18a4317830c978307bc67a4bbd9cea2f041f68bbc9ceb0fc41f78bba88c70e242088ca708c53996305824a9883071c6204df7813205726f1c0ef1cc93696048869d81f639d233ec69d0cf9354607d8d78845702341158da49a770c643d14d3985be0c3268cc66510bd34060118025058d3306660885e81ff03fc30d82ce99ff1ff417c886499d308ec19c4315862a1ff239bc3a70e6d09460d7808304a13336077815c99831ee4122879a961b09fc1408b0c997b0e941d3881298bf11b425f8c5f011e054a64cc7af048a1e42348c5230d21317e23684bf0d16054c1fc8eb8800b0e6c002450d885e33fa285c50b0a1a009a5e8cbd713760fb45e848758aca3c1a3bcc555030633023b5c7790946127c3b547798ef2129443a4c4b8ab63242609cd2f0aaa13ec266803687ef18b409285c7086e378c00843f387220fdc21583f30a692fa62ac86448b3f159c2cf4bcf883612fa319c547060218ca329c11d1235146e28d8652942710bc39743b9824a18b41dc8e9c923b0ed403184088e6f126c23f45a58e5618da289c5ad0b42169c2d785128b3f1cdc2cf85a517d1167e62c859f0e6d23de18c8b508e6714ec31947078bd21c1a38cc125099a06740dc82a28e2307040c64705824a0aa415281bf1a2d1a4e1db834888f710bc24a85e708f519661d387188c73151466645df860609bc69c8e3318951766680847e8b070c0c34945698c5a3a022b0c03302a5150609282a305360aa21fec1a91c310afe17c8ce8824b0ff47908f310a820afc26085c90fe2158441a81250ad21eaa092c2bf0fe2158441a85b5024a2b443ab8f211e620ff424d857b074e150432c8313182515861fe8f211e62150409285df0bb216dc5f8865f102a20e478c840b0ac2160c784871087fb3c847988541024a17242da8639104a0ff418982f904da33a231cc7f1057f0afc09285dd8cbe20e215fc5dd107a18e479185631e4213d42ec85c919f60afc62f873304861c143c68d5103a60c0c0b882091caa35ac5e782a08c731eac09285b51a7515a62b483a70c711c7e2b58df68d6b153c38f46939e3e33da1e2c53307b90f0e04682271d6d0d3e0a1834e824b049441f42bf89ea158c1228c5e853b284c48e42958e562f8c63e41278a8e0c8c1808cac824b3cc409287ab1e421ad463e41258bba20f479182dd1e6e3c8c79085411a32191c2ec85dd0b72326418988350fe2126424e8ccf19ee20943ab82ed052a0a743c68d97197a20542488d490e661cd41d280410da61a4c1e28127122e23dc09283c301c20afc2628edd0ccd326668c85dd106a1fc424c849d104a1d5c6cb8c5709ae0ca440a8eff06061e342488c989e6f346479b87f102161d5c25184a510663ce674988249e6f0b747914f3582163cbe1928756910b127425188849a333c847918f2f1a323cc42f18f350aca159c4128d970f553c761d48f1c994b329420a4ced8e7233b25fccbf90e113cd635a864a9a333cd47988f21102a346441a4f359e460b74797810b0fe135161d98d449e5f177441e8f2f0ead3cce2af85670f7d3cc62ee883c9e5f3c8c2f18f210b9215041928d349e5b2ee409889ba8ca331443284b3196aa268410c8b309e5704546c581d3041d304e17c8c129e5316dc2da845e9e4f157c3284f25813610aa791c5d910753c862ef8836872b0e540e0850e995f15d46574f1f85ce30ec603818118d5203e318853b101d3c762a68c888e13159424c864a8a2f125428b87089e1b0e9c7864f1b90a213d44264f19907220dc27a883a9e2f15e42004f15814a3c4e01981109e2317bc30f4f0f812e099a786c5650dd5) (ReplayFast.packedGroup 6 0x22f646c812b117922d6040808700f622d259ac10706a12b3e01682e1022124164828ace95f305a40ce4aa581063d8253ac55b041d263e57c898e943f34ec266820c93f3069459a498d83f6013a4c2c505004d08764c68985043a2d6a4dfccf51b7124a60f4811318f629d2482c929023a287a471cb5516ee2ab2461c8e3120a230c09089f891c72a94471812313a5258e7af89bf12c51b6e69086da967b29fc5bf82b11679241608e811f12092e166c98233013928e651c811d128123465c28aac81bb234406e48bf917e253a5c2c90b023a27fa1dcc3b90549278e4f18acc87730ee41504b778242242a590c2df061d087610e8b20966f18ac0d08eb1065a044a15ac5cb05692c9613982a49633369c2024b099bf200421ccc04b05410cfe1cc833e937f04bc4df4b0185be19da50ec271054d276e0d3867283db07f40f648eb93b6048c47549278ea20be43b148d191a2249c08e8a1c9197047c09088ca939b237408e89cc931b26344c242f185e20bfc3fd4935823a24d20b0c043008a058256ecaf1128204845d7404982c20122553caf1175e047c51c49e3954a160456248f18a4e348a476c5231d95233646688ed13bd23367038121023e2332476cdeb11d9037656689e3024623c206dc0db01b922fe08e88be8e431a640a9470d8a721734390870c8af715ec11d4a0794be2dac1598b248097081402549eb8a4e3a3a4e8c9eb13a2275413e89d693cf279c5038a1505022c22548ca9113b525be573896f07e22b724f3ca0704fe09f44f34a91956e0a0454847338ba61cca503cb01140e0a0c5b7407d80fa2a9a555cab703562a4206ecaab138203744ea407d810601f2553c07d010e01fc4754a8f954e2abc09d8a3e8e931d24122874494eb00cc202495592aa3db2531ca8f035606cc58c4a5594aa2ddc53a82b1166d29565c28a63055a29525c2c2af05662c9a594c2af05662ca254dc2af05662a6a4e1c9c312dd0f1629483c495f3020c57c4b61970a276a111c22304c128f61568a3c931f2d8457c40db81c2036a4aac955131e04cc52e4a8d835206bc5464b61810e3da24c5c98b07060e2c5b04aff835606cc57f4b8593a616044f14abf9546160455f4ae999b219ec02c4a8f960606b45c24a0f836e009a4f5cae904fe0a0454749e593d6283c0d689e493d706ac0d989ea9d33264c096895692ab263c4aa42c183660b025b2cd731e452d760fc8e989557038c07080d91481262e5b2838716b901d603a80811315242609282c30c3d01f6555807d010a2422555c8e301022aaa7b5cc7b17fd291e7b5896500ea238a03bc077148e020403d88b0948f23ac03a896e80ef01f404280771179270e523813915cd263e095812f131d036e07380db13852c7e044802695f32c7c57c898a9ee306f40e182a69edf110c6f94f6d92ca28fc09c8aae9ed701f403b88b49393049460f494b93b62724095894a949306bc071824a8d4f0384524424b8d4e092a7b4c07912dd0b6616c878908161e2a16cc57f048a0b647b3c40b0f513d964108cb510353d8e1c780269ec301e403f88b09ebf04cc0958a889493039406c8a489ebb036c07489ca85830e3416042bb8576033a7a8c14f04c538ae2d587b896571554269c5d709a52c8e58e8b4503522c0a58ec1ab035e2bea0d3cb23034e06c40d18b2a834f2c8c58e81a716912c8e0d281b3035e2c8a113c227036e06723a5c32506461d2a6afc3f11c5529461bf8f508297052c6af49fd834606bc5284783940e28544f3878313f93d461f88f508d27046434980109eb70ebc62e4f59885e125c23e4f57839e3d562aa85348e0f2fec5f1826d06321c1a146c12505193d4e2bb8c669ea301d47154e1f837a07d41334df3871a06cc2fc829e9ae7039407480eb13a91d6e3ac8765092a1d6a50dc033007208f24f0c0a11c3d27662bb8d2e91f32c445bc8281144523a66b380269193158408c42d785e235cc16b41e7824604844f041e5883e106c01341e19be607940f081e7121907960f288f88ca7194c4748ac102462762329c653023e2322492c925143604745654f4f83ce3d3626287928a930bd42a4474786460c943a3454983961524290423184621dec29a4b07960e2dac1408a108ca7194c50843b984e206321dbc3b7077123de1c088f69e97006c16345fd8b9a1bd437c84c70bfa05c415c82a29def244c0908ab69193276409088c891cb048c4724e119c2230f2764c1c1038e0a9a676cced0e55384627c8ec88f07078413e878286f707441bd434186820d7269dc1cf1ded1c6e0e181bf041102a604a81f1005e02a235ec0df08ce1c6c6cf45b1828e11622d5c3231a750b6640e82450f4d016e1f7805a85af1d0435e82d70b620b6228dc5b105ad0b6670882d90b56146a7a4c8ab07fd31361d28c4d18153d1e1d583489e8b00b40884f439c1a12fa7a0c1bf058d3cfe0ac815b004d367600d8d9c9e1317bc6f24ea58c5e18b408a45178ace145a2b6c56d1d490eee01d83ba9d6f03240a941c98ac6072228bc5e70a2d1b0e01c86c29a1318bc6844327864e3ada1fcc08f07f110ce1378f3e86df10cc1b74d8f891e363a014c0750051344e0928d12880f049420342a3824a0a8a154c12505510a9609282a48bc304942f04def828637ba379c1250de5072629f81c89aef075c6bb4cb38b9e32ca657c5f5195d)) (q (ReplayFast.packedGroup 6 0x167e7ba85a711f910662b7848b18561cb40e8841889030be42cf8545102903c6240883e815f03c40574481890220e22d2c0ab023112063f882f90e0e14ec17c86368727172c403417b8b4a197c2d2817b07262194429884910fe20bc6f48a12872705ec1c98481101a202c4018cff1736199440844818fea1fcc78687ee872720fc17c84810b4e0e4c41345a785f20c64378448182f6199447e42db8b5a169c2d782db09010e4e24c826d0632347a0bdc83d02f60e4c3fe88130cca1e9468e87f30ff21fbc3f683130bce172c24f85451a6934762b882ed113a1e1a3d2c7f30fda3b643f7477f893e21d21c9c17b0efe1ff41c987f28eff05ec3fe87ed0cca201c3d285cb19a10e4e2a683ad09160e4c21183e3112e1fbc24f8bd082f705ec42586651ee905ee41f877f102619940bd48138ae230ac0eb872c82f70be44098565093e34742a2817b1075347624f82f910ea207a409c2f910261c1c6a7438186320e0468e487590ea31446ab477f8efe1eaa627c2dd0f691dfe0e682f9107e159c3bf45a5907a1fc42d28b9f9072197417c85f115a220ec62787aa97373ad433587351aad29ae5cf8b9b088629aa2d2c5a510963b0442447078e0e1caa7bac2dd11113b063f983190bd23dd22d2c83f107a1fc418c82f90bce3b02288c7070a2216927bac2f91d831c1c395826d0a2218da73fc5d30f8d313e29d85cb189d1ec639d86690f6120162e8880486870d0c1dd4a7d8886110453e419584d2065228dc51b1cfd1cbe21784930e5e19ac7604ed99db2353a7b9c5d319a1189e2e9847a85b7189c16d4dd18bda175c6e84ae190fa2b822fdc5cb0bf6355a7b6c19b18f5388e12e8682969308841994ae7861a0c3c1388181054d24ee0168c4b0425249649d8a31023a2b9a477c6bf0c86079e0f38924919f233c57780e71705233e5b38b8304a22bba0f3c1e711de047c4674b0583b609d40b74aff9c46327a54acaff152a2c140d48b489e7b18b4293852b075a36ca57bce1b0d4e277206ac12501a92a560d88af691e72aec4ef82811529231e4638f3d11e53d5e0e2861e9c2f3bec41e45099eae073c70b45078a12141c013431b863616ac3b246a988021aa42014f6981be03944e34e41842e068c70c4e238a5214b42ce4a9f953e291253cc6050c2203c473049a9935229e40958ad498ff0c9463f4aa5805a2a925eec4430142388a379c4f50de50dae28185ed06d633ba0c1c55503052f161b0835f004a3902262cbc517ba131458a4da1812a1b2467a8da09ec32bbc08f8a369ebf183430085c69a6f02546c546ed803e1bb247fcd3719c5236e48a88db056223fa160c0eb05811f7e2e885d30fbd3d762f081a09e9f066c11d4f2d83722be26a6c5cb1a993c2e1d28f0a9e47010406188dc9e13157c6084efb86021e32727c2c51c9d2dde740879905f61f423c3cb770f0e0c043fd4695837a1a52772c1810a813b7e6aa8cd29db7040c60381810d6129364ba8137149928062c48eda939b280408e890c9203273452548bf917e25ca47ec83f0fea0b74428460b920227d408e8aa084a30944041860a8e3f17d438f48b391fa085c10d88b291fb23f445d4aa39df62a8a76ec5891b293b6e2c985349d970af43e24e8f8622097612d825d004d39ce18f87fa9c5b15bc71684009cdf0b7c0a94e4f8586009a715cc6f0c6a1cac39c8be30e150c763fb831d0f65379e0038eda958715dc75843ab87c60eac561496d87de0fac4b646e98a761ba2110c221045a14d25ffcde71abe2a1c09589ba844709841118bfe9bdb16ac6604d5b9b8a3ae20e3c1c71cf50c562d583151c5532b663d8e7295ef06b40d981a705562bda1d4c3a91e2d32ae655840298c7172c6564b658156356a533ca671bd92cd60818b3496bb06dc631459181c22d9203dc59116b9016e03d805a8727122c1c94acf81622b3a57fc1af15fd386e0708f5c9c0f11b4784436f87620dba2ffc5510bfd28ae1728a2a9bff037c33a43658c5e0d926f5c5f51dc9370e0928ede864f0c9c6f38135025e29da6afc12f0266257a193cf2d15dd0c6e76e832706361ff269dc1530156004269bc1c102dd312e31483071cdd2a8e224840288a311440a94a8d8c5e34da52bc2af055a295a47ec21911f92a2e0d38dff15fd28a6299816f18f525261f583ef12911b6636c84c6926b2f5c49f83bf1791224e5468a8b03562a8a441c50f003a06ec6e1806c90fb24d45144877910621f424c849510ed21f643e849f11251c3e62d870f1e75182e3058156955f3974625802a927324e42c08940810f2bcc557858115cd0216043808501062d8a043caaf010e2b9a55fcabf156d2d7e04e8b5e9a47095412980269477280451d85811461305e5ab8bb10b022e920b6ce5304f205b41054bcb85ca0cd25d7cf45119927a650c8a0b04fa27a25b4c0e114152bee5728a2f023a24e2451c11d11452bc629c853f0f252aa61dc819282d3001c0b48c1685e7023c66d42ef85e60bba552c0a502310f961f2853302de0eba4a5c94b1795291e5b48afb121528e6187830d04020a9a0c1c18309b1274e51c8af092c7258c72742318462332203ac07f00e926de56b89b693872a9452349b7955e2aa44b289d31abe28fa4a5c3f1136d22f64a589c3023a22f25afce1b004d2bee5aa8afb1e9e2d7a5bbc2f505f21e6246cc2730551) (q (ReplayFast.packedGroup 6 0x9143d5442f907e072407880310216190c710842e88bb32f423f442f8cc20b2421f88ef085e21da03ac075116a244a21fca0b1576047448b442f9d9612642f540b7860e042c41f8e2105f602dc1948ccf0b721b142d381e70ca60a1424c86491822209a05bc10b107e198433180b7060e15640e9848f0d8a30e42dc8eaf06260ed641d88390763338441b40b7816e10ba17dc307096a05145f485b91d5d02de2b380b710690a167788828816f32f422e403181e20724018810b060a135c1d8883f076a198c09286c5085e159c17d8285016d0ed625a8145079d02de07881c9060a135c77081070cc217a43318261024a1b146a4810b1186238c6c884b1076a311c6fc852d0a6602dc20043b58ace0bec1898151080602dc0c28af11e321c3a05bc0b70a2d0a1664c824505090bee42282fb109d0ec618281250d8a18bc0e985591812040c0c08d7c8063072401880f085ef24443a18ab2824f3884466406785be16ca020cdf918f500c633186610aea042c317883f024e019c1308041085e00c417b40418aea155c247841707b230d401586aa806320fc2b38031050a010442282fb99462072020c2c9008209143e18817103e0af424a8b4685ef09842f48623059217ac3e5884f0f2221044288c7d196609a42e782fb19321cf439d8f1b0bfe22a45a3843f05ed049e330883f0cc615d4085830703a6156463b8c3707620ed41088127085e040c1948b08824f15d42ac8c37074231dc331810b042a159c266812708bb1bac41941278f96213c4288cb309e63c6c6108e6b09d901061228625008222844868127092a0bec3e4442f8f721ecc3d687af1e161e9a142c79b0f1e328c3c441c981e21fcc031c0631079049e02083a5039103462b7802b197e00c2031c0f100c6117441f80d10cce107423d80f108ba018c41f80d10cce10bc14281270f6a14343d641278bd2159c26088470f1e172c09344c1892a1434646829586021e5a142c667085e17a414a856702161f543c888510646151c63140d181e2117433280d10982019e194806718ae0a1448e44c18cca03c43f58f33098221143ca85e7092a0c0464644c18a76130439d86691df618da260ced509810dae62d836a81a333dc19480d0885f15bc31781d30606153c63b8eda850b2f840db8f0f0e4103462ba85ed19ee31dc081810702a203442788d030a2d034618181d304de133438c84330422120416281e50d21018e031845d01e203441428667083a042c23d82c90c4621243e8886110a61edc15e842f092a31f44578d430e790a16031886481a31994031885d00c62124078845d00c621943e880d10aea179c332872d1daa10bc24a873d0c4609a43138c131a5e0c441308cc7099a22b457e8b57050a1c72313c7b70c4631f43cf873c8bd71f2c15e88508a2f0dc4008429582161eba031c06308ba03c428b8667083a0a5423dc103123a3db438b429581e211740318517052a20fc313847b0e5e17ac31a447b8aea31dc23d46278b96174c3f3447b8f5a1f247b98816852b20fc14a847b0a1a1f8a14ac7a502161ebc42882951aad145e0688665108a19942ba8d190a2e1f8423d45178f4a0dac39d87070cd231dc08585170fd10dae63e87b280c71174078857f0cce018c068c1030652019c48e836b0336201a031c45d0afe199c29d80631096034439786370bd71cac5f184c198fa1eb2068c84b0aea304c3d6853b01a20a5431840d18ba617443f2406381e211742bf86670a7615d431784c106220984740810b00c618dc3958be31daa33045ab800316aa12d42568b530886296460080d11186006c4df803080c715fc13085751932189c00183d91832018c1b8801102a237e2260c57518ee202c60984c10abe328c23d85d30f851306310842f0bd61302310c2ff0fa5130629d86210c6e1cc43e984c110b1202e2ba8c770f4a042c313c6270f5e31f442a4807820e34ec1b88f6a88bb1174401c0f10fe70cb433b47d586021e423cfc4c110ad1e1619187b68e67172c771472f85fe0c043c2465997f21962386c2ff0f9118e66a788148c4f1cec33486271a9e1f52313c6391031145e5f587330f3d11763f9872f0fe603c4313845d1062212c75a866b0e6a33ec42c85df1aca1e6a22ec7f301e2189c22e85170f16209c180870c8a2f0e9c715856506021bac3c7445d99ee0c4c1948517093211746414517904e145c3d447f381e21fae08588348e1b358c21785e7092a33b2313c0f10c4e1c34397c86510923c34417462781e21c3431382ff0f8a1f4c3e48c6f08f5189e078870d0c4e20c43e9872f1095189e71587c50c4e209a386c70d0e5a1e9617f810b0f951c36386872d8216214a386c10b0e1a215408587a50e5a1cec3348d571a4a1faa3d2c10b0cca1e946928f310fd11e963958be30e5b3184420470d821620a2383c73b0cd218dc2a2881c8de32f8c5a845af8aee08f22d3ce5d1b16169600d87208a93020400c42f58b4a3b3216dc3a50a920bd416d40f18fe203c432d85a701e116b627a870c8b4f20fc33082dd10751686331885e85b7168416d459f83ae3d3a1b5c57d06d6066479f40f181e220f2240c5ed0a0a065c725419983321414634441982b23cfc69181991ddd03c6078817b8cbe2e7c3f840f1907e1fc40bd80f1083a106474185a6883319942cf86650832120462745a78cca) (ReplayFast.packedGroup 6 0x2a4c4be82cb11e90d3656f83630706047451341778ce6006436b81771ca20fbc4d941ad836e0f2429a8229189236a40078dd106b9005e6b9807703be0ef46dd8f5b02be06b41a684e309a201dc00b86e11555134614f8ea1070a2f0a1a6c077069a1b84555829e869b0dfc1c28bba835b35cc03b83890e5e134437286df0dc61a8c36386d1069a138c14f89e50e3a0fbc0d68979036626020d6c1ab035a266a38ec79f035606cc58d434d80ee26ac1a68e5107de25244ca8b4f12f50d364a8879f169e0d3458944ef85e21f9c25a84b107b6198469c830d020e0b8c17083110ab61a1c0a68031019211b4106809d1e821a942778dbb0a0631a2277c5031ba222ac27746a5899a21ec62a4687806219841888e750bde031c23685f70d16054c6b782b303ea3c7c0b742b3806210f4094820d00fa37142668eb90c62295434388db0fba047451089f30566272a343c0db07121cbc14f86dd0d12175e2eb868713ee06944f646878dfa234c08e8a3e8baf06bc4fe81a30dfa27ba1edc0310a2a0f6a269c385071a2f0a268c3890822329c39743db80620bc43f385ef018e12c423684b50cc217dc1de843d0252134431781070d4a0f5c1e683db0e3a01140e987eb169a0ca40a782e50d16116c1b68c3f085a330c269816f00961b9c0be84db131e009c06b85d70c4e1a1c4038aec8c4f1f4c22e82ff0bd2189a343c687002e119c37186d10e2a10544058e8a8e2b28ec08f80868d0f3a8414f838917b1175e4c785d716a62eac5d081b10fc1175e38a898f0d0e005c2eb468788ce1b7437186890da21a1c50a86fd14d91a1e3438415131216044d247eb820e040c6fc8d050fcb00441b9c37318851c761eb80310c5e17bc23682130c621c740a782e708b61fac6dc471d8056041c3f446a585e21f9c2688107020600c42f780c7096211b425a86610bee0ef421e81e70d4a156c0e98df5041e05c40de871d0652053c0a884cd1dbe099422d80db1ba234a472184f3101a1f4c3f2882505fe1264429480d80ee079c3e082f70bae005c0d28983165e2a7416588fa8e3b37e46828f5b0022310c19e8dba8d4b00c423686610bde17dc21e8b7701c21f043528329029e05441308077118602743f180dd0c322032352c107020637e4311ccc300220dcc22b45d78fc20a7c1c28b9289a300c417887e708da17bc26884d5805a204a268c2f10fce087c258803108da12d42f784d50ab61344199814f1a82045c22d8347044113462ad821f001217bc4098039007615846fa86a507c203247a085d709a1135625a803105e21f9c23685ef018e198426087c10962079c070821f0bee10f4408857709aa37ec4098033007201dc38e814f022e1a2c22d88ab0b6e205c5f08cd305ee188c3e94817918608ec27180dd0fc706c475047c18f822b1a38ec4b1096a0bc43f380310bde11b40638811102600cc03b8577043e13546fd819903ce198426080e1001217dc21e81290ac2286c0648cd304ce0bdc00f835d0fa61c744e8462381c200c421e81290c461c764f3871d0fc61b82409c21f1ade032c08c4811866609843298ded11851f4e3e287d309321f2a406c1010a051c565658ba9174a305c38a480b823e28c2403c11f14691fae22c84db1a511fa60818df91a76330c6c08f4689a713ec26947e7891e199a281c5031309174e2e98ed68fcb216465a88648fc31f8c3f080e181c2275c0728ac68fc70e241c18b9481c303a40708a168fc30a7c00c8ba907de267a3eeca9f153628f452046218c42232c475427d91ca2752090c9d1023e0484462827d11811f564e2811d11a91f4653482b116591eee10d89828c4328543dd862085af1fc441a8825107e0e9c16b40b7816e1e6a3e1c1c103151f0650b811d12411efe0e88cc28f77047448f47a78af239a45f783b302a212c420247a59ec22eb2178c2f10f8d1e7e55e811d12310bc632d82f08f0b191446685b9005a0bac08c42f185e2053c33b47439572282408e89148e5b3b2c41642f18cba1cb40188677065a0c341788743005a1e14256879185921c3a3c2c5f308b635ec78047438be6031c178830d0cba0b2421782f6818f02fc05e8d61018d0b1e70a82c68e5f0e24233472d8f8e19dc196865b0e5a0c34178865d096a1c3a396c65d05911c8603c8ada8e3b285c1408b0a8e2f1eec7b387be8e1f10bc5b9470783a6156447688f10a6911165d4844514e51b666fe89888d573b2c3ee464981262f046dc4631803a3d2a312c0e51389188e4e881bd043e3ac475f818a8c432b943218ac48bff15c444e45a790763ab43f845a594662bac08e893c8063200c018458590c23ab43fd454786321fba28bc78510c913b664c884e89830bc43e082f90fa11106220844714dd125629c86d888bb1884432442f8f8e0af441d40b786461e02018c0f1039200c421780b702161984331883f050a12541e984c10abe0a1405b85e90c961cf439d86f918da13b41948ccf0b721b1422e87cb10a23c6c65844ed8e7e1bec26083d315e2157c3d584ed1e321612276c2450f19125624784b51a9238840f3442f8392198c0788031016e042c41f842f05be0b8c0a18643050a12545b382611e1e06dc2bb8240892b090c2d7847b09810a1624a8284898321144278f0d1055125624c8495104d10be07882df039200c405b842f00561694109447b8f1a))))) (q (q (q (ReplayFast.packedGroup 6 0xc42f7810705c20b8c0428d6f18be37140fa8e4c810b00c41718e75025203240a681c3010a10fc6808631085502162fb82b90356021404d86071e4a07f41f98d2908e1021615c88bf03be16cc46889c3010a06bc10d820302ad070e01880c905c610942108c150ab607ec21f81c3058d07ee2ad814d019217bc17082e302060ae404281f5141e181c1f28d290c3e2f9422b40858b660834352808483e3005c018817f0d7e0b8c73a800b096e0bc418886610c820b2421f85eb107e1264396841b1d3e107c0f883f308b107c618886410c7a0b840818e75006203240a68453117e07c470f8223141e28a20f8c5b311a2315c10d87aa82ff00c408382e105c639d400584b705e234dc6bf83d5012a3bfc1e383d1082e080475786670bde05fc6ad8d6e82ff00c42f78421019205341da81771b2634a461f845680a305fc028419f83f61ae47ab8ef882af3994479824a813f0bc44668667060e16cc69183148017005c01884bf0016358423682c9085e10fa042c2ad0c15011e2268448801700c400b84bf1ac20bc400584bf08d611bc0498a0f08da1a0c77f8d8b03de07fc0fb866717d20f4c2da85b90d9e05bc0238785075e053c0b088ab1e51011e0068e3b07c1002e0188017097e11b4164800b02a2263c0a7809f09ba00c400b82f1010a0f4c0238be91e52113c01884bf1ac2263c06d846d02520aac1ca81a7167a2a9c1c58e00808f00c425f8d6109a60f4c06d846d087a04a410980470dda2a9c53181570d2e1a6c34486730dfa0e2c3c14085801605440188017097e0c4c26e862908da0bc431e82df1b362a8c0424191898a252a042c83f11fa1f1c1ed849905ad002e00b8031097e358404f802d09ba11bc235846d05e204a40f883d3032200340058103019638ec69d88fd01b62abc58f819f010906461e98e79032231946a482130d8a155c00e86ed0b721e14667852d15f2349a0f8c017006212fc6b0809f09ba11bc235846d05e204a41e2815301b600ac72e8b1f04020c1c0cf88fd0f8e02146cb831511f1021601581df107e225c1ed8215093202147328b66832339e46fc83d3032207c42ac8784878b18f427640c58e5a126441f409f878a13740188017097e11b4178809f059200c40a780c5081e113e6328da70c1e319c199440f87a60aac26843e19b2a13aa062c4bf1ac22bbc1e98d49008e1b144e88f291156363c3e9409f878a05440a7802d09ba18a40188017097e11b46b082f10c7a0b7c6cd8aa31cf20c2c04f81df0402312c22682c90666224c10a80c512de2a443558ab6818b0b2406d898f006210f40948839018a103c1ed43c58062137400b84bf08da13bc1648031097e358457783d3005a11ac236844f02a600ac72e8be91e5222ac3e388391b1e0f1444183e0889f00c425f846d0196113c0a6840308221cb455d44ef89ba18f40168031002e12fc2768153005617d462544ed81961b342258a8d1cf113760188017097e11b4178866689a73ba453844d19542292c1588aba898b0fac1f789b4882325b44b743e193c62afc13f8b60808f2aa40c8801d000e011a1c3c6a715ee037c4e0436386c6134c5ea8387177d0ed6065816f1a76330c1da8348835b238408e89ce810f021c02d81ac876b05bc6c0437388220d8e1c4836286cb34fc43d8236869b22dc4a2811d12cd08d62c88d73069906ae6b981aa818b19bc70c86730d121a6c0628157147d04663078b18808b1f54521401785e200c400b82351cba12d40228667095a190c1b280cb076a053c01681191bf23abc1b98d3a87b71fbc756882c87931c5460b43b5802e352411a4365806217d40188235002e0bc402284ad1cba12d40a986670c8618fc6a482cb05ce0c4c016836485b320c42d0840b10450b2e2fa84d4846b005c1788031096a011433384ad0962190c11a82d901963004310814f029a041c6fc8cc305961f9475742cb85e2199c6fc81071a7623bc01883b51cd6310c2018ccf04c2230c66084ed09320b2a1dacdf91b02310c1a4853305d50b66710801705e2011433384ad0062116411a863f0c8612c425a88ef0c42040c083827906260ca417382d90bea00c417883659ade1de41da883e85b309844618cc109da12641ba82cb85b220aa13cc4591bf2360211ac2f1008a199c31d86430c5212c425a8031046a032c60088ef029e053410f865304f2114c201883f11fa12642a3423585e20114333863b0c7e190c25684b5046a0bc433380310c5217d410f845b10263ac41a38561169223b211ace21008a0bc4333863b0c7e190c31484b5006220442fa8ac2808b005c3308490802f0bc401887e70cc212d423683db1cea0c3418882e3002e01146dc85150402041c08182e105c617bc11a816f0c4508d61658235112d0b2e73780c902ee0b2a1a6c1ab15710b2e27285ef08ae137469441ad92ca16044bb41779a0230c200bc0310a2a00c417887e708da12c433083db061a040c08383110ab612d469c817705c20b8c73a85ef018e10f4094868709de03240a681f519a6005c0b741778bde0ebc66183e106ca115a00bc55b03be17dc1de81ad1b76005c7ad874302be06ac0bb8937145a047457141ab81c6039c4ee417780ee05dc2718363059606ac1a6436387060e2c5e3434d859619c400c869f02f22d3c26283ef129905de03b834d059606ac0bb42cb962a) (ReplayFast.packedGroup 6 0xef42bf82f1006210f409481e10c860c4469c830d05c631dc08581030cca12d425682c91c4201f404384591eb6138c1598a55035602143a18389082a1b5c34685d70ce506ae164883f0bc606ac3cf8a0c83c3068c0c184b5095a38840188459010e079c005859700fa3314332854d077a15fc1788129059204040e2805f1d66141c45541c5859202143a182f71dee070c1c48ca4838709f455941838016068c2c3854d00620f341eb802d198a12d40c180cb029a053c73c809f0fd1060e018800b0346161c25680c5198a060c0d4c62f0b7613520c1c54d1b7217d40c18eb08347002c2b58eea83070ba45e9417997622c3c5cc81e11e9905de10b87ba820b04142b5868482d71f445b54169965a2d2c10c899c82bf06a40d781a315e9054607580e3142d041667384cd02d1038647d89f1023a2a7204fc62f0e05021e70d838680bb1f042fc82f6801700c4005843100ba12ec0a08d8880bb002c018805d02160bc4710808702be0c34330863d06160414392852b1a422fbc66286bf02d611ac23784b71cae2bec0bb809f192a07d40a8843f1a161b3c070872d08220fac43e4177801600c402e810b05e23884043815f06161c94295853313d605dc0a88e670b66058c11c831482ef021c005803100ba042c1788e2102be0c2c39289eb11a22fbc1868cc502d612dc57d82d91a42395c237846b0a5614cc2938b5f13a605dc2c085b31a7e0c720bbcc2105563bbc199416b801600c402e810b05e2388404387250a5614cc2188d89029a053c73385b3062a066c120415f8e4a149c46684bb0282377474d8666810f002c018805d0e4a14ac2998527198a34dc7388d491e7a12fc733801f003a11b40438c070ef20aac2878d26810f0bc4018800b00ba33147388d37097e11b433387251e7a006c00e82d11cce057c6908e57012601cc00f8d4903be397471081050a56042c23c843d0252080431e81830a1e2a54070816b029e0ccc06d8215010e05dc732898a82ef036c54a8e00810f036c56b89b702f219bc1268ad90cf6021a0b5c03100160174690810b0e4a14ac0828cc51ce2397469b84bf1e7a007c23682f10cce18f400e8e671cae35240c1850f01c2114427440e18c5a1134023816b09d50176018800b198a0bc424686671c0e39ac2f780c7038a05dc74d80c9019612b42fb84b1096a11e421e8129021605340a7830d098201dc32981e70f82038414e838508ce1b7433c84a90b560174669825504a6309437081c2838b05dc0058031198a07140ff898d03de07dc60341c58062002c178848d0cce3a6c0a780310016331472e82f1091a199c7038e6b1d36032c2f780c7095a12c425a84310c5a10f4094810b061a13046c58631038a3d7c0b58e53046e0c5458387c6838b03844c785f706c6070c3708ba116a62eac2c08838838703845638ab31be62b320bbc03100163314178848d0cce381c7358e9b0bde031c25685f7096212d421e812916ee0c44070810b1a921f0414e8811029a0e1410a807708ce1b7433d86e111ce00a44b4405d80ee00c4218862d087a017411b817702d60bdc7af81c282f3263c56b8893191e19c437b869f02f22a5c20884a6838737cc06e401783e6081c29a400b8016389400b419787ce365455783d8818b16d42db845a802f03140058017032e1984018843d0bee071425d81c2838b12ec25e8ba314322e9c07281c50dba1cba0f8c145166a34120e2c1290d121bf40a08a70838700c426081450282040c0838278832f10bc00582c900620bc433380c50976005c5b98a0b0246245c0a2814302820b345bc845905f6065c18a41b7904a205441f883518e620f20b0c3e7075e05820cbc36d0aee10620bfc1cf06ca0832062c00b097600c40a0845906ea002c25d80310282116406285ef0cc2116c18683110b8a0b8c0838cc306da3cfc0be819702dd031600581410062031425d84591cea12f400b82f10cce18f4320817f05f606dc7358daf1cf906de178866702fe190431e80c51cea002c178866705f6002425e801707ce0eec0a080310976116416482f10cce002c0a08145002e00c42fa8f531d620c54272815682ff002c17886670c8218f40a08031018a12ec22c8143028a39d40ad8159097a005c185810305c6041c028817f0b5e3c3c0e281b71dd901d653280751bfe2e020d5c5eb107e1964396417f84c205fa028ce6b071e0cf47b1835d06aa13f4028417f806211641f3817f1b02003c1dd8c3e82ff0b2459e821d0e2d0316018800b09760504178815902b60314166415796f229dc1588b38818b07cc60d8d9b005a03142f7845b1ade140c0b781771a510316333863d0bea24ea042c0c50bd5002e7108085001612dc00b8031119a0b2c018800b096e021400b88cd1a6e105c01683c707aa35fc317810303a631740ab814f06520b9422c84db0bea360461f8aa708b60dec2db842d0d8a0bc433385f7001612dc0188017087a04a40bf8ba7143229c41c680a10d7905fe3138f6082af002c0428017119a35fc25b87eb006102167108031010a0b7c69c86410c7a39d417885f515860cca042c00b096e00c400b82f1010a0c2c186866105920b2c2d986bf087e0c542f5883f09321cb417a803b0a3d021600584b70062005c17882e102fe07c47578667010a055c7668c5e82af12dc2f7810717ee032424081e4810b)) (q (ReplayFast.packedGroup 6 0x1dc07083250211038614e87c101c2069474b40d5809e005c32e86010c321834248862d03ce120c0d0848501aa208c41880db19fe044414e804100660efc1f788b881b7344c41c840b08ba010206ac62d1ebe18640f3865d0ed6035419a8653064a249c020876708161d5206ac10f1a260ba4172827508ca194c1a484e30a0a13ec26d818f190e1d1c3a58121118e279c1df829c809f005c32e86010c3218342fb84910c5a013c21e84311bca3a6c0568485005e0444187830d03aa00cc14684e3066a136c0f6823d063601dc11a892b120a241c1c4815f053d013e176865d0c021834248802f009e208c43287770a8a202431b872b17f632e2027c4910c1a180432e802f061a0bb4316848303423d7c06a8111179600cc02740cd81b624ba027c0cd009e059e25184a510d103360668325135103363ac875507021d42027c759093e1d52017c4831519005e248862d005e148c293804f0c32005c6a483990005005e29385230c5a005c6a4404f805e013c248865d1cba18b4348860d0c32180410684831b1606846a48f5f003a006c7a282050866033417282751e0e059c533845d02db0c944d484a51049059e02a81098ec60bfc3a7404f83fe013a017c491090a00bc30086190c1a12443168483034230147af810b1a9204240b682230c1e059c10b422395ce085e26d869282db042c6a4862d002e0e640b64211863e1fc2017c4fb092218343008217005e14b4300860d0c5a120c0168d8b034235247af801d1e8a08442038d98805f18b4751802f186e3a1210bc491041b18b42418acf1ebd065e20b819683ef06bc0fb42078aee167a0ccc5770331080e1048a46840309bc1fb41fd844a2e120fdc27f149107de15c8a8a83eb32d43ae41f383820a8a0f8c2f9100a33ec40741ef81563d120f1c943024622c20f0c1151b0e311a0e1c4cd143a339a0d9c5c301623b4a0d6c7490ebd06a6476820911e2314c0c741a38e9e0af43b0409f8b0e163404f417f843622fa0bbc28119bd049e31683b31ab904760bb86d8820b06b452740e7921e280c08e8ab081b7289408e8ad4818f00d418a40938bd220fa042c32903b2327a03acba307de268202fc1d319e9016e0a281071bf20bac2df8d6e80ab017c0b54041942a247c08e8ac4806b382c0bf403196222d6c0f1892c8007002c00186650591000e0188003006a002c020866302b20212020c041006a0504018800309761164062800b0b2a162c322805509822ddc6ed81f080ab00c400580030b3200d425d8141018a3c443878041896a00d601a800b0006166c0188041024e198c25f846b08de3a3a020c0350016000c2cd8031097e11ac2378e22806b002c00185950b32166c2c58031087a016c33184ad006a30040a6823500ee0104316810b090a130418685350f82060c06e80550bf201d47504041806200d4064800b0cc6000c02080858a023a3a020c035029e053460080310196002c332805b0006166c2c582f10ca6068c22f840500820c5201ac4ad0062116400586630cca016c00185950b16388408081c51cea0c3474783111cde0da412b803480eb06cc4fc405b8006024c6c580310016162c2ca848b095a06a4049805a80bf281c15782ad14a5016e3248db280a3324c5c640038016198c02d800b0006042c260830d018d000e02d800b006210f4001805f028a050c0a0808506220c34171854f041a040c08386a50cca12ec25e815902b60b2422c80c51cb2069c217805106c601d2068cb2914ae2992042c00300b6002c04280c78cca1e42042c4c116ee074c761405f8006016c00582f10062388435f88cd1cea0c4418682e30a9e08340818665059210fc042841d0d6212fc02f817d08de11ac013400380b6002c018802d000605041668e71012212ec25e815908b20314068830d05c20b8c1008103018e01440b78edd09c63baa068c003028200c473884bb08b203140ac84bd01220b340a2805b01a2040c6fc80c681a3002c00182cd0282050c25e8091028a32840828665059213042178a068007016c005857f05e200c409480030c5e036c33280d1062234e4171820103be039c20e8469097e397465540e78592039c591883f119e02145a28abb16f2020c1918e6481a300c402d82f10016036c332800301a20b243d28085038503460688c570a9e33c42668c788387282c55d811f16e5036e05f8d610036362c21184be8007016c00582f1006204a4260830d154a39e400180cb0cca0b2418684c116e6036c2bf8ac9175a094404281df01a1058651b8123127d039e0b080e716d1058655d80e313bd031e021805102c102762f780c680b70274246800b0cca0bc404e8e210252002c02d810b0982070c18682c9096a0716217818283870c34242862d0afe35246c58e7103be332c00d8631017e0714256823503850716199831516d5070e199883f0b562b041288b4a83570efc23141a38592079c042818385ee36c40e1409d80b6002c331849080b7002c2bf82f1006204a41de854d0346161c2cb818303c2032c0648c01029a053c0a08e131386027465f850b0cc633142568235038a0c4418682e303be3d6c5af820d02c60de40d58085069a016c59389051c822d0a02dc41507de1b5433d805b1cc622cc48141ab835620fc3e7885110c217a469641c5838a079a0f0c00b0346165c0c185870a9a) (q (ReplayFast.packedGroup 6 0x3b3c2ce84f909be3d7203ec0331cba01f41878111014a04140f3407d892239741d9862d021a033c1768b7717ea049403e84a3013f1e3c180884880fb0fa42bf809f03ce085468487011b2216542c68e1101ae01f41b181a7049e104c5b140cf819e04162518832819f1244086883b1cba15bc1d983e90c5a027c68485370b2a152c2c685e1107a07646a68313047230f40bc84e7005d027e2bf8cdb0d02006c0398d91019e079c04389251642027c0668363020a104c0d889cd151d07f644d8497113d07ee442875a83e30a141ef41e38cca002a038ce5d00e21c8c76141c58abe194479841958be219dc2038313032a1f220b6c49d0dd101562f48c8a802f127444a400b80aa002c71c8491002e042c0788d7b0ccd005e00b800b00aa38e42488483014a38847198757107605b408880330ede258c2fc80e781ce25c4099812f12b905b6333812d824a09bc60f40e7950a2bb2070c2dd0ea502b6798816d1dc5015641c8251002e002c2488e391d36388402a80ad1092128c41080c3150229ec5448581077e297460288de815b124471c8e9b0c8e018c3b140558c8e018c2488055015a1cac5f1875701ab0c945a840ad9e621e1c59581f080ab09bc092862d090617b42e3400b9072124402a810b0016370c078405d83c6079a02ac491002e0354316866700aa10c46bd85f300ba049420380ad0e5207bc08880d70eae00cc33b8331042a397c11280e1061e1e1c02040e183be184c78c807706c60374073828d07fa2a644c081331635017606a86670cee035416482350922005c33380551af610f40e2830d098207bc39480dd00ba060c00d80e080ab035433380550ced0416082813b025a2bca02ac01701aa12440fd8055024a199c31686550662098c6f3833b034200447a280330eae258c45e858112aa089472f41a5861e1e1c5334055861a0b24260820504c6379c0d281fd14ce01041138054840b098c0d281fd14ce08ac02041fb81aa124433381fb0cee09bc09286670c5a195424185c683f7035400b86670cee071624884850906199c31686570caa0b9469c832b0b8e17846298b771a920984020c041046e037206ac0d51071057e17c87f681ab197441f849101aa3a6c2f780170c5a094c094815f024a3c440568cd482bf094c094849101aa3a6c21e80170cba02ac66a8729046a3c44010801b0b92362c1068205030612940af80dd0bee0cd419c82e7042a03845bb81c503be35d43488e3100fa230c2c081fb11962d82070c0410b02230c1158b5d01c1083669c8c9b09ee20bc4108325041907160e2882e84a7124406a8e9b0bde005c3168253024a24247888dc31bb1094e001875681c301dc07040d59072197403184910c5a088c06a848304a20934125832506760cd4329802d1e8a1794592424d84c60bb4683824d1092128c63f40d58446005c06a82518cba20fa06ac0d5040a128c42484a30e1a0936798872b064a1bc206ac3111656035441e42238cba088a125c26f1be2344a11ec5ed080d08de2c088c28447018c3ab420583ce30141e441c585fe1f1a06ac7df09ed005e248801701aa38e4090c4311b11035600b80d5092218b40e28e21024a088c44382050af20ecc40184051e2a12440908e20840b124403d84911c4238e42418d91003630742f88677080e2c8410242239cda17c414c41c581aa199a0b6c2f90725035600b8e3909223a6c06d84910c5a005c30686011d0e05b406a8601038905b6248862d002e1834300829900363a1c32e8e390446120c60e8f5f051e2f2c3ab8a6702da33fa111c4910c5a18343008e87038b120c20340178922005c0e28dc30015085e7648c24838b124403dc10b01e1005e248807b0862005c31682171d1a35ec27181c50cee195c19880ab0e5204447678e6d007200cc2aa8be10af5071624281c50ced085e00b8666841b102c48241e3826a04f40f141ff9002102c3ff41e383c625a20fece5d03de299a066c9a91b9203320e2c62d0cae19541728c3b03fe171a03dc0170cce124402681c503fa120c33b8263010e0cec09286670c5a195c32a83310b8e068410a82731e8a3b3c0198077041a0a840c181c100f6132c46183b90a1e06bc0ef83791c3108360928d71051633ac68582058f0e299c3ab41fd838a049400b804d0cce1244316830f03be221c3768e6d0be215cc33b8e61010e0cc410a81cf090612146c580d5183e07b460e828900fa08ec0fe83790eae25543b781af1c31071600b804d092218b418684c10592098c0d28a671b9207120ffc4c90bc1069616481a316ea2db45b88a0516de297c1c18bdc809b199c248804d024309bc24189c8809b199c248862d0242321408782c90906121402681e7030606942bc840519b61bb433b8d3105ca132460f41a58346098c654872d14ce12843868848809b01346c581d30dda15cc7aa41219602199a00bc491002e04846e180028243005c06dc65d00c5005e24880170c02183406a83b30c5a043c2418f5f04ea11941b8834881ab18b40d08111007200cc027c691024d005e00b8491009e035431686010c1a3a6c05685691bca10f430c82350cba17dc0c18121104620c406d8cff0082138c20680e08243060c21e82350bee048408884e3006601dc0708927066a057e19286528243060c21e82350bee18b46898efd05ca006c32984e30d42) (ReplayFast.packedGroup 6 0x7362ad853503aa1efa0e2c83d0a7619dc18985f115a207140e482f90f4e14543d58835102a158c0e685130a4107462ad8dca838b1fcc3f8416f83b605ba0decd991ebd069e0e886b50ae21aec2a782571dde058c10541a5877e15220cac03314cd060e377873f0e1505ee29d85cb05f20b520bcc20911da23c4284411b823621520b6c0ab0282343a0b3c1a11cf1057e2368f10825b002c25f4105817e1afa05ec0bd0eb503762ba8454819f0c0c68940cd895a002a00bc167002d02b60928d0c813f153c61b407780ee1da4249877080f710d40cd8cac80ef125c24d8868809b17bc66184068017013470e800a809b002c32d804d00ee002a026c07b0b4e01340058003060a135c33183a5107e1eac79986eb106631f439d8c6d0bea101c2168dbc80f71984005404d8016196c005804d00ef123c40a404d8016123441f804d106901766c88d12809b1d5c1d2849d08fe19ac3a085a2808b00740de8f2a801712c4005404194d61104222401790961284418400d811e3072005c00d0016122c41a400d907a0034020817b0082005c00689270cbe197402287510e561ce45fd8e890a35010600687f30081011631a8f31111901063ab8017907a003400580170082197c41c80ad0e562fec65c87f08083011432f80410e6e19ac41d88390e6a1cca022c48b008a197c41988390a760ad441d4045808a125c413857918ee027c09488471aae1cc421d8194808b011441385791cb631dc026809f0f3a18dc398872b0e7211f4444842d032901167ac88250cd6396c39a8045009b18ac1d48553045e0b9c33b404599f620da00bc65d001b20f4005848b106a20fc00b800d008a0f6c71582f90fe10116026883b0b960114001805d0e7619a467d86330f1a177c41b405d8bc61c244124045808a1cec3348cfb1a4a355c3ae874f0bbe033a022c5e30e121d52006c00d0a2a002a00bc83f001a002c2458045002d015618c88f6808b20d424c80418a2a209200bc00b0916003441f8665002e01040228055109d0106374815f0081005e005848b002e20d202acf310e562f8c02a40178c5e002c245800d107e199400b85ef0dd20104176830105fe1e543e6875f04de101c77281071985010671585151055005e00b8041093a20d2020c041109e011410881c4808b0be43fa4041981e05b43fb4017802e1274252851510d5005e020801705fe1f2c0b687cc808318bc09485ef024a09bc2038435002e0bb40f4854119860ebc01681e71c7238f434584fb0e22136c62e4017802e0c940e2884e802f19b42d1400d8016122c03180410cce003402288530eea005c43088490bc63c3460885190ace17643db8e731e3a20ba022c83500ba1dcc2868758801b018c3b2886510c6011403b872b0e72003442a40778c6633ec6ab879b10b233fc2ef845c80bb069c41d40458b96223a020c00b09161994022886510a6010442e40458cca018c41f8835008a1d7c026c49d1a9501160b6875680833c24424400d9eb2222a005c00b00ba12447358e8d00f60174248865d0cbe002c735848509063c5c006804d06760d6400f80230736362c60e872900ee021c0208105061a130471381e701ba060c3e08f6f008901061878787034a01043af404d80160174248865d090639ac746865f001a013428e400d83c604b400640718276290202ec49100ba000c6e1806280bb002c735849100ba17d46f2405d8016017406684910eca39ac33389fb00e20812098c5710ef9046e19187ae820b0cec724835e8083352419d8359003e00941cd82670081033602e800b092239ac703822280bb1244066800b1cd627ec3168129090a046c082833b06b20d7c00f80231b16307439481a51996392419b830d00b9041600580cd0922121431681050a9e074c2b58534820b124473589fb0cca041208dc4911cd627ec332812903c638846c8802306c2177c08240bd825207ec42a84971095017602e8652801b02f405f800d02f1033600580cd092239ac1a5885d10422194333855f1c0e21242f384a30c961cfc36983a3026220ba00bc01703f90336333811b001612447358e07041a20fc248862d1cd604a4242833b06b2007c3548129066a0c9413181670199083609481e3867636440bcc02306b1046e333800b023620e42488e6b1c0e20fc24181791cfe13da0bcc62f025209341254131876615d4200411b8c5e3884092823d0b7a391c14d861e80a704c4530400b80a6197c005407d871a19f2029c0530006018c6e1849080a7002c0f1807d041a12440298071844a033a029c83d05da0be441f80530f0e0e4c3f683350bfe33443d14053821e12140bc82ed021a043c17f83010c5a3a4c113854f03a6046c665856d00e2311c3e280530f41089e3c58789094a15141928d4c82f3043417f81790f9e153c0e9811b0ada33da106c757107a078c03e84910c721cac5f1883f1076178c7628f38834f12742f185cb17ce16a203ec1e30016124403e81a7041a1d9410282258a9e249c0848cf70ada160a106c07d03c620fc41d883d0b96178c4128ec50e7619a46058814834f01f40f181a70eca033c102c7550ec61d643bf8760834f01f40f181059c2e04120bcc29510c1041641d883f104a129443a883c80fb01f43ab40cf8e8a0c043b1407d8016078c24889fb1a8a15bc1d9862d107e01f42a78c810782)))) (q (q (ReplayFast.packedGroup 6 0x1b6c69c816d006a067474d883901a2287c3488377006220c43b68f310e562f8c06a8754833b07a40ce80d081c703ac0718a3282ef253c4d7897f02ee26f20e7c00304f906f65dc8139134d05e60e7820f0a4a05e20d4cb0d16060a0c5b9411f9c4212445b28bff0e9a2cc40d4811f12e62a8410c8aac835327fc4fa8219129d05c65b28bfe827f03ec7a04077827e00fc048814500ee0ce473881d31caa36944dc8d13096a15dc25e809102ba03f4616817107a6374469e866680ef04fc0a2803f096a1b6c25e809102ba03f406b8da51372344c6c28e710ab60ef40a481d31caa18bc30a802d03be321411b86570caa197426683cb1a362cdc0b884cf018a030403b81bd03522d9a0dec961130e0ac44cc41a980f20d8c4ed86d70e4206a41b983ed07de2cea0d4cb3f031e2c9a03bc0771069063e0d1872d093617aa09fc03f19ee00b47388d050b8a09dc0018bf1022500fe1048ddf11da0ad409f803f021a043c30b8603040208ca01fc28f027e00fc15a846d01b500fe6ef81d314ea04fc71b803f03c612dc13c403f807e0ad409f846d017904fe09f81d31bbe08245a082eb031e05140de82b5007e29d414788f111da18bc34e8d85011610146f881e3085a1b6c1ad81a903ea08bc13cc935102908be1178835093a1da2117c499106907d642c88551122208c2e88c4c8353063c0e98ddf041204fc5a082eb028a361415a862f1be218140de88f111da1a740458405057632740b184f0831f06f4096413f837a0ad40c7813f0259063e1048df919ee063c682413f828a04fa0c7c1a903823a5209fc13f02fb26e46894171802a08ba09fcddf0412074c53a88ed1d860ad40f18bc5055606f401f8171051e23c40c784891a421c9415d85bd1a5205f46c28ce3027e2eca0c7c1e3107a063c2798c68831f07d47b28cb5126a216424e884c827f078c0aa8171002a063c0f4834f09122fbc69484f304f204fc42e4279996a20da09fc8650ec621242af813e847b1f5c43688710ba621ca0dec4bd037a0ad44768ddf041209e46948c69047a0aaa13cc20900161c6c13c88cc84670aac63441bd8412074c76182b51bbe07041ce85ed11da18bc30681bd0b8a0bac0d08233020e0ca42668ce3068a00440c08002846718bc15a8ddf0412074c76185ed11e229d430681bd0b8a06841758619058e060468982bb087608cc70680ba858f0ad46ef820903820e740e98ec30bda29d401f81bd0b8a0bac47682ab035223fc79082bd840e0ce213fca3704fe2e0a0dec1c10c5e101c0de42bb821e11942418d2085732dd452f813913210ad60e98ec3007e0a3c333403f91da0ad432a88ed056a074c761865d065a08246ef8c85099a00fc6c280150a1e397a01fc8ed056a074c32e81e304120c4c64284cd041e18bc15c80f9025a26b456e81c1007d0ae60f1806683eb07d43b142b59d763412159cdf91bcd0ab66fc8d21002109361268a6085432e34538813713410a7e11a8488853b0c6413685e90a210a5e1ba800508b101be037856f1991004e14b807900250a5e4c4807f117105fe033817f11a1019e03388cc852b3a94767420186060802143c5cf050d07362e081cc8213000c084428f8c5e1c1a0fdc53103f508ce64d8c7903760dd40028575081208cc0ce85f50e4e006c601428d83d61422054c0a91b41015e01980568517026c6194157940a284415789c481a303440ab425384a2094c091892f117604e446b4289827604f44ac41c58ab618ac32f8e5b051207146e4428983c63912142c27303aa3b9466142818b76170422d41478116051c666427d8c62057213cc29719c909562f685f508ed094e51289c70272251a128cb8f14d204e44ce424f9ee2099a126cb7b0272264a125c10f011109262038334848f38346fb4235895608d2122c439002108de2bc8c76846b12cc005423184ae073c763422f83d2063a113c0051bc105d60ba8e90842338246bc41758cb608bc26181750cc208441138559060e000c022c1d3180e07a4022818e845f05d418381e307a620da113c20502eb196c41f8175044e198441b81e307a610bc1648835000634443ab8f2f093a2dea113c1e7106e05d60ba865b107d05d629c88350cc220ec2f185cd09ea089c79d87130dea131c11787c702ea1e32117c30504de17f2113c83b0bc614e43c68247048a09243d582270f8e0c141378d690de63b42113c4f50b9a178c2af81750a8637342d684950dfe03ac1c48be31daa19d20b0c1611759089608784648447019c45f813d0d7d084641f85a7107608442dc8eaf0626176c18381d30ab20ec2108c3070d890836236812c8417023c118420583c60c220fec215067100161ba800483f714b4294808f1991033625780cc81e711b407982ba83cf24c40f1c4b1096a12b409641979e92065a05cc3af1b59029e05380b883b703e415241c3825e25aa0c8c389082502c62a98ea6811b186467c408981620d44088403183222f42002c5f508c215d463c8c9b037613cc1cf846d08de00140f280270cbe32ec2008d6700c2022404685270a5e32bc2668a1f0cc612b42db85c51cf600c407c81c280630ce401882ed18ea0bba018c093107617ec3cc85170061001664d839f18f206ec2ba846d183211bc6a381e511d2009c2008403000a149c0308caf099a16dc26c41c5838a20e20eac1251d39) (q (ReplayFast.packedGroup 6 0x4b4256872518d638fc68381a71a92019a044c055025a12b4044414b94c22ad40978b7a811304b43168e3f01121d5c069cbff1b92034c2d980e182762402044c72500763484044812519b900f601e852703c61c9201ec03d0296015621884bb1b1100f60a58cc5087a078c5f781211c7e12dc01e81e301a211e402a8823081621ca02acafb14fe2f5c5728a2f1cba27846af86c0807b078c0a58d2102421c94662833f096e38fc01d862d02a200f402a815501c22ffc6e489330d7e04bc4804155800604941398cdc80ab042c0f1862d00aa1d5a01ec15103c62fbc0a58121096e38fc39283a11d36331401e810b10de1dcc20584a517ad01561928bff1b92019a01ec57f01a2199c0f1803d06321fe201ec5e90a7a316c39f86d300aa07fc01e8afa80ab17a462d873b0d6e015413582ed1b461f3a0a8ccc51029052e2bf812b03c6047a095c1e30e4a10c4091c0030bea0eda08fccc517de05b46d58f430e5104762368dd481a3034432f865b023a20f441c87f104da047c33b8313065e05ec3d5411f81a2196c41e87f10eae0c5c08e85cb04da197c41c853b057d02b61388d0303020a8c0dc80ac823b197441d4119823a05a207cc3270ead03de131810080a73a64095805281a3034433b40e784de1c12068c1e3065a034432a8757065a0cac189862b01ce2ffc076c26316b202ac3948d9d00cd039e35982f300ce03e409640d18cbe0cac1968dd301da039c0a5865d002a345c6c284bd03c6196c71282df00ee0b3406881510e5a05840188c9d031d0346196865f0656374c16f8077059a05b40f186db01da039c0a5865d002a345c6c284bb097a195422d837701a200c439640d183c6196c06840ed8cba0cb400a8d170caa18ac09280ec81cf197432a80e7065a049400a8d170c5603b66e782df1a25039e00c832b065a197400a8d17097a195c32f81e30cb618ac00d8d5501da0f643488db301ce0c4421780d081db0cac00d832d19b5039e32f865b038a0cac32b80191aaa039a075c0ef0031039e196832b05be01dc01f8e5d1a6e115408c84cd023d034e71086be817f197419a40b586ce39aa03fc19b002101f6301861b03b500a60d8807f00fa00a2051c57d0b1d009e3dc80270bd20dac62c85650f52107404187ad094602fc3ab408386ea001475e840308b2370409640279e4e354c3278c830f661ed42f387a909fe1eb2012c025003a3b240138c4103e501ae25e85930b2e166c32f805d0cca12dc13d80b51a26034c051806f0eae1dbc073896312aa17e443188470582128c041806a80df18bc3bd808f191201ba069c65f00ba02fe3318062816b197c02e866300c612c420e84bd19ae003403ccbff0ead01ae03c897480bb197c2c4859700ba135c0698ee080bb18bc02e85930b3616241378c4700d6082c21380b519d1017605f81d906720172071c00b0e49017603580e30cca0b3c02e40e3817e005403580bf0e5212dc3ab81d903f6002c19340bf80d6040c213805d037e2fd2054c03307f21162035c01b04de049431785890b36165c2c980a901ee0aa420e80bf0b1e034c26b806b0476058c6618d3281a7133469340bf83b23cb469340a98b26162425b826f024a18bc68982a301da02a405f85890b2e166c77540bf8b2e166c2c4803f08b239ac7088d26816b06e40da82a28143026c6eb409981f6073a03accc5076618b4245855317e232441ff841707c6348401680b306ae372c1aa80b503ae1aca02cc49b093a20c200cc003096a00640ae8d85002a0fec0e78d7900b22e0c712815500063a2c25a84bb17b60e24075893f16ce06bc04589bb19b219ec0b08d071772086c014813702da2a1a02cc003096a12ec0ae8099011601cc0e78d7900ea389402c816d024501660018d79039e361400a83fb02ba01cc0458099017e12ec25a80751c4a02840b6843d02ca034c0d18a0b16fe245c5a286fd0d1e19fc4cb83ef04360162069ca6514b623744af8a7f1506038c0d7821b02d5028600180d3024602840b2c13d0276257a050c16514162dfc4cb8917170229941f78e630142110c5f98d9e82cb000c0d14123944629dc5db8b79134e2ed47b48b5b014204e42218389035e308a03ac003003202fc0ae8d85002a0fec0e78d79000612d425d8099011600546c28e250db6341c09181650cc6067403a41658cce0f4c0b286ed06ba064c1018177198212940d64177840e0cd41128174824705dc505891702462dca0bbc0030db601cc07181770afe198c0ce8b5517462e9c0d7819082ef038c33383d302ca1bb40c981f702f20d740bb836303fa2ba200cc00302ba026404580731b0a00541fd81cf1af212ec25a865b1c4a1b6c0a880e30cee34e40ce816116aa248c5d189a1174e06bc1f78389034a00640c48b9682f3242c49e89411272216a0abc13d034505460688d390ced03460ce8b72817f197405f84bb0006057404c808b1b0a00541fd81cf1af2034425a800302ae0ce410a8661033a2dcc0b08b5502a206bc5d389a112462e8c0b5c38907de2ba20abc003002a19840ce816d02d62e340bc8df903160a84001874f0352055a0bcc003196d05ae01f820902f20c54266816a833b2ddc01f84c081a3073c0688661096a2e0c69c816d17720abc54340d58ab60eaa068c4b505da000c0ae80990116361400a83fb039e35e433086650622) (ReplayFast.packedGroup 6 0x20e20e3c54f1071070e2a68838838315fc13041bd8afe2f820c7c2571071046e2118838816f107441c40ad885220e2041c25b107101ee12c8838808315fc02040278b3a20e2002c0270cca0012013c1c1031e00143238083004e042c03180b702360c04715807b0f51009e041818f0c8e1ed43c085cb0c66314401340838c8e000c1378125000a18bc1818043015a020c03180470e3d00160688063037a000c0c78cf70f020c0406887b902161ebc71587a9000a050414b41bd81a220e418981c1031e1ec40134189837a07040c4849d0ead06f60de81c181a21ee20dec75709461ef2008c275002105a620d8168835710e414f409385da024a0cfc10b049500be09d802e832f18b40d04081810206aa03ac48b00ea065a0cec061083e1a42071c46d01c5058e115803e82ab058c2fa862280cb0704582405d80ca01720a8c61d038d04be0de8a76823f04ec0978ad2809707ac025803e82330c0c021808281f300f40314083825a01ac08f4025804a2422026c04d0bde020a06fc435075e073203dc41d00f503562bf811e815f107409640838c5e0c0c0aa407b80f6020a028c051150629f4543405180a22f6c2238bcc80a329f468a4043828a33da017c1390385005e01e80db002d00a6316824503a9005e0178043002e186c30886050052002c16182c5025a18b460a829901a2014419a8cb71a6e16ca028c3031a6e00fa021c61b0c2218140178029001618b401e80af05860b140288c1503ca03543648043119a0b7c00680f881ab18b414c40518c3600a409640438016034419a8cb7032a062c5c640178c3600bc01486650586005c44c812c802f186c01780290cca0b0c00b8265013604b200bc61b0c22181401780290016199416182c50c5a348c06a8e67179e005c1d6855b182a311475483dd033e1b9c021835311b1005e01782c50c3618443028029001619940688017045a33dc65b8050802f186c014800b097e005c3ab40518c5a3114028819f0b65005e302802f0c5a00f430d8029001603441628c450516005c35f40d5805e1814316800f000e340c0ea8229090e07b40a84029805218140178487076d00a606a8029096a184401782c5001e18b406f8efd0c3230a46fb8d850116024415982910d961d5c1f380d102320c944118165126904661f3811881ab00a406f8c291aa2034404582bc8073034419a4029896a0354316802f058a184406f8efd0586181430d861901a219947878d21091206846e78dbf059a08942e28111017e32dc0ca818b00723cdc38c82530051035606f802f0c32184c06884bd1a4212246148d85044a0d0404880d5017e32dc08cc9b11029037e25a8e670c0a00bc16282c31b6e18442b480da80530464534899d12362e2c5c88029169500be017810b01bd024e049819c838b024c11e41bf812607220ddc09308b9036e04980da836f024c2c241b5812606da0d8c0930981018e0498062835f024c5bb41ad812628e20d4c0931641069e049837c834b024c43341a38126331a08fc093023d0656049830e8327024c3cc4191812620820c7c0930f6d05be0498878827f024c3fd4109812620ba069c09310c90106049855c805f037c02082df01be1d5c020862d0c0a1844149802f151a10c453c86311852034a06fc093061a0102053c0930619004613b80108133065408840418132181431686110342078c02080a700062eba020c1e30c22181431681a1021e0ab40858cd701be04fc68086110c361c04302862d03421994087861905ca37c42b48437090e00440b180c102de04b40208d7f11990106049803f1b922ffc08480410ee105be31881bf1dbe099c0fc822081bf199431686050c2218c40f181a102de063c1728b5d01be37c20c7c10f055905be0f18c2f0c62042c614818f05ce05ba0c7c10b1852181431686110342043c6fc8011086e37c4174816f9caa233206fc5c5087210dc087816f0021036606f8a6f01b2285a06fc0df0c49062e0498786831300f441a4005852e001463c8c9b019204b40dd81e4830306a44f4417b81260c420bcc58b0b2a163a0bbc09310a501ee1138c7906ea01ea0bac0931c2d05ae2db845909c63c420b4c46b06d216c4781415d805a084c6b58b2482af07a408980ab1add0136083804c82ab003c003828482a309c4772412b824a28ac67b4123886234aa029c0531482259c09b8ab4824338d45be40c3848a2fb2049c663107204840ba80d1107e048404980c31e6a316a061c1e302460f4c17685db0aa205440688661107e04ac049873d0d5e05543e7884704d2000c3ab8325018610bc15b41558e7a1f1c37c86ad1962360c14341238246055441b412381a220fc090809318b60c943ab810b024505560a8866110761cf437c85d50f8d054609581210cc20344049883f03c604941028305079e09bc0f386c515e23d441898c5b02aa1bcc3cb881f108e3c2c0a8885082ab1e4c421881b1e1621340a8c10b1a923c8c3ab412b807a048e0ba812181a219842d3411f81a2199a02ec36f002100f601e84b1096e12f4090812b023e19940718cc516b21dec055852b0a4e34dc14a812300ba088c3ab412399ae2d6445f86bf087e055c076403d886200f40f181230e4900f601e816d011336ac096403d886200f402ac1e317d900f602a803d107101560448313198a197c19a833900aa))) (q (ReplayFast.packedGroup 6 0x25c0a4869d04560ae42178145002a002c10381e68017051404b81490456005c11982090016003200bc0d1031e0ce2006c145000e07a404b869d045605243ab82b91af203f4189824304660344104822d001a07c459982b114e500360688dd5018a057c4ec883f01be13cc0d28f3b0df620d40c181c480171d5c0058691046a268453881391759002e7528dc7000e00e44ec8044800f078c06880f9001612f4006800b000e079c0e18bf10462325c21c82cd00d60442003c0070016034400b8de7014e0d3c19a8028802f002c7388d851a420d64006801703ce383c217806e802f001c005803d1bc626e41a7800d03ce00a416f80e6801b00340058017007a001c06a81e31bc60d3c05f8028802f002c0068d850046001c11d810f007a378c1a780d503c6005c25d8d2100220ddc01882df005100c64dc8e711bc60d3c152803100a205840b787d905fe03ba014c0d70ead008e006810f0016361400a80d517e20eb424585b70b7a10dc25e8041002e02440b980490c3e374473b400d81aa00f406d400b807a034407c800b0046001c60e800d003e006c09681e708ed002e07c80070046003409680330016379c19d80390052180c06a404197e2122c058834107cd002e07c81e3000e008c006812d0d761d5c0058e3f0d7e019c09d81351495008e06880f90eae002c007c1e317fd002e13180d101f1001e005800701a9002e06880f9007a07e4005801b19b6010478281d70046003c102819b018216f402a404183f200cc0f18d210185002e0fc8205016e001c0f18dbf17de381425f40078766013c07180db0eae002c09280071c7e11d43168699095a12dc3018bed032e03742e280331b923c4c034807d00c20b7c35f8189023e0c8453b400b800e0334027800b000e037401c810b021e01a4030862d1b9238fc23a87570072041403383210311002e25b8007809e002c32e812d07663484071800717fa08943ab813f04c60cd40124007809e0ecc071800701b6379a003c00700ca013c0058bed002e16f41d9812d0356105c0f381dd04023744020812680cb013c0058bed002e34a409683b31a422f3c07180391c42089408580f7083e07946c9806480d311cc0cc8068809f12f432e804f007203e419d8de701ba00cc2f68028809f042c0798075021e04341d9862d097a12d400b8d2117da0774112819f0b7a013c0458def0d5215f403f8b051ba235dc041828c80eb03fc0f382250d8609bc4dc8075097a005c09782a7030a013c0208d751bdd03fe25a8d2081e712e407e8dbf01b901be0908814804b009403740ed96ea2dac09d8a5e81d70db4677409f81e612fa017c3db106a20fc71581b6804b0424017895b02662912010c5bd0b8a0084012407183ce01aa037c123135101ae037806b000501be075806b059210bc04f862f01da01bc21782c90eae01c46e48def01aa12f411481fd026207ac155408984c602ac01e811280df027c035842f059203ac076814701aa071c037808881db1d5c076816d01fe38a44c940ff827a04d44b340ed849a04f409d895680e3052c09a807081d7078c03580030eae0c4c164842f013e03fc4cb813914ca03ac07640ff80d6000c041409f80d610bc16481e31705020e16f862f1b92058a03bc1f100ee1e92035c1d30c5e0c0c62380d5038e01ac041821b19e604ac07f8dc90232027c0f98347026e0924270823c8233074c1818203188d03fe06a8303010607d40c380fe810703541818083031e04dc07fc11901fe38fc689413783a60c0c62385dd067104be181804300ee03d66a88d7901ea344a091c8811499020616f806a80ff0dc403f40398102000c01c40ef974e248c5ce8a191342294453840d7825e05944dd8137150d029e6f180ab02450266128828914e604dc4d140818132000c19d8115014e06c46c280190976034406b80ef02ea01d47388359097a0fa465b8b8f17162e24534891b170e110c0404175814e026400181b1003203bc0688757069e32dc1284099814e000c7528757036202640f78dc914cd026604c80a703c6233204cc1b1014e000c3ab8c01014a026209fc1151e261dec0d54109805e04d409e895281a7034408480d30666070423d878d060205d2069c7570212034c06881bf08be00f4194853b0ffa1fd463887ee8213034c3ab8109065204fa084c757037e035423681e303460704084817505da05140968d7f11c505d60f182df16a904260c5819516a9034e0ba80d101a6064c0e5853f02ea0b4c06883130eae157c07c8177032204241d3818b0c99064607c81770abe091416d8190848b0b4c6cb83328327064c0bac0d1107e05d414e423d9de620e211dc57f048d02be0578838846f2bfc41c417982f220e2098c131107108ce2bf8dd280d701ac41c406f80de20e20e2c57f038908c67558838845f15fc1274229846220e204fc09f1071089e2bf8e0c8443303441c4085810a20e210dcec31071086664f8838842b280441c420f84ba20e2105ce2d107108262bf8b5c840f15fc787420593f620e2101c56d107107fe69e883883fb3bd441c41fb991220e20fccd45107107de213883883eb33f441c41f38d0a20e20f6c57f0dcd068e2bf81a283d713e441c41e78cca20e20efc5991071076e2ca883883b3164c41c41d78b1a20e20eac58b1071073e2c48838839b15c441c41c98ad6) (q (ReplayFast.packedGroup 6 0x4c16f8001035e12d40f3870e8007000c25e80048007000400180fb03ce38ba001c00103aa003c31781790976025c4dc80070006010c081814304de344c00582a705c609040aa81be800f00040ed81df137205b4007862f0eae35e46c2807103ce078c704800d000e1b6c6b481e9034e1a541ac805701ad001600889b902da003c00080050eae005403881e7001a001c13781e9054e07fc0c640059372003c000800302860214002826f03c60a9c352821c8023003c00080fb011a36fc11b8013000a078c10e81b90021004e00080150023079c68b400f8002079c06885a6801303440f18008801b05ec164842f035e03b2004c0010012029400680f9037e38fc05784bf015a046c0e781d90022003c0a6803300da232422c834303f500460018001029e02041408ed2801f00340048e3902a5003600480a5008a00245ac8078801300040f3800900d6003c6b5821300ce00343ab8cd700450036004806b001a003c6b58213119a0a4417181a91ae209bc092862f000203e40df8103020e00440098e03078607345828dea802706fc0008013025a11bc02381511862082c110806c802705340df8001023602dc30481cd047230c4237845906860852008c1bf00d635ac10988cd0352003409280011d6e004471780170039003e004806b001a04940008d13034e06a4007801300ce00640df801b1d6e004400b80a1003b05fc002401b829a0abc48040198012004c0338757003200cc0448022803301043ab4013801201ac0068d130352049401582131afe006c00887570e520092008c1bf0206054c25f86cd08962a32007c2e3000210fc77f802b04261a9410c801b001e0874002400f8eae1ca4029400d859210bc0bd81af16e50026006800103ce03e4004811b016e34dc01788cc801300040f380f9001200440df84bf08d611bc0074011807206540ae88cc801f00e400081c7041e004401381b3001e054415288a7114a06b4451401180020722007c001038e00e409282551d61002e7b8825e800300044dc80d10016018c00080a5008a078c068800b00c61d5c1318bfe8017000471c80d5000202940f1846d1b6a02ec096800f00160a5c113400f8eae02a45ff400b8002045c2f7829b08da37540528db502d61a2c068809d024a057c26d80bb007a078c094800b1192087c19980b901a5002e094804d037a034c5de8c5e8003000425d800701aa004c0058003037e04942f7800f02da0a040b3400f80860b32005c0010026035400384bb097a003c0f180d1001a361461486db16ca3a941668e71005a185402f80cf0ab6044c00880b31baa3d7c0e8840303e20064683833900ee07b4116800b006e0f2c5ef827f162e337c5e440198002004c0038b651d4a18540f180288027035400c80db0026001c0688d0703c61d5c41f8885064a2ee200cc0010032004c00e800301aa12ec22c85ef1ada007c1b68f3e803f3b24484401d81aa17bc00384bb03c603443ab81571a0e00cc06b4013803203542fb8001000e12ec25e800f03c6058400e862f003e0364005803f004210f406285ef08b235b45e981a100b6044c61481e9007600cc0af82a516e602d40098b97174e1f0c58e8e96804303540688020803f078c0b080d5000e034400f802181b602f200fc01d0c5e00040f181610032035400384bb097a003c06880c50bde37546b68bd3086a31d402d8113067230a43ab803b054a024c0d781bb045a12742528929009606043ed401d8032035400084bb097a003c01c800d01e2056422c811d00423cfc7b18169006100660b68001801e078c00087571d4a001c08a86db03d2035400e88cd00ce00641718023183a336c131809f01560fd41cb805c803b000400381e31d4a1d5c6e48170800300040df8003001e053406a820d00920072000c0070002007c0df800f000603541068049003a032c73c401f837e000c06a820d009a35fa000c1bf087a000c0928129001e078c46686bf117e007c31781031cde09bc18180d51b1a114c11785f70b4a2b844e1837f07e20004371846701ca03a44ef401f83c623340df8003001e034406a8195041a01242f7801d029e03242d98315006a181c0758d22803b049422c8d6d0722393c0af8101042d003e007809503c612f40478007003212dc0df801d087a026c46885a5119a01cc06880d5032a17dc00f814f0666021c22c87e3184e138c4e9401f801e02540f184bd119a00740ca809b011e034406385b2803b078c00784bd011e02540038019013623340bf82e305be16bc00240198eae010408a400f8036078c068800f003a056c0458019000e00343ab8ea50e52035400f81611a26179408981e10672013c02c8834803f1d5c0f180d11a0e035a00ec01d001e006c0f187290eae23340688d07004616ca007c091001e00760df820d01a9003e00f801d00362c7c04887570e52003a027c19d014500be176802e809311b406d404184462332011c0e10d7d005e0fb807b0109002e00580170072008c0b6827700821d5c04c8045800e3562020c0170005008e01c8ccf1a0a000c1084017804638cc00b802309760504068806308b20bf41c7839102d235b41548ee70063034400384b507ce06d2011c01701a2018c25d8017028235b44dc82a4802f03d4006c0070229002e04b869d028a08fc00582a501a22f2a005c1450eae) (ReplayFast.packedGroup 1 0x12003c001814505be004c000817d00090006007800100e100160018145001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21587 : (runProg 6 (evenMask 217) (s21587,get4 s21587 0) p21587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h77 h78 h91 h96 h106 h111 h112 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4429 u32 32) u42 42) u96 96) u106 106)
  have u66 := (R (R (R (R Z4430 u32 32) u42 42) u96 96) u106 106)
  have u3 := (R (R (R (R Z4431 u32 32) u42 42) u96 96) u106 106)
  have u67 := (R (R (R (R Z4432 u32 32) u42 42) u96 96) u106 106)
  have u14 := (R (R (R (R (R Z4828 u32 32) u42 42) u78 78) u96 96) u106 106)
  have u27 := (R (R (R (R (R Z5433 u32 32) u42 42) u91 91) u96 96) u106 106)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s21587 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5539,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1119,(R Z7115 u111 111),Z1119,Z1119⟩,(R Z2024 u111 111),(R u128 Z3083 128)⟩,⟨⟨(R u4 Z347 4),Z5731,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z7280 u111 111),Z1302,Z1302⟩,(R (R Z2320 u13 13) u46 46),Z3412⟩,⟨⟨Z595,(R Z6814 u46 46),Z595,Z595⟩,⟨(R u14 Z1520 14),Z7516,(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u115 Z2698 115),Z3776⟩,⟨⟨Z895,Z6957,Z895,Z895⟩,⟨(R u4 Z1828 4),(R Z7723 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2878,(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5596 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1157,Z7140,Z1157,Z1157⟩,(R u112 Z2067 112),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z389 1),Z5981,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z7419 u46 46),Z1335,Z1335⟩,Z2419,Z3493⟩,⟨⟨(R u14 Z666 14),Z6843,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u27 Z1570 27),(R Z7574 u46 46),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u53 Z2736 53),Z3859⟩,⟨⟨(R u4 Z973 4),(R Z6997 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z7754,Z1871,Z1871⟩,(R u57 Z2916 57),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5617 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1181,Z7191,Z1181,Z1181⟩,Z2194,(R u128 Z3199 128)⟩,⟨⟨Z493,Z6734,Z493,Z493⟩,⟨(R Z1420 u32 32),Z7444,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3613⟩,⟨⟨(R u77 Z732 77),(R Z6879 u46 46),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u65 Z1694 65),Z7633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2758 53),Z3885⟩,⟨⟨(R u68 Z1012 68),Z7038,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R Z7805 u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2940 121),(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨Z317,(R (R Z5650 u32 32) u96 96),Z317,Z317⟩,⟨(R Z1230 u96 96),Z7239,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2242,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u4 Z557 4),Z6762,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u77 Z1479 77),(R Z7470 u46 46),(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u115 Z2648 115),Z3727⟩,⟨⟨(R u1 Z814 1),(R Z6914 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u66 66) u106 106),Z7665,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u53 Z2809 53),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z1087,(R Z7079 u111 111),Z1087,Z1087⟩,Z1973,(R Z2998 u106 106),(R (R Z5378 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5550 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,Z7123,Z1123,Z1123⟩,(R Z2029 u111 111),Z3087⟩,⟨⟨(R u68 Z361 68),(R (R Z5758 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,(R Z7290 u111 111),Z1315,Z1315⟩,(R Z2342 u111 111),Z3422⟩,⟨⟨(R u77 Z640 77),Z6823,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1544,Z7525,Z1544,Z1544⟩,Z2705,Z3806⟩,⟨⟨Z908,Z6972,Z908,Z908⟩,⟨(R u4 Z1836 4),Z7735,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 Z2893 128),(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5600 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,(R Z7154 u46 46),Z1162,Z1162⟩,(R u112 Z2076 112),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z422 65),Z6449,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,Z7427,Z1339,Z1339⟩,(R Z2424 u48 48),Z3548⟩,⟨⟨Z705,Z6850,Z705,Z705⟩,⟨Z1593,(R Z7584 u46 46),Z1593,Z1593⟩,(R u117 Z2741 117),Z3868⟩,⟨⟨(R u4 Z982 4),(R Z7006 u111 111),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R Z7760 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2921 57),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z5623 u32 32) u96 96),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1198,Z7197,Z1198,Z1198⟩,Z2217,Z3231⟩,⟨⟨Z526,Z6739,Z526,Z526⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7449 u46 46),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,Z2597,Z3637⟩,⟨⟨Z737,Z6894,Z737,Z737⟩,⟨(R Z1706 u113 113),Z7641,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2763 53),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z7047,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1955,(R (R Z7812 u46 46) u111 111),Z1955,Z1955⟩,Z2946,(R (R Z5343 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z5708 u42 42) u106 106),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7248,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R Z2268 u42 42) u48 48),Z3331⟩,⟨⟨(R u4 Z564 4),Z6784,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u77 Z1490 77),Z7477,(R u77 Z1490 77),(R u77 Z1490 77)⟩,(R u115 (R Z2660 u113 113) 115),Z3733⟩,⟨⟨(R u65 Z849 65),Z6936,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R Z7683 u46 46),Z1796,Z1796⟩,(R u53 Z2822 53),(R (R Z5002 u42 42) u106 106)⟩,⟨⟨Z1100,(R Z7091 u46 46),Z1100,Z1100⟩,Z1977,(R u57 (R u27 Z3012 27) 57),Z5393⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5585,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1127,Z7128,Z1127,Z1127⟩,(R Z2052 u48 48),(R u128 Z3091 128)⟩,⟨⟨(R u68 Z371 68),(R (R Z5788 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,Z7405,Z1325,Z1325⟩,(R (R Z2399 u78 78) u106 106),Z3430⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z6829,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7535 u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2721 53),Z3827⟩,⟨⟨(R Z915 u66 66),Z6982,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u68 Z1851 68),Z7739,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2898,(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5607 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,(R Z7160 u111 111),Z1169,Z1169⟩,(R u121 Z2121 121),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z6716,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u27 Z1349 27),Z7432,(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u128 (R u112 Z2494 112) 128),Z3583⟩,⟨⟨Z713,Z6863,Z713,Z713⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7593 u46 46),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u117 Z2750 117),Z3876⟩,⟨⟨(R u4 Z989 4),(R Z7013 u111 111),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z7766 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2928 57),(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,(R (R Z5629 u32 32) u96 96),Z290,Z290⟩,⟨(R Z1208 u32 32),Z7216,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2225,(R Z3235 u64 64)⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6746,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R Z1446 u96 96),Z7456,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2602,Z3647⟩,⟨⟨(R u77 Z745 77),(R Z6898 u111 111),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R Z1738 u2 2) u42 42),Z7646,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,(R u117 Z2784 117),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z7068,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R (R Z7827 u46 46) u111 111),Z1963,Z1963⟩,(R u57 Z2951 57),(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z333 u67 67),(R (R Z5715 u42 42) u106 106),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R u121 Z1270 121),(R Z7253 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2276,Z3352⟩,⟨⟨(R u68 Z580 68),Z6791,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1506 14),(R Z7484 u46 46),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u115 (R Z2665 u113 113) 115),Z3739⟩,⟨⟨Z864,Z6941,Z864,Z864⟩,⟨(R u115 Z1803 115),Z7692,(R u115 Z1803 115),(R u115 Z1803 115)⟩,(R u117 Z2836 117),(R (R Z5012 u42 42) u106 106)⟩,⟨⟨Z1108,Z7097,Z1108,Z1108⟩,Z1995,(R u121 (R u115 Z3036 115) 121),(R (R (R (R Z5511 u32 32) u42 42) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5590 u32 32) u96 96),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1135,(R Z7133 u46 46),Z1135,Z1135⟩,Z2059,(R u128 Z3096 128)⟩,⟨⟨(R u68 Z378 68),Z5815,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,Z7409,Z1329,Z1329⟩,Z2415,Z3470⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z6836 u111 111),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u27 Z1566 27),(R Z7562 u46 46),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u53 Z2728 53),Z3833⟩,⟨⟨(R u115 Z950 115),(R Z6989 u111 111),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u68 Z1859 68),(R Z7745 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u128 Z2903 128),(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R (R (R Z5613 u32 32) u42 42) u96 96) u106 106),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1177,(R Z7168 u46 46),Z1177,Z1177⟩,(R u121 Z2128 121),(R Z3183 u46 46)⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6721,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1394,Z7439,Z1394,Z1394⟩,(R u112 Z2498 112),Z3593⟩,⟨⟨Z723,(R Z6870 u46 46),Z723,Z723⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7601 u46 46),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2754 53),Z3881⟩,⟨⟨(R u68 Z1004 68),(R Z7028 u111 111),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R (R Z7791 u46 46) u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2934 121),(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5642 u32 32) u96 96),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1215,Z7228,Z1215,Z1215⟩,(R Z2237 u111 111),(R Z3263 u111 111)⟩,⟨⟨(R u4 Z548 4),Z6758,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u13 13),Z7462,(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R Z2611 u113 113),Z3692⟩,⟨⟨(R u112 Z791 112),Z6907,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R Z1760 u66 66) u106 106),Z7650,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u117 Z2788 117),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),Z7073,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,(R Z7840 u111 111),Z1969,Z1969⟩,(R u121 Z2976 121),Z5364⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5723,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z7262 u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2295,Z3359⟩,⟨⟨(R u68 Z587 68),(R Z6803 u111 111),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1510 14),Z7502,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u115 Z2693 115),Z3756⟩,⟨⟨(R Z887 u2 2),Z6948,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1818,(R Z7701 u46 46),Z1818,Z1818⟩,(R u117 Z2846 117),Z5025⟩,⟨⟨Z1115,Z7108,Z1115,Z1115⟩,Z2010,Z3072,(R (R Z5518 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5541,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1120,Z7116,Z1120,Z1120⟩,(R Z2025 u111 111),(R u128 Z3084 128)⟩,⟨⟨(R u4 Z351 4),Z5751,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R Z7283 u46 46),Z1305,Z1305⟩,(R u77 Z2328 77),Z3413⟩,⟨⟨(R u77 Z637 77),Z6818,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1531,(R Z7518 u46 46),Z1531,Z1531⟩,(R u115 Z2700 115),Z3778⟩,⟨⟨Z897,Z6961,Z897,Z897⟩,⟨(R u4 Z1831 4),(R (R Z7727 u46 46) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2880 u64 64),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5597 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R Z7141 u46 46),Z1158,Z1158⟩,(R u112 Z2070 112),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z415 65),(R Z6016 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,Z7423,Z1336,Z1336⟩,Z2420,Z3495⟩,⟨⟨(R u14 Z669 14),(R Z6844 u46 46),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u27 Z1571 27),Z7576,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u117 Z2737 117),Z3860⟩,⟨⟨(R u4 Z976 4),(R Z6998 u111 111),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R Z7755 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2917 57),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R (R Z5619 u32 32) u96 96),Z264,Z264⟩,⟨Z1182,Z7192,Z1182,Z1182⟩,Z2196,(R u128 Z3200 128)⟩,⟨⟨(R u27 Z512 27),Z6736,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1435,Z7445,Z1435,Z1435⟩,Z2560,Z3620⟩,⟨⟨(R u77 Z733 77),Z6886,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u65 Z1698 65),Z7637,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2760 53),Z3886⟩,⟨⟨(R u68 Z1013 68),Z7042,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),Z7806,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2941 121),(R (R Z5340 u32 32) u96 96)⟩⟩,⟨⟨⟨Z322,(R (R Z5651 u32 32) u96 96),Z322,Z322⟩,⟨(R Z1232 u96 96),Z7242,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2264 u42 42) u48 48),(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u4 Z560 4),Z6781,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u77 Z1481 77),Z7474,(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u115 Z2649 115),Z3729⟩,⟨⟨(R u65 Z840 65),Z6915,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u3 3),(R Z7675 u111 111),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2810 53),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z1088,Z7080,Z1088,Z1088⟩,Z1974,(R u57 Z3000 57),(R (R Z5379 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5558,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z7124 u46 46),Z1124,Z1124⟩,Z2033,Z3088⟩,⟨⟨(R u68 Z365 68),(R (R Z5760 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z7399,Z1316,Z1316⟩,(R u112 Z2376 112),Z3424⟩,⟨⟨(R u77 Z641 77),(R Z6825 u46 46),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7526,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2709,Z3809⟩,⟨⟨(R Z911 u66 66),Z6976,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u4 Z1837 4),Z7736,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u128 Z2894 128),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5604 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R Z7155 u111 111),Z1163,Z1163⟩,Z2079,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z6456,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1340,Z7428,Z1340,Z1340⟩,(R u112 Z2491 112),Z3550⟩,⟨⟨Z710,Z6851,Z710,Z710⟩,⟨Z1594,Z7586,Z1594,Z1594⟩,(R u117 Z2744 117),Z3873⟩,⟨⟨(R u4 Z984 4),Z7009,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z7761,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57),(R (R (R (R Z5237 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5624 u32 32) u96 96),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1203 u32 32),(R Z7198 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2219,(R Z3232 u64 64)⟩,⟨⟨Z532,Z6742,Z532,Z532⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7450 u111 111),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2599,Z3641⟩,⟨⟨Z739,Z6895,Z739,Z739⟩,⟨Z1712,Z7643,Z1712,Z1712⟩,(R u117 Z2780 117),Z4925⟩,⟨⟨(R u53 Z1032 53),Z7048,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,(R Z7819 u46 46),Z1957,Z1957⟩,(R u57 Z2947 57),(R (R Z5344 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z5709 u42 42) u106 106),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R u57 Z1242 57),Z7250,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u112 Z2273 112),Z3337⟩,⟨⟨(R u4 Z566 4),Z6787,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,(R Z7479 u46 46),Z1495,Z1495⟩,(R u115 (R Z2661 u113 113) 115),Z3735⟩,⟨⟨(R u65 Z851 65),Z6937,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u115 Z1797 115),Z7688,(R u115 Z1797 115),(R u115 Z1797 115)⟩,(R u117 (R u115 Z2833 115) 117),Z5008⟩,⟨⟨Z1103,Z7093,Z1103,Z1103⟩,Z1982,(R u57 (R u27 Z3015 27) 57),Z5394⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5587 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,Z7129,Z1128,Z1128⟩,(R Z2055 u48 48),Z3092⟩,⟨⟨(R u68 Z372 68),Z5793,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z7406,Z1326,Z1326⟩,Z2412,Z3456⟩,⟨⟨(R (R u77 Z647 77) u78 78),Z6833,(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1553,(R Z7549 u111 111),Z1553,Z1553⟩,(R u53 Z2722 53),Z3828⟩,⟨⟨(R Z916 u66 66),Z6983,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1853 68),Z7742,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2899 128),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R (R Z5608 u32 32) u42 42) u96 96) u106 106),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1172,(R Z7163 u46 46),Z1172,Z1172⟩,(R u121 Z2123 121),(R Z3180 u64 64)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z6718,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u27 Z1358 27),Z7434,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u112 Z2495 112),Z3585⟩,⟨⟨Z714,Z6864,Z714,Z714⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7594 u111 111),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u117 Z2751 117),Z3877⟩,⟨⟨(R u4 Z990 4),Z7017,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),(R Z7772 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2929 57),(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨Z301,(R (R Z5630 u32 32) u96 96),Z301,Z301⟩,⟨Z1209,Z7217,Z1209,Z1209⟩,Z2230,Z3237⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z6752,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨Z1447,(R Z7457 u46 46),Z1447,Z1447⟩,(R Z2607 u113 113),Z3675⟩,⟨⟨(R Z756 u111 111),Z6902,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1739,Z7647,Z1739,Z1739⟩,(R u117 Z2785 117),(R (R Z4969 u42 42) u106 106)⟩,⟨⟨(R u117 Z1058 117),Z7070,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R Z7834 u111 111),Z1965,Z1965⟩,(R u57 Z2953 57),(R (R Z5351 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,(R (R Z5716 u42 42) u106 106),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z7254 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u112 Z2285 112),Z3353⟩,⟨⟨(R u68 Z581 68),Z6796,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R Z7486 u111 111),Z1507,Z1507⟩,Z2666,Z3741⟩,⟨⟨Z879,(R Z6942 u46 46),Z879,Z879⟩,⟨(R u115 Z1805 115),(R Z7693 u46 46),(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R u117 (R u115 Z2843 115) 117),(R (R Z5018 u42 42) u106 106)⟩,⟨⟨Z1110,Z7102,Z1110,Z1110⟩,Z2004,(R u121 Z3037 121),(R (R Z5512 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z5592 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,(R Z7134 u111 111),Z1137,Z1137⟩,(R u112 Z2061 112),(R u128 Z3097 128)⟩,⟨⟨(R u68 Z379 68),Z5816,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,Z7412,Z1330,Z1330⟩,Z2416,Z3471⟩,⟨⟨(R u77 Z651 77),Z6839,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1567,(R Z7564 u111 111),Z1567,Z1567⟩,(R u53 Z2729 53),Z3835⟩,⟨⟨(R u115 Z956 115),Z6990,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u68 Z1860 68),Z7749,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u128 Z2905 128),(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u106 106),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1178,(R Z7170 u111 111),Z1178,Z1178⟩,(R Z2131 u106 106),(R u128 Z3196 128)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6722,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u27 Z1396 27),(R Z7440 u46 46),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u128 (R u112 Z2499 112) 128),Z3594⟩,⟨⟨Z724,(R Z6871 u111 111),Z724,Z724⟩,⟨(R u1 Z1663 1),(R Z7615 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2755 53),Z3882⟩,⟨⟨(R u68 Z1006 68),(R (R Z7031 u46 46) u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1919,Z7797,Z1919,Z1919⟩,(R u121 Z2935 121),(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z306 u3 3),(R (R Z5647 u32 32) u96 96),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨Z1221,(R Z7234 u46 46),Z1221,Z1221⟩,(R Z2238 u111 111),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u4 Z551 4),Z6759,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u13 13),(R Z7464 u46 46),(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u115 Z2645 115),Z3696⟩,⟨⟨(R u112 Z793 112),Z6908,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1761 u66 66),(R Z7656 u46 46),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2789 117),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z7076,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,(R (R Z7843 u46 46) u111 111),Z1970,Z1970⟩,(R u121 Z2977 121),Z5365⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5724,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R Z7269 u111 111),Z1288,Z1288⟩,(R Z2316 u46 46),Z3382⟩,⟨⟨(R u68 Z589 68),Z6808,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u14 Z1517 14),(R Z7508 u46 46),(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u115 Z2694 115),Z3757⟩,⟨⟨(R Z888 u2 2),Z6952,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1822 4),(R Z7702 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2847 117),Z5027⟩,⟨⟨Z1116,Z7109,Z1116,Z1116⟩,Z2013,(R Z3073 u64 64),(R (R Z5519 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5545 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,Z7118,Z1121,Z1121⟩,(R Z2027 u111 111),(R u128 Z3085 128)⟩,⟨⟨(R u4 Z352 4),(R (R Z5753 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1306,(R Z7284 u111 111),Z1306,Z1306⟩,(R u77 Z2330 77),Z3417⟩,⟨⟨(R u77 Z638 77),Z6819,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1533,Z7520,Z1533,Z1533⟩,(R u115 Z2701 115),Z3780⟩,⟨⟨Z899,(R Z6967 u46 46),Z899,Z899⟩,⟨(R u4 Z1833 4),(R Z7728 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2881 u64 64),Z5079⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R Z7142 u111 111),Z1160,Z1160⟩,(R u112 Z2071 112),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z6156 u46 46),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1337,Z7424,Z1337,Z1337⟩,Z2421,Z3527⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),(R Z6845 u111 111),(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R u27 Z1572 27),Z7578,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u117 Z2739 117),Z3861⟩,⟨⟨(R u4 Z978 4),Z6999,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z7756 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2918 57),(R (R Z5225 u42 42) u106 106)⟩⟩,⟨⟨⟨Z270,(R (R Z5621 u32 32) u96 96),Z270,Z270⟩,⟨Z1186,Z7193,Z1186,Z1186⟩,Z2198,Z3209⟩,⟨⟨(R Z515 u3 3),Z6737,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1436,Z7447,Z1436,Z1436⟩,Z2576,Z3632⟩,⟨⟨(R u77 Z734 77),Z6890,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u65 Z1700 65),(R Z7639 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2761 53),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),Z7043,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),(R Z7809 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2944 121),(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨Z323,(R (R Z5652 u32 32) u96 96),Z323,Z323⟩,⟨(R Z1233 u96 96),(R Z7244 u46 46),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2266 u42 42),(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R u4 Z561 4),Z6782,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u77 Z1485 77),(R Z7475 u46 46),(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R u115 Z2658 115),Z3730⟩,⟨⟨(R u65 Z843 65),Z6934,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1789 u3 3) u51 51),Z7676,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u53 Z2820 53),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z1090,Z7084,Z1090,Z1090⟩,Z1975,(R u57 (R u27 Z3003 27) 57),Z5384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5565,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z7125 u111 111),Z1125,Z1125⟩,Z2034,(R u128 Z3089 128)⟩,⟨⟨(R u68 Z366 68),(R (R Z5783 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,Z7400,Z1319,Z1319⟩,(R u112 Z2377 112),Z3425⟩,⟨⟨(R u77 Z644 77),(R Z6826 u111 111),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7527 u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2710,Z3823⟩,⟨⟨(R Z913 u66 66),(R Z6978 u46 46),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1838 4),(R Z7737 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u128 Z2896 128),(R (R (R (R Z5117 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z5605 u32 32) u96 96),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1164,Z7158,Z1164,Z1164⟩,Z2083,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z427 65),(R Z6481 u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1346 27),(R Z7430 u46 46),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u128 (R u112 Z2492 112) 128),Z3566⟩,⟨⟨Z711,(R Z6852 u46 46),Z711,Z711⟩,⟨Z1595,Z7588,Z1595,Z1595⟩,(R u117 Z2745 117),Z3874⟩,⟨⟨(R u4 Z986 4),Z7010,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R (R Z7763 u46 46) u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2926 57),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z5626 u32 32) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1205,(R Z7199 u111 111),Z1205,Z1205⟩,Z2223,(R Z3233 u64 64)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z6744 u46 46),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R Z1444 u91 91),Z7451,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2600,Z3642⟩,⟨⟨(R u77 Z742 77),Z6896,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R (R Z1734 u2 2) u42 42),Z7644,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u117 Z2782 117),(R (R Z4927 u42 42) u106 106)⟩,⟨⟨(R u53 Z1038 53),(R Z7049 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R Z7823 u46 46),Z1959,Z1959⟩,(R u57 Z2948 57),(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z5713 u42 42) u106 106),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7251,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u112 Z2274 112),Z3341⟩,⟨⟨(R u68 Z574 68),(R Z6789 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,(R Z7480 u111 111),Z1500,Z1500⟩,(R u115 (R Z2662 u113 113) 115),Z3737⟩,⟨⟨(R u65 Z854 65),Z6939,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u115 Z1799 115),Z7689,(R u115 Z1799 115),(R u115 Z1799 115)⟩,(R u117 Z2834 117),Z5010⟩,⟨⟨Z1104,Z7095,Z1104,Z1104⟩,Z1984,(R u121 (R u115 Z3027 115) 121),(R (R Z5509 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R (R (R (R Z5588 u32 32) u42 42) u96 96) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,Z7131,Z1129,Z1129⟩,(R Z2056 u48 48),Z3093⟩,⟨⟨(R u68 Z373 68),Z5794,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1327,(R Z7407 u46 46),Z1327,Z1327⟩,Z2413,Z3467⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z6834,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u27 Z1564 27),(R Z7558 u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u53 Z2724 53),Z3829⟩,⟨⟨Z917,Z6985,Z917,Z917⟩,⟨(R u68 Z1854 68),Z7743,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 Z2900 128),(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R (R Z5609 u32 32) u42 42) u96 96) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1174,(R Z7164 u111 111),Z1174,Z1174⟩,(R u121 Z2125 121),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z6719,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R u27 Z1363 27),Z7435,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u128 (R u112 Z2496 112) 128),Z3589⟩,⟨⟨Z715,(R Z6865 u46 46),Z715,Z715⟩,⟨(R (R Z1602 u91 91) u96 96),Z7595,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 (R Z2752 u113 113) 117),Z3878⟩,⟨⟨(R u68 Z999 68),(R Z7018 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z7783 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2930 121),(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z5631 u32 32) u96 96),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1211,Z7221,Z1211,Z1211⟩,Z2235,(R u128 Z3244 128)⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6754,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1469,(R Z7458 u111 111),Z1469,Z1469⟩,(R Z2608 u113 113),Z3689⟩,⟨⟨Z758,Z6905,Z758,Z758⟩,⟨Z1744,(R Z7648 u46 46),Z1744,Z1744⟩,(R u117 Z2786 117),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),Z7071,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z7835,Z1966,Z1966⟩,(R u57 Z2955 57),Z5355⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5721,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z7259,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2287 112),Z3355⟩,⟨⟨(R u68 Z583 68),Z6801,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u14 Z1508 14),Z7490,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2677,Z3750⟩,⟨⟨Z882,(R Z6943 u111 111),Z882,Z882⟩,⟨(R u115 Z1808 115),(R Z7694 u111 111),(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u117 (R u115 Z2844 115) 117),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨Z1113,(R Z7103 u46 46),Z1113,Z1113⟩,Z2007,(R u121 (R u115 Z3039 115) 121),(R (R Z5513 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R Z5594 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,Z7135,Z1146,Z1146⟩,(R u112 Z2064 112),Z3098⟩,⟨⟨Z384,Z5836,Z384,Z384⟩,⟨Z1332,Z7413,Z1332,Z1332⟩,Z2417,Z3472⟩,⟨⟨(R u14 Z663 14),Z6840,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1568,Z7567,Z1568,Z1568⟩,(R u53 Z2732 53),Z3837⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6992,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u68 Z1863 68),(R Z7750 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2908,Z5159⟩⟩,⟨⟨⟨Z228,(R (R (R (R Z5615 u32 32) u42 42) u96 96) u106 106),Z228,Z228⟩,⟨Z1179,Z7189,Z1179,Z1179⟩,Z2189,(R u128 Z3197 128)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z6725,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u27 Z1398 27),(R Z7441 u111 111),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u128 (R u112 Z2500 112) 128),Z3595⟩,⟨⟨Z725,(R Z6874 u46 46),Z725,Z725⟩,⟨(R u65 Z1689 65),(R Z7619 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2756 53),Z3883⟩,⟨⟨(R u68 Z1008 68),(R Z7032 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z7800 u111 111),Z1924,Z1924⟩,(R u121 Z2937 121),(R (R Z5268 u42 42) u106 106)⟩⟩,⟨⟨⟨Z315,(R (R Z5648 u32 32) u96 96),Z315,Z315⟩,⟨Z1224,(R Z7235 u111 111),Z1224,Z1224⟩,(R Z2240 u111 111),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u4 Z554 4),(R Z6760 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u13 13),Z7468,(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u115 Z2646 115),Z3725⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6912,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7661,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2805,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),Z7077,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R Z7846 u111 111),Z1971,Z1971⟩,(R u121 Z2979 121),Z5370⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5729,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R Z7274 u46 46),Z1299,Z1299⟩,(R (R Z2318 u13 13) u46 46),Z3385⟩,⟨⟨(R u68 Z590 68),Z6809,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,(R Z7509 u111 111),Z1518,Z1518⟩,(R u115 Z2696 115),Z3763⟩,⟨⟨Z891,Z6954,Z891,Z891⟩,⟨(R u4 Z1825 4),(R Z7708 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2848 117),Z5028⟩,⟨⟨Z1117,Z7112,Z1117,Z1117⟩,Z2016,(R Z3074 u64 64),(R (R Z5520 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5548 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,Z7122,Z1122,Z1122⟩,(R Z2028 u111 111),Z3086⟩,⟨⟨(R u4 Z353 4),(R (R Z5757 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,(R (R Z7287 u46 46) u111 111),Z1310,Z1310⟩,(R u77 Z2339 77),Z3420⟩,⟨⟨(R u77 Z639 77),Z6820,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1535,Z7522,Z1535,Z1535⟩,Z2704,Z3801⟩,⟨⟨Z901,(R Z6968 u111 111),Z901,Z901⟩,⟨(R u4 Z1834 4),Z7733,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u128 Z2890 128),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5599 u32 32) u96 96),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1161,Z7147,Z1161,Z1161⟩,(R u112 Z2073 112),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z421 65),(R Z6336 u46 46),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z7425,Z1338,Z1338⟩,(R Z2423 u48 48),Z3547⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),Z6846,(R (R u14 (R Z677 u13 13) 14) u46 46),(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨Z1573,Z7582,Z1573,Z1573⟩,(R u117 Z2740 117),Z3866⟩,⟨⟨(R u4 Z980 4),(R Z7005 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R Z7759 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2920 57),(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z5622 u32 32) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1195,Z7196,Z1195,Z1195⟩,Z2207,Z3211⟩,⟨⟨Z523,Z6738,Z523,Z523⟩,⟨(R (R Z1441 u91 91) u96 96),Z7448,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2582,Z3633⟩,⟨⟨Z736,Z6892,Z736,Z736⟩,⟨(R u65 Z1703 65),(R Z7640 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2762 53),Z4921⟩,⟨⟨(R u68 Z1016 68),Z7044,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z7810,Z1954,Z1954⟩,(R u121 (R Z2945 u113 113) 121),(R (R (R (R Z5342 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨Z327,Z5696,Z327,Z327⟩,⟨(R Z1234 u96 96),(R Z7245 u111 111),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2267 u48 48),(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u4 Z563 4),Z6783,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u77 Z1487 77),(R Z7476 u111 111),(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R u115 Z2659 115),Z3732⟩,⟨⟨(R u65 Z845 65),Z6935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u3 3) u51 51),(R (R Z7682 u46 46) u111 111),(R (R Z1790 u3 3) u51 51),(R (R Z1790 u3 3) u51 51)⟩,(R u53 Z2821 53),(R (R Z4992 u42 42) u106 106)⟩,⟨⟨Z1093,Z7089,Z1093,Z1093⟩,Z1976,(R u57 Z3011 57),Z5387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5573,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,Z7126,Z1126,Z1126⟩,Z2036,(R u128 Z3090 128)⟩,⟨⟨(R u68 Z367 68),(R (R Z5787 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1320,Z7401,Z1320,Z1320⟩,(R u112 Z2388 112),Z3427⟩,⟨⟨(R u77 Z645 77),Z6827,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7528 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2718,Z3826⟩,⟨⟨(R Z914 u66 66),(R Z6979 u111 111),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1848 68),(R Z7738 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2897,(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5606 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,(R Z7159 u46 46),Z1165,Z1165⟩,(R u57 Z2095 57),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z428 65),(R Z6521 u111 111),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1347 27),(R Z7431 u111 111),(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u112 Z2493 112),Z3575⟩,⟨⟨Z712,(R Z6853 u111 111),Z712,Z712⟩,⟨Z1599,Z7591,Z1599,Z1599⟩,(R u117 Z2749 117),Z3875⟩,⟨⟨(R u4 Z987 4),(R Z7012 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z7764 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2927 57),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z5628 u32 32) u96 96),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R Z1207 u32 32),Z7200,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2224,(R Z3234 u64 64)⟩,⟨⟨(R Z541 u67 67),(R Z6745 u111 111),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1445 u91 91) u96 96),Z7455,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2601,Z3644⟩,⟨⟨(R u77 Z743 77),(R Z6897 u46 46),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R (R Z1736 u2 2) u42 42),Z7645,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u117 Z2783 117),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z7051,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R Z7824 u111 111),Z1961,Z1961⟩,(R u57 Z2950 57),(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z5714 u42 42) u106 106),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨(R u121 Z1268 121),Z7252,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u112 Z2275 112),Z3351⟩,⟨⟨(R u68 Z577 68),(R Z6790 u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,(R (R Z7483 u46 46) u111 111),Z1505,Z1505⟩,(R u115 (R Z2663 u113 113) 115),Z3738⟩,⟨⟨(R Z859 u113 113),Z6940,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1802,Z7691,Z1802,Z1802⟩,(R u117 Z2835 117),Z5011⟩,⟨⟨Z1105,Z7096,Z1105,Z1105⟩,Z1986,(R u121 Z3028 121),(R (R Z5510 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R (R Z5589 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,Z7132,Z1134,Z1134⟩,(R u112 Z2058 112),(R u128 Z3095 128)⟩,⟨⟨(R u68 Z377 68),Z5795,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,(R Z7408 u111 111),Z1328,Z1328⟩,Z2414,Z3469⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z6835 u46 46),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u27 Z1565 27),(R (R Z7561 u46 46) u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u53 Z2725 53),Z3830⟩,⟨⟨(R u115 Z947 115),(R Z6988 u46 46),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u68 Z1857 68),(R Z7744 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u128 Z2902 128),(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,(R (R Z7167 u46 46) u111 111),Z1176,Z1176⟩,(R u121 Z2126 121),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z469,Z6720,Z469,Z469⟩,⟨(R u27 Z1364 27),Z7438,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u128 (R u112 Z2497 112) 128),Z3591⟩,⟨⟨Z722,Z6869,Z722,Z722⟩,⟨(R Z1603 u96 96),Z7599,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2753,Z3880⟩,⟨⟨(R u68 Z1002 68),(R Z7023 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),(R Z7787 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2933 121),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z5641 u32 32) u96 96),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1212,(R Z7223 u46 46),Z1212,Z1212⟩,(R Z2236 u111 111),(R u128 Z3246 128)⟩,⟨⟨Z546,Z6755,Z546,Z546⟩,⟨(R Z1470 u13 13),Z7461,(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R Z2610 u113 113),Z3691⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6906,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1750,(R Z7649 u111 111),Z1750,Z1750⟩,(R u117 Z2787 117),(R (R (R (R Z4981 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u117 Z1062 117),Z7072,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R (R Z7837 u46 46) u111 111),Z1968,Z1968⟩,(R u121 Z2974 121),(R (R Z5363 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5722,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z7261 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2292 u106 106),Z3357⟩,⟨⟨(R u68 Z586 68),(R Z6802 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,Z7501,Z1509,Z1509⟩,Z2684,Z3754⟩,⟨⟨(R Z885 u2 2),Z6944,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1813 u67 67),Z7699,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 (R u115 Z2845 115) 117),(R (R Z5020 u42 42) u106 106)⟩,⟨⟨Z1114,Z7107,Z1114,Z1114⟩,Z2009,Z3052,(R (R Z5517 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R Z5595 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,Z7139,Z1156,Z1156⟩,(R u112 Z2065 112),Z3102⟩,⟨⟨Z387,Z5837,Z387,Z387⟩,⟨Z1334,Z7414,Z1334,Z1334⟩,Z2418,Z3489⟩,⟨⟨(R u14 Z664 14),Z6842,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1569,Z7568,Z1569,Z1569⟩,(R u53 Z2735 53),Z3854⟩,⟨⟨Z970,Z6996,Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z7751 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2914 57),Z5168⟩⟩,⟨⟨⟨(R u14 Z242 14),(R (R (R (R Z5616 u32 32) u42 42) u96 96) u106 106),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1180,Z7190,Z1180,Z1180⟩,Z2190,(R u128 Z3198 128)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z6727 u46 46),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R u27 Z1403 27),Z7442,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u112 (R Z2502 u111 111) 112),Z3596⟩,⟨⟨(R Z728 u13 13),(R (R Z6878 u46 46) u111 111),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R u65 Z1692 65),(R Z7620 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2757 53),Z3884⟩,⟨⟨(R u68 Z1010 68),(R Z7034 u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z7803,Z1937,Z1937⟩,(R u121 Z2938 121),(R (R Z5273 u42 42) u106 106)⟩⟩,⟨⟨⟨Z316,(R (R Z5649 u32 32) u96 96),Z316,Z316⟩,⟨(R Z1229 u96 96),Z7238,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2241 u111 111),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u4 Z555 4),(R Z6761 u111 111),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u77 Z1476 77),Z7469,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u115 Z2647 115),Z3726⟩,⟨⟨Z811,(R Z6913 u46 46),Z811,Z811⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7663 u46 46),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u53 Z2808 53),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7078 u46 46),Z1076,Z1076⟩,⟨Z1972,(R (R Z7849 u46 46) u111 111),Z1972,Z1972⟩,(R u121 Z2981 121),(R (R Z5376 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5730,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R Z7279 u46 46),Z1300,Z1300⟩,(R (R Z2319 u13 13) u46 46),Z3386⟩,⟨⟨(R u68 Z592 68),Z6813,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1519 14),Z7510,(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u115 Z2697 115),Z3775⟩,⟨⟨Z894,(R Z6955 u46 46),Z894,Z894⟩,⟨(R u4 Z1827 4),(R Z7719 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2859,Z5035⟩,⟨⟨Z1118,(R Z7114 u46 46),Z1118,Z1118⟩,Z2022,Z3076,Z5529⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21587 ok21587)
