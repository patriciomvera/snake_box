import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34554 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 6789122477532624715798) (lf 90117)) (node (lf 1384489) (lf 119855827861588) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 9298086853637220974644) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961569) (lf 1022425978875985968) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1646745) (lf 3408231) (lf 8117360110635189665818) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 15033172014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 9372080998813587701818) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958125) (lf 8117206980551277395980) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 13825064965) (lf 7674737335355692335136) (lf 12013707411)) (node (lf 101717107859607) (lf 125358687682646) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 9298185957018279116896) (lf 119311441748167) (lf 119311441748167)) (node (lf 974899) (lf 8117243010447808053262) (lf 974899) (lf 974899))) (node (node (lf 4228128783) (lf 139646903238702) (lf 8191246178216592326704) (lf 4228128783)) (node (lf 69823216672815) (lf 819754091852234798) (lf 69823216672815) (lf 69823216672815)) (node (lf 1135030266232520908) (lf 1044959918052671508) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3383707) (lf 8117504219226196017166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3293511) (lf 6936768487716607623190) (lf 1204359)) (node (lf 12416524453) (lf 1144031961552699397) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 9371783759039157452854) (lf 6107537483) (lf 6107537483)) (node (lf 59930430971941) (lf 1022421581634715708) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1155085) (lf 3539313) (lf 7969930273233320935450) (lf 1155085)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 9298140910026889052236) (lf 53331750412365) (lf 53331750412365)) (node (lf 893029) (lf 8191048000041778364428) (lf 893029) (lf 893029))) (node (node (lf 98966248267908) (lf 15301927012) (lf 7674638258362913259556) (lf 98966248267908)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438467608) (lf 1022413881831981068) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7852433461) (lf 6493974567954688507918) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613441822734) (lf 100061195714565) (lf 7674701321951836094524) (lf 10551960982613441822734)) (node (lf 12685025441) (lf 1026922976333217838) (lf 12685025441) (lf 12685025441)) (node (lf 8523604059) (lf 1022405086678351898) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 8191029990041315360788) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3391829) (lf 8117414151631694954518) (lf 1351813)) (node (lf 24741897609229) (lf 1135032458745249797) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 8265123229802647207990) (lf 59928551661581) (lf 59928551661581)) (node (lf 108203214782563847118798886) (lf 1022435875822960708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927820697673220230) (lf 3506557) (lf 7231871362397781671968) (lf 927820697673220230)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 9298140911126400680014) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135037413527748780) (lf 8117423153333391573004) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3825410069) (lf 837764097616855084) (lf 6936768496512700645414) (lf 3825410069)) (node (lf 105015911276699) (lf 8264952087519248678956) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1022407284896333838) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007675) (lf 7674593210272011567118) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 102260219002885) (lf 8191246185913173721150) (lf 55528894341157)) (node (lf 55531042086981) (lf 138546787287086) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144037465621479638) (lf 1022431475360464928) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211559) (lf 7010510426915794632724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598033) (lf 3359067) (lf 8117540252421261557782) (lf 598033)) (node (lf 103915728511117) (lf 11543412780) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 9371864826031473524794) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257833) (lf 1044959922079203408) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456911) (lf 376837) (lf 8560118000500578123808) (lf 11879456911)) (node (lf 828761849185206420) (lf 117661569302606) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 102762974726248130400632900) (lf 9298140915524447191126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 909417) (lf 7231790287708884205582) (lf 909417) (lf 909417))) (node (node (lf 6107389979) (lf 112159112134702) (lf 7231970450385677025328) (lf 6107389979)) (node (lf 103916399665325) (lf 7600977387255553949740) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057755) (lf 1022399588717477908) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523800639) (lf 8560117990604973473806) (lf 8523800639) (lf 8523800639))) (node (node (lf 30239724216359) (lf 1026932874152804428) (lf 8560289158177139441734) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 8264961099116549947444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321753) (lf 1044959919126413348) (lf 6510321753) (lf 6510321753)) (node (lf 3391797) (lf 8191291198819703324692) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3309885) (lf 7674566193072293806102) (lf 155655)) (node (lf 7046766631) (lf 126452763508820) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 8265123228703135580212) (lf 7047159881) (lf 7047159881)) (node (lf 8302034753247350751392) (lf 1022438073504071728) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3539303) (lf 8117396139432208695322) (lf 1006739467)) (node (lf 1450033) (lf 17046683694) (lf 1450033) (lf 1450033)) (node (lf 122609573945487) (lf 8486430127586663841868) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941675) (lf 7231790286609372577804) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 1089620) (lf 7969930276531855818784) (lf 14161207443)) (node (lf 855785096552530070) (lf 123159932829786) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 119311441649815) (lf 9372081019704308629600) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 6051225688587089690638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228079639) (lf 927840484519739397) (lf 8191327243009885143088) (lf 4228079639)) (node (lf 17114325179) (lf 1144013269854748718) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 1022408384944848918) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 8191327224318187470862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3440973) (lf 8117360108436166410262) (lf 1335435)) (node (lf 15637881001) (lf 1026940570734198874) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 8265060179407863906358) (lf 14698520779) (lf 14698520779)) (node (lf 107598382910851810972958756) (lf 1022435875286089788) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9887797121270329483268) (lf 3473779) (lf 8117540254620284813338) (lf 9887797121270329483268)) (node (lf 12550856883) (lf 12214501430) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 9371954907919625748556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389501029) (lf 7674566187574735667212) (lf 8389501029) (lf 8389501029))) (node (node (lf 118209782145171) (lf 16912523388) (lf 7231970443788607258660) (lf 118209782145171)) (node (lf 1515689) (lf 819749693805674540) (lf 1515689) (lf 1515689)) (node (lf 14564384969) (lf 1022424876948422668) (lf 14564384969) (lf 14564384969)) (node (lf 7986798679) (lf 7231844330904412749838) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813457) (lf 981884780365135877) (lf 7969885255928744820796) (lf 15100813457)) (node (lf 104466222547104) (lf 112155823800366) (lf 104466222547104) (lf 104466222547104)) (node (lf 8523604047) (lf 1022424877887946778) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 6051252713483388846100) (lf 3408159) (lf 3408159)))) (node (node (node (lf 319495) (lf 3359063) (lf 7969849206241004863510) (lf 319495)) (node (lf 33538393350157) (lf 1144039658738401380) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 9298167919530025418806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071984270166999238) (lf 1130531062973005892) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1140973581) (lf 3408255) (lf 7010555469509138186272) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 138550948364346) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 9371954909019137376334) (lf 6107619411) (lf 6107619411)) (node (lf 909391) (lf 8191291194421656813580) (lf 909391) (lf 909391))) (node (node (lf 10268893333) (lf 1008900883457245228) (lf 7674674288259443916838) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 6863008545114027376684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 1022418280012775438) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056379) (lf 6936768483318561112078) (lf 2056379) (lf 2056379))) (node (node (lf 95119098552483) (lf 1008908580038639674) (lf 8560226103384309628990) (lf 95119098552483)) (node (lf 125907840311491) (lf 1008926169741606958) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1022439171941974048) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8191147083631627206676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187975) (lf 3490139) (lf 6493974574551758274586) (lf 1187975)) (node (lf 6936768500368374268044) (lf 125355869110316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 963872580610719802) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893027) (lf 999920070199853148) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 12080685108) (lf 8191201133424225517600) (lf 14026940557)) (node (lf 34638441930791) (lf 126457662455886) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400518164) (lf 8486529212276024311894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 892977) (lf 5682272792713718054926) (lf 892977) (lf 892977))) (node (node (lf 119857170497674) (lf 8926167086) (lf 7231979457584931782704) (lf 119857170497674)) (node (lf 16980091061) (lf 9298086849239174463532) (lf 16980091061) (lf 16980091061)) (node (lf 53332555767885) (lf 1022413882368851988) (lf 53332555767885) (lf 53332555767885)) (node (lf 140203773386943) (lf 8191201123528620867598) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88858040197222780681601030) (lf 113255335444485) (lf 8560280156475442823248) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 7527109350565335220276) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510321697) (lf 1022420480646676518) (lf 6510321697) (lf 6510321697)) (node (lf 3522869) (lf 6051225692985136201750) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 6789140491931134230550) (lf 286739)) (node (lf 3825606697) (lf 139646903238740) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 9371972909123995729972) (lf 15638012103) (lf 15638012103)) (node (lf 1013430876934635680) (lf 1044959919931719728) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10403029131) (lf 3441003) (lf 8191201130125690634266) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 113261777895476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131406606491791) (lf 1008918473160163404) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958059) (lf 5682272791614206427148) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 14362402902) (lf 8117540257918819696672) (lf 1220629)) (node (lf 1515577) (lf 139652607492186) (lf 1515577) (lf 1515577)) (node (lf 999917878962176150) (lf 9372081023002843512934) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1859763) (lf 7010456380421731205134) (lf 1859763) (lf 1859763))) (node (node (lf 6375858203) (lf 1008905281503756340) (lf 7674692312553558081592) (lf 6375858203)) (node (lf 12819341497) (lf 1008906378532012078) (lf 12819341497) (lf 12819341497)) (node (lf 6510338135) (lf 1022424877619511318) (lf 6510338135) (lf 6510338135)) (node (lf 3260685) (lf 5903633724897170210836) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3408207) (lf 7010591492808599076886) (lf 1597603)) (node (lf 11611234467) (lf 1135026961925505114) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 9298086854736732602422) (lf 13893197963) (lf 13893197963)) (node (lf 128108474179749) (lf 936853182742134846) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918813498284261508) (lf 3449251) (lf 6493992592248802672672) (lf 918813498284261508)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573265) (lf 9372081008709192351820) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389500973) (lf 6936714439023520940044) (lf 8389500973) (lf 8389500973))) (node (node (lf 963870386017198214) (lf 17046683655) (lf 8191210142822503530532) (lf 963870386017198214)) (node (lf 94905178124558541550665770) (lf 1135001672419229740) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 1022438071088152588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1900760) (lf 8560009904213916385294) (lf 1900760) (lf 1900760))) (node (node (lf 11476967587) (lf 1035927978779656246) (lf 8560226102284798001212) (lf 11476967587)) (node (lf 13356277955) (lf 1035940071326973998) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 1022407286104293408) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244321) (lf 8117288049742616723476) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3490135) (lf 8191237156723686408214) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1144052852273938437) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 9298194941127789690934) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 1022439174492110918) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3539327) (lf 8117360113933724549152) (lf 2214731789)) (node (lf 101716973740197) (lf 117661435084876) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 1135024762163740756) (lf 14698569923) (lf 14698569923)) (node (lf 7449927727) (lf 5534689832924518449166) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780629) (lf 1135001673023848492) (lf 8191210143922015158310) (lf 10805780629)) (node (lf 33539064504365) (lf 9371765739143089799212) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 1022425976594284558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389369917) (lf 7674638246268285353998) (lf 8389369917) (lf 8389369917))) (node (node (lf 125906229469349) (lf 927853682350473292) (lf 7674737355146901635140) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 1135030259721961518) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690051105) (lf 1022418281489170468) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457327) (lf 7674692292762348781588) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3514795) (lf 7674566195271317061658) (lf 1187973)) (node (lf 8707709974640019669132) (lf 12080021550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1144016568389894202) (lf 44535523106831) (lf 44535523106831)) (node (lf 909411) (lf 1044959923018727518) (lf 909411) (lf 909411))) (node (node (lf 7674638256168252850316) (lf 12214919222) (lf 7969849211738563002400) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 14630469716) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317923927) (lf 9298167939321234718810) (lf 65427317923927) (lf 65427317923927)) (node (lf 663601) (lf 6493929531958414721038) (lf 663601) (lf 663601))) (node (node (lf 981886983751221386) (lf 119855693643822) (lf 8117423173124600873008) (lf 981886983751221386)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 12839492374438441812044) (lf 1022421578950361108) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 1148555359906676926) (lf 8117423154432903200782) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127004935774371) (lf 981897977390645326) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489772093574) (lf 9371783757939645825076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510223393) (lf 1022431475763118118) (lf 6510223393) (lf 6510223393)) (node (lf 3522871) (lf 7231817313704694988822) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 6494001593950499291158) (lf 1204357)) (node (lf 11879653543) (lf 1026938371845161046) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 7527109351664846848054) (lf 14564335817) (lf 14564335817)) (node (lf 1892579) (lf 1022431476971077688) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3285391) (lf 8191210137324945391642) (lf 13624270987)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 8486466156383682871372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056363) (lf 7674521151578461880332) (lf 2056363) (lf 2056363))) (node (node (lf 810731505810817156) (lf 15033491552) (lf 8560289137286418513952) (lf 810731505810817156)) (node (lf 1405154423310975000) (lf 139653010145376) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777753) (lf 1022401787203895308) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 8117261024846317568014) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375858191) (lf 837769595174993974) (lf 8191291218610912624696) (lf 6375858191)) (node (lf 12819308705) (lf 918836583665713198) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451415) (lf 1022438071759241238) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 6936651393026784149524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3539279) (lf 7010609507207108591638) (lf 303109)) (node (lf 12550758539) (lf 1135030260460388448) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 1144014369366638646) (lf 51132727140421) (lf 51132727140421)) (node (lf 1044961022799544484) (lf 1022425980218163268) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 3154255887) (lf 3391869) (lf 8117306070738196004896) (lf 3154255887)) (node (lf 33538661834789) (lf 112162668904506) (lf 33538661834789) (lf 33538661834789)) (node (lf 8265082710607389065360) (lf 8486466157483194499150) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906676909) (lf 7674638245168773726220) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 810742499852582956) (lf 7674737337554715590692) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 7527082324569524437036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961290) (lf 675618016075104270) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 15571026104) (lf 8191093037137563779086) (lf 15571026104) (lf 15571026104))) (node (node (lf 12013887651) (lf 1144014369970962486) (lf 7969876249829001691198) (lf 12013887651)) (node (lf 14161633475) (lf 1135020364117164078) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 1022418281220735008) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227941) (lf 6936714443421567451156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335877) (lf 3227993) (lf 7969930271034297679894) (lf 335877)) (node (lf 103915460059301) (lf 100067101294636) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 7896125300132025040954) (lf 121510062301325) (lf 121510062301325)) (node (lf 7047258153) (lf 1022435876628267088) (lf 7047258153) (lf 7047258153))) (node (node (lf 5436088337) (lf 100064618266629) (lf 7231952427191074488352) (lf 5436088337)) (node (lf 101716973625493) (lf 126457528238156) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 1135032458745249876) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718439) (lf 6493920524759159963662) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 100059182383109) (lf 6936804530807277813808) (lf 14563942553)) (node (lf 1423171021246464044) (lf 7896044227642150830124) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956382669815962) (lf 1022435872199081998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000063164) (lf 6936804512115580141582) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 8412526037914533249156) (lf 981896874993221637) (lf 8191345268403510935620) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 1144040757645852718) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338129) (lf 1022425978070679588) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253521) (lf 3457381) (lf 8191093043734633545754) (lf 1253521)) (node (lf 34637904994319) (lf 13825065006) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 9298140900131284402234) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083))) (node (node (lf 3422724115) (lf 13690830853) (lf 7674728328156437577760) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 16912449620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 9371972930014716657754) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 7231799294908138962958) (lf 958547) (lf 958547))) (node (node (lf 6375612443) (lf 126452763508782) (lf 7674728336952530599984) (lf 6375612443)) (node (lf 4228341807) (lf 9371972904725949218860) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218701) (lf 1022431474555158548) (lf 139103322218701) (lf 139103322218701)) (node (lf 211114689265760) (lf 8560172033800502018062) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 1035920284480454790) (lf 1135020364721520718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 8486421107193269551156) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179345) (lf 1022420481317765168) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277113) (lf 8117261029244364079126) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 6936696430122569564182) (lf 286725)) (node (lf 2751782949) (lf 123154362794068) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1026919677798547508) (lf 7047028805) (lf 7047028805)) (node (lf 123709890896033) (lf 1130512369932877872) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1646761) (lf 3424615) (lf 8191147086930162090010) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 15301640238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945543) (lf 927853679062138956) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941731) (lf 8559928838321111941132) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 13825515598) (lf 8117459193125526880288) (lf 14161191059)) (node (lf 105015642841255) (lf 126458199326806) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 9371972933313251541088) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 8191029986742780477454) (lf 811091) (lf 811091))) (node (node (lf 6375612431) (lf 139647037456430) (lf 8560181059691454447664) (lf 6375612431)) (node (lf 8523341879) (lf 98961684070446) (lf 8523341879) (lf 8523341879)) (node (lf 138553297944780) (lf 1130531059751780372) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 8191291195521168441358) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3342663) (lf 7010555464011580047382) (lf 1335431)) (node (lf 15637749925) (lf 1008926172224684122) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 7600977392753112088630) (lf 6107553867) (lf 6107553867)) (node (lf 57731139018789) (lf 1022424880169648188) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 8117504225823265783834) (lf 9887652990688889487364)) (node (lf 12550840499) (lf 102266795671606) (lf 12550840499) (lf 12550840499)) (node (lf 5436465229) (lf 8412724216084984234060) (lf 5436465229) (lf 5436465229)) (node (lf 1024109) (lf 6493974566855176880140) (lf 1024109) (lf 1024109))) (node (node (lf 1237015) (lf 15435874309) (lf 7231952429390097743908) (lf 1237015)) (node (lf 1515701) (lf 139653412798566) (lf 1515701) (lf 1515701)) (node (lf 12691792317210304249880) (lf 1130500272888872972) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800679) (lf 6789122473134578204686) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 100064484294710) (lf 8191210156016643063868) (lf 1318945)) (node (lf 12416589985) (lf 1135009369000722478) (lf 12416589985) (lf 12416589985)) (node (lf 69825364418639) (lf 1022407285701640218) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 5903651739295679725588) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3424597) (lf 8191201127926667378710) (lf 1613957)) (node (lf 33538124898317) (lf 1135032459349426276) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947140) (lf 8412697182392592056374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563297027211302) (lf 1022438074846249028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113259362508934) (lf 3539325) (lf 7674593220167616217120) (lf 113259362508934)) (node (lf 33538661720085) (lf 123157785346106) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 9371927887421373104206) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8191210129628363997196) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 927836086473162757) (lf 7010555472807673069606) (lf 5972893717)) (node (lf 105015911211163) (lf 8486313016404165951532) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350227) (lf 1022408384407977998) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072827) (lf 8117315068041846112270) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 102263507550266) (lf 7969930293024530235454) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 139646433132590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144037465621479630) (lf 1022435873407041568) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309863) (lf 7305658332095684329492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3391835) (lf 8191327228716233981974) (lf 598041)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 927843783457488954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241481) (lf 1022438076188426328) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940559) (lf 1089582) (lf 7231970441589584003104) (lf 14026940559)) (node (lf 846776247694688404) (lf 119860592590926) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762089264516544363790356) (lf 9371927891819419615318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449944145) (lf 7674512145478718750734) (lf 7449944145) (lf 7449944145))) (node (node (lf 120409073868947) (lf 113254932529157) (lf 7674692308155511570480) (lf 120409073868947)) (node (lf 139100906021045) (lf 8265060173910305767468) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398294605) (lf 1022405086275698708) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523735103) (lf 7010609502809062080526) (lf 8523735103) (lf 8523735103))) (node (node (lf 56628540153895) (lf 1035940073407561804) (lf 8117540284307098763344) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 8412535051706494795828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332555800609) (lf 1022413883576811558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424565) (lf 8191327227616722354196) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8117288050842128351254) (lf 155659)) (node (lf 3288670245) (lf 138546787287045) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 9298140896832749518900) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714764448) (lf 1130524464560963632) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1812045835) (lf 3309929) (lf 8191183115727181119514) (lf 1812045835)) (node (lf 3288719405) (lf 100067638165556) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 9371873843126332932172) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958115) (lf 7305577262904345001996) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 688135) (lf 8117504229121800667168) (lf 12013756563)) (node (lf 828762948696850582) (lf 125358956118106) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122609976631447) (lf 9298194966416557129828) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 6493947546356924235790) (lf 2056419) (lf 2056419))) (node (node (lf 6375563287) (lf 98961684070405) (lf 8191345257408394657840) (lf 6375563287)) (node (lf 17114325175) (lf 837769590141796398) (lf 17114325175) (lf 17114325175)) (node (lf 53332690034767) (lf 1022413882503069718) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 8191345238716696985614) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3457357) (lf 8191147084731138834454) (lf 1597579)) (node (lf 3154485291) (lf 1035947769988956250) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 8412634131997808754742) (lf 13758980235) (lf 13758980235)) (node (lf 107598678058756990325784612) (lf 1022438074309378108) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112711552835723) (lf 3506547) (lf 8191327230915257237530) (lf 112711552835723)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 8486529206778466173004) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315693645) (lf 8117288045344570212364) (lf 7315693645) (lf 7315693645))) (node (node (lf 819738705199775878) (lf 16912539772) (lf 7674692301558441803812) (lf 819738705199775878)) (node (lf 1515673) (lf 837764092583591980) (lf 1515673) (lf 1515673)) (node (lf 14564384921) (lf 1022425976460066828) (lf 14564384921) (lf 14564384921)) (node (lf 7986798647) (lf 7674566188674247294990) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108083344) (lf 1008906381015384118) (lf 8191246184813662093372) (lf 123156108083344)) (node (lf 104465954111648) (lf 963882476215304238) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025195735) (lf 1022431474957811738) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490079) (lf 6789122476433113088020) (lf 3490079) (lf 3490079)))) (node (node (node (lf 581639) (lf 3408215) (lf 8117423158830949711894) (lf 581639)) (node (lf 33538124849165) (lf 1135033558861054054) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 9371954895824997842998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071984270166999206) (lf 1022431477910601798) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 2214731791) (lf 3441023) (lf 7231916398394055458848) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 139650460008506) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 9298194954321929224270) (lf 14698602707) (lf 14698602707)) (node (lf 909359) (lf 8191327223218675843084) (lf 909359) (lf 909359))) (node (node (lf 10805780631) (lf 1026915279751708677) (lf 7674701309857208188966) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 7527091331768779194412) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 1022420479036063758) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 7010555459613533536270) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499043) (lf 1026922976333217797) (lf 8117540274411494113342) (lf 99517413499043)) (node (lf 125907840344261) (lf 1026940568519524398) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051161) (lf 1044959918857977888) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522861) (lf 7674674278363839266836) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253511) (lf 3539291) (lf 6936696432321592819738) (lf 1253511)) (node (lf 8707709976289488486564) (lf 126455380754476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1008908577555513402) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007725) (lf 1022439175968505948) (lf 1007725) (lf 1007725))) (node (node (lf 11879587985) (lf 12080021511) (lf 8560136014899087638560) (lf 11879587985)) (node (lf 34638441930775) (lf 138552290541646) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 9298185951520720978006) (lf 1761367) (lf 1761367)) (node (lf 860241) (lf 5903633721598635327502) (lf 860241) (lf 860241))) (node (node (lf 119859250946194) (lf 117653515911173) (lf 7305766433879904206896) (lf 119859250946194)) (node (lf 16980091053) (lf 1135001672419541036) (lf 16980091053) (lf 16980091053)) (node (lf 68725987057749) (lf 1022418280415428628) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204511707358) (lf 8560136005003482988558) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 88859811084653856798556166) (lf 113258623828046) (lf 8560289163674697580624) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 837768492375031860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510288977) (lf 1022421580158320678) (lf 6510288977) (lf 6510288977)) (node (lf 3408183) (lf 6493947550754970746902) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 6936714444521079078934) (lf 548883)) (node (lf 7046832169) (lf 981902372551442437) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 9298194940028278063156) (lf 14027399365) (lf 14027399365)) (node (lf 827491) (lf 1022420481854636088) (lf 827491) (lf 827491))) (node (node (lf 11476770955) (lf 3457387) (lf 7674701303260138422298) (lf 11476770955)) (node (lf 11879686313) (lf 12080283700) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 1135019264605585484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859787) (lf 5903633720499123699724) (lf 1859787) (lf 1859787))) (node (node (lf 10182836929063844724740) (lf 14630469637) (lf 8191327234213792120864) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 125359358771296) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 972895731106496662) (lf 1022395190134030348) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1728691) (lf 7231817309306648477710) (lf 1728691) (lf 1728691))) (node (node (lf 4228046863) (lf 1026919677798285317) (lf 7674701319752812838968) (lf 4228046863)) (node (lf 12819341489) (lf 1026920777309929518) (lf 12819341489) (lf 12819341489)) (node (lf 6510338127) (lf 1022425977131155478) (lf 6510338127) (lf 6510338127)) (node (lf 3293453) (lf 6051207677487115059220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7674674279463350894614) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1026943869269082208) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 9371873831031705026614) (lf 14698504387) (lf 14698504387)) (node (lf 1062977070778040516) (lf 1022431477373730878) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 918828891447050372) (lf 3187075) (lf 6789140497428692369440) (lf 918828891447050372)) (node (lf 6863008549520194945170) (lf 126456051843126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556937) (lf 963883575726997582) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315497005) (lf 7674584201973245181964) (lf 7315497005) (lf 7315497005))) (node (node (lf 963870385950048390) (lf 17046757502) (lf 7674728330355460833316) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1144008871808188460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1022439170599796748) (lf 1794139) (lf 1794139)) (node (lf 1900728) (lf 6936714440123032567822) (lf 1900728) (lf 1900728))) (node (node (lf 12013838499) (lf 1135007169977434117) (lf 8191327249606954909756) (lf 12013838499)) (node (lf 14161584323) (lf 1144026463994478638) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 1022408385615937568) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277089) (lf 8191075026037589147668) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3539287) (lf 8560172038198548529174) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 1144052852877934716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 9371981917422762115126) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047274597) (lf 1044959921408114758) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288473613) (lf 3244417) (lf 8191147090228696973344) (lf 3288473613)) (node (lf 103915996995749) (lf 119860458373196) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 1008926169741606996) (lf 14698569875) (lf 14698569875)) (node (lf 8523735119) (lf 5682263785514463297550) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 1144008871808172037) (lf 7674728331454972461094) (lf 12416393365)) (node (lf 68723570860085) (lf 7527109346167288709164) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 936826794463068174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 8117360104038119899150) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229502117) (lf 112155823800325) (lf 8191291225207982391364) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 1144037459110920238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690018385) (lf 1022420480512458788) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506479) (lf 7231979442191768993812) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1253509) (lf 3375461) (lf 8117288053041151606810) (lf 1253509)) (node (lf 8707709976289488437388) (lf 12214255662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 9298122885732774887482) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007727) (lf 1130531064717836382) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 12482723845) (lf 8117423164328507850784) (lf 1204243)) (node (lf 34638307581975) (lf 15033172052) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 9371954915616207143002) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577299093589848621104) (lf 6789077437138304417806) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 2214813719) (lf 123154228576302) (lf 8191210149419573297200) (lf 2214813719)) (node (lf 34638576148527) (lf 9298140892434703007788) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890977997) (lf 1022424877485293588) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040509) (lf 8191210130727875624974) (lf 1040509) (lf 1040509))) (node (node (lf 127005875314855) (lf 1026933971449659397) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 918833285667848244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025212121) (lf 1022435873809694758) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178809) (lf 7305604289999667413014) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 7305658333195195957270) (lf 1335429)) (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 837769591886659638) (lf 15638077641) (lf 15638077641)) (node (lf 1859779) (lf 1022438074040942648) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3408241) (lf 8560145018799807512602) (lf 11476885643)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 9371909871923351961676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1663147) (lf 8117243009348296425484) (lf 1663147) (lf 1663147))) (node (node (lf 83572884127876) (lf 15301640197) (lf 6789194542823244169252) (lf 83572884127876)) (node (lf 12416639157) (lf 126459138850916) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 1022405085738827788) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566517) (lf 8191048001141289992206) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844508694) (lf 918834388467810358) (lf 8191327247407931654200) (lf 10551960982613844508694)) (node (lf 12819243169) (lf 102260219002926) (lf 12819243169) (lf 12819243169)) (node (lf 6376087639) (lf 999881587292880918) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 7010438369321756573716) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3211601) (lf 7305757412386998288406) (lf 565253)) (node (lf 837764100167843978) (lf 1144037459715145824) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 8486466144289054965814) (lf 44535388872717) (lf 44535388872717)) (node (lf 1062975421309026468) (lf 936856481277018180) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5301985295) (lf 3416479) (lf 8191093047033168429088) (lf 5301985295)) (node (lf 33538661834773) (lf 113262180548666) (lf 33538661834773) (lf 33538661834773)) (node (lf 941365585509941392) (lf 9298122896727891165262) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980484301) (lf 8117360102938608271372) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410071) (lf 810742494416699399) (lf 8191291207615796346916) (lf 3825410071)) (node (lf 105016045559963) (lf 810742496564248620) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 1022399588314824718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1024123) (lf 8560027918612425900046) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 918836583665713157) (lf 8117450202418946539582) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1144027563506122798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 1022420480244023328) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260709) (lf 7231862348601457147924) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598021) (lf 3277145) (lf 8117504223624242528278) (lf 598021)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 8043699252721969889338) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282128667113555558440) (lf 1022438075651555408) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436219409) (lf 138547525812229) (lf 7674674284960909033504) (lf 5436219409)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 1135033558256894036) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911055) (lf 6789068429939049660430) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139161) (lf 100064484048942) (lf 7010591507102250238000) (lf 14564139161)) (node (lf 12685107381) (lf 8264979109117012951084) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 1022438071222370318) (lf 1810525) (lf 1810525)) (node (lf 139104999932092) (lf 7010591488410552565774) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 8412526040113556504708) (lf 981896877879017548) (lf 8560289157077627813956) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1144052852273938478) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332689952801) (lf 1022431475628900388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 7674728321559367811092) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384593) (lf 3506533) (lf 6936768489915630878746) (lf 1384593)) (node (lf 61026184060943) (lf 688174) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 9298167921729048674362) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811051) (lf 6051171644292049518604) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 13691297868) (lf 8117450185926272122912) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 17046683732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 9298194960918998990938) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958515) (lf 7305586271203111387150) (lf 958515) (lf 958515))) (node (node (lf 2214780943) (lf 138546786975749) (lf 8117450194722365145136) (lf 2214780943)) (node (lf 69823216705583) (lf 9298194935630231552044) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135030266232520908) (lf 1022435872601735188) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3416479) (lf 8191246159524894654478) (lf 3416479) (lf 3416479))) (node (node (lf 8486322021408760414342) (lf 117653516222469) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 9298077846437966217268) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179297) (lf 855780692867924016) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309881) (lf 8191048005539336503318) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 7010483406417541988374) (lf 548869)) (node (lf 3288670247) (lf 125351037140997) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 1135006070466052148) (lf 5973352521) (lf 5973352521)) (node (lf 123709622460577) (lf 1022431476434206768) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 8560081968405024210970) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 15435874350) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 8265069198701746569292) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056429) (lf 5903624713299868942348) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 13825531982) (lf 8191246169420499304480) (lf 10403111059)) (node (lf 105015642841239) (lf 138552827412566) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 9298194964217533874272) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 8559964868217642598414) (lf 811059) (lf 811059))) (node (node (lf 6375858209) (lf 918833285130780677) (lf 8117504237917893689392) (lf 6375858209)) (node (lf 8523341871) (lf 981883680853491758) (lf 8523341871) (lf 8523341871)) (node (lf 138553499295948) (lf 1022401787874983958) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211529) (lf 8560226076996030562318) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3375437) (lf 7231916392896497319958) (lf 1597575)) (node (lf 12416589993) (lf 1008926172358901850) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 7896125297933001785398) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076773038304280644) (lf 1022425979681292348) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 8191291202118238208026) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 6510223439) (lf 8486511192379956658252) (lf 6510223439) (lf 6510223439)) (node (lf 893005) (lf 6936696424625011425292) (lf 893005) (lf 893005))) (node (node (lf 5838921751) (lf 15436128358) (lf 7674674287159932289060) (lf 5838921751)) (node (lf 12416622761) (lf 139654889193596) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 1022418279878557708) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 6936696425724523053070) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297089471455625232) (lf 963870381587218437) (lf 7674728343549600366652) (lf 1297089471455625232)) (node (lf 104466222612656) (lf 1144016568389681198) (lf 104466222612656) (lf 104466222612656)) (node (lf 6376054863) (lf 1022413882771505178) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 7674539170375017906196) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3473749) (lf 7231979443291280621590) (lf 122887)) (node (lf 33538393350181) (lf 1144039658134208517) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 9298140897932261146678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407277777095) (lf 1022439174357893188) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113259295359110) (lf 3359103) (lf 8191102054232423186464) (lf 113259295359110)) (node (lf 64324987297813) (lf 125356808634426) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 8486511193479468286030) (lf 5839167571) (lf 5839167571)) (node (lf 909415) (lf 7674728317161321299980) (lf 909415) (lf 909415))) (node (node (lf 3825475609) (lf 963864887183458348) (lf 8117360117232259432486) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 9297969755648862617644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350219) (lf 1022413881966198798) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089211) (lf 8191102044336818536462) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 963872580610506757) (lf 8117504245614475083838) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 981902372551442478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621446862) (lf 1022438072430329888) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3391789) (lf 6789194534027151147028) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598057) (lf 3440987) (lf 8191345243114743496726) (lf 598057)) (node (lf 103915460010125) (lf 119858310889516) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 8265069188806141919290) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241449) (lf 1022439175700070488) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715085) (lf 1105966) (lf 7674692299359418548256) (lf 10805715085)) (node (lf 846777897163456660) (lf 123159127523406) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 102762974708232082422267924) (lf 9298167937122211463254) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449944113) (lf 8191020979543525720078) (lf 7449944113) (lf 7449944113))) (node (node (lf 120409073868939) (lf 113258623778862) (lf 8191201142220318539824) (lf 120409073868939)) (node (lf 139100906021037) (lf 9298077842039919706156) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605909) (lf 1022407285298987028) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523604031) (lf 7674692289463813898254) (lf 8523604031) (lf 8523604031))) (node (node (lf 30239724199971) (lf 1135019264605519877) (lf 8191327260602071187536) (lf 30239724199971)) (node (lf 118211393167559) (lf 9297978767246163886132) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510321745) (lf 792724802137096230) (lf 6510321745) (lf 6510321745)) (node (lf 3473717) (lf 8191345242015231868948) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 8191075027137100775446) (lf 286731)) (node (lf 3825541157) (lf 138547525812308) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 9298167918430513791028) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976714698912) (lf 1022439173015715888) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2885787659) (lf 3359083) (lf 7010609509406131847194) (lf 2885787659)) (node (lf 3288703017) (lf 102266661453876) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 963882476215369804) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 1106004) (lf 8191291205416773091360) (lf 14161240211)) (node (lf 855785096552431766) (lf 126458467762266) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976533143) (lf 9371981942711529554020) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 6789095451536813932558) (lf 2056403) (lf 2056403))) (node (node (lf 4228079631) (lf 963869282075574277) (lf 8560280138883256778800) (lf 4228079631)) (node (lf 140200551866551) (lf 918834384642424878) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338139) (lf 1022418280549646358) (lf 6510338139) (lf 6510338139)) (node (lf 3195149) (lf 8560289127390813863950) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3490125) (lf 8560081966206000955414) (lf 1335443)) (node (lf 3959791659) (lf 1135026961187028997) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 9371864823832450269238) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076771388835266596) (lf 1044959920737026108) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552868493) (lf 3539315) (lf 8191345245313766752282) (lf 112711552868493)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 114912858316945) (lf 9371972922318135263308) (lf 114912858316945) (lf 114912858316945)) (node (lf 7315693613) (lf 8191075021639542636556) (lf 7315693613) (lf 7315693613))) (node (node (lf 963853893275631750) (lf 17046683653) (lf 8560136017098110894116) (lf 963853893275631750)) (node (lf 1531963) (lf 918828887084220460) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1022431474018287628) (lf 15101272265) (lf 15101272265)) (node (lf 7986667575) (lf 8117288046444081840142) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 1026920777309929477) (lf 7969930291925018607676) (lf 2617548835)) (node (lf 103366442483872) (lf 1008918473160097838) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025195727) (lf 1022438072027676698) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522847) (lf 6936696429023057936404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1171591) (lf 3424599) (lf 8191210135125922136086) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 8486529194683838267446) (lf 121510062301387) (lf 121510062301387)) (node (lf 1044962122311188646) (lf 1022435875957178438) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 3288473615) (lf 3473791) (lf 7305703374689027883040) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 113263388508236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 9372081009808703979598) (lf 14430134467) (lf 14430134467)) (node (lf 8523735143) (lf 8191345237617185357836) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 1026915281966759980) (lf 7969849215037097885734) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 819749695819005996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 855762001170251790) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389566557) (lf 7231916388498450808846) (lf 8389566557) (lf 8389566557))) (node (node (lf 99517413531813) (lf 1135009369000722437) (lf 8191327250706466537534) (lf 99517413531813)) (node (lf 918844288368394372) (lf 1135026961187029038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690051153) (lf 1022408385884373028) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408175) (lf 8117396136133673811988) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384583) (lf 3277149) (lf 7010483408616565243930) (lf 1384583)) (node (lf 8707655931444491223180) (lf 138550008840236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1026922976333430842) (lf 1695823) (lf 1695823)) (node (lf 893003) (lf 1130525567025397852) (lf 893003) (lf 893003))) (node (node (lf 14027071633) (lf 12080701492) (lf 7231979448788838760480) (lf 14027071633)) (node (lf 31339772698647) (lf 139651802185806) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 9298194958719975735382) (lf 48934106587207) (lf 48934106587207)) (node (lf 860209) (lf 6051207674188580175886) (lf 860209) (lf 860209))) (node (node (lf 119859250946186) (lf 117656670355502) (lf 7674701315354766327856) (lf 119859250946186)) (node (lf 139100905971885) (lf 1144008871808499756) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725987057741) (lf 1022420479438716948) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204511707326) (lf 7674701296663068655630) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 88859811120682653817520134) (lf 963883575726948357) (lf 8191345279398627213400) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 8264979113515059462196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332287299617) (lf 1022424878693253158) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 6936669408524805292054) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3293509) (lf 8117306065240637866006) (lf 548899)) (node (lf 7046897705) (lf 1008923973201428566) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 9371981916323250487348) (lf 14564270277) (lf 14564270277)) (node (lf 843875) (lf 1022421581366280248) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3506539) (lf 7969849208440028119066) (lf 10403045515)) (node (lf 11879686289) (lf 117659824472116) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 1144026463994544204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859755) (lf 6493929530858903093260) (lf 1859755) (lf 1859755))) (node (node (lf 10182981044251920580612) (lf 14630838362) (lf 8191345248612301635616) (lf 10182981044251920580612)) (node (lf 11511025036863824265240) (lf 126458870415456) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917878962077846) (lf 1022398488668962828) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 137454121795762) (lf 7674539167076483022862) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 6375530511) (lf 1135006070465789957) (lf 8191210153817619808312) (lf 6375530511)) (node (lf 12819341473) (lf 1135007169977434158) (lf 12819341473) (lf 12819341473)) (node (lf 8523620447) (lf 1022431474689376278) (lf 8523620447) (lf 8523620447)) (node (lf 3326221) (lf 6493929535256949604372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3457359) (lf 8117396137233185439766) (lf 106501)) (node (lf 11611234443) (lf 1026943869403299936) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1008906378532257846) (lf 14698504331) (lf 14698504331)) (node (lf 1062977070778040484) (lf 1022435875420307518) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 918828891648401540) (lf 3219847) (lf 6936714450018637217824) (lf 918828891648401540)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1135020364117213262) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484325) (lf 8191093036038052151308) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253401) (lf 94566925844524) (lf 7969876235535350530084) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 6715425585324827770924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189211) (lf 1044959917515800588) (lf 52233044189211) (lf 52233044189211)) (node (lf 1769656) (lf 7674584203072756809742) (lf 1769656) (lf 1769656))) (node (node (lf 11476983971) (lf 1135007170581987382) (lf 8191345264005464424508) (lf 11476983971)) (node (lf 13624729795) (lf 981897974504865838) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 1022413883174158368) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293473) (lf 8560009907512451268628) (lf 3293473) (lf 3293473)))) (node (node (node (lf 139269) (lf 3178841) (lf 8117459187627968741398) (lf 139269)) (node (lf 97318390292645) (lf 11543101484) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 9372080996614564446262) (lf 114912724033677) (lf 114912724033677)) (node (lf 57731273498697) (lf 1130531063107223622) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3309953) (lf 8560081971703559094304) (lf 5435957261)) (node (lf 103916265447589) (lf 123158993305676) (lf 103916265447589) (lf 103916265447589)) (node (lf 981902380672499858) (lf 1135026961187029076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735087) (lf 5903624714399380570126) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 98959536537605) (lf 8560226090190170095654) (lf 14563877013)) (node (lf 68723570860077) (lf 7600896322462261133356) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029609626) (lf 1022431474152505358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 8191147080333092323342) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6641602578041397330052) (lf 112159112200268) (lf 8560226106682844512324) (lf 6641602578041397330052)) (node (lf 1026932878649892996) (lf 1144039658134208558) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510338137) (lf 1022424878559035428) (lf 6510338137) (lf 6510338137)) (node (lf 3522863) (lf 8117423157731438084116) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3391845) (lf 8191075029336124031002) (lf 1384581)) (node (lf 34637904994343) (lf 12482723886) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 8265123232001670463546) (lf 52232104501263) (lf 52232104501263)) (node (lf 909387) (lf 5460875833932270125068) (lf 909387) (lf 909387))) (node (node (lf 1543675923) (lf 12483338298) (lf 8191210140623480274976) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 15301640276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 8486529214475047567450) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 6936651389728249266190) (lf 974965) (lf 974965))) (node (node (lf 2214813711) (lf 125351036829701) (lf 8560145030894435418160) (lf 2214813711)) (node (lf 4228341815) (lf 9298167914032467279916) (lf 4228341815) (lf 4228341815)) (node (lf 139103322218715) (lf 1130511268542185492) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040481) (lf 8560145012202737745934) (lf 1040481) (lf 1040481))) (node (node (lf 127005875298467) (lf 1026933973664432206) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 8043699249423435006004) (lf 1646665) (lf 1646665)) (node (lf 123710025212113) (lf 1044959919260631078) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211577) (lf 7674539171474529533974) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 7674593214670058078230) (lf 1597573)) (node (lf 15637749927) (lf 1135024762163740677) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 8264979114614571089974) (lf 15638143177) (lf 15638143177)) (node (lf 1859747) (lf 1022439173552586808) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 3457393) (lf 8560172040397571784730) (lf 13624369291)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 8265123241897275113548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023323630321834) (lf 8191029985643268849676) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 810731505810817156) (lf 15301910628) (lf 6936768495413189017636) (lf 810731505810817156)) (node (lf 12416639157) (lf 138553766936676) (lf 12416639157) (lf 12416639157)) (node (lf 103971162662587912732344344) (lf 1022407284762116108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 8559982882616152113166) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613844508686) (lf 927841584031383557) (lf 8191345261806441168952) (lf 10551960982613844508686)) (node (lf 12685090993) (lf 981886979388424238) (lf 12685090993) (lf 12685090993)) (node (lf 69825364451407) (lf 1022439171270885398) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 7674521155976508391444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3342673) (lf 7674692293861860409366) (lf 1155205)) (node (lf 1417261) (lf 1035953267547095140) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 9298122883533751631926) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273252903) (lf 1022431477776384068) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 8560027928508030550048) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 12482936890) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229322190992) (lf 9371909873022863589454) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980484269) (lf 8191183108030599725068) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 819749699107340332) (lf 8560280132286187012132) (lf 5972893719)) (node (lf 103916399648923) (lf 7896017206044386557996) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 1022401787338113038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040507) (lf 6936723447322287325198) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 927843783054671877) (lf 8560172060188781084734) (lf 1351717)) (node (lf 1613893) (lf 119852807913518) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 1022424878290599968) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309861) (lf 7305649324896429572116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3293529) (lf 8191291199919214952470) (lf 204817)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 8265060181606887161914) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257893) (lf 1130524466708447312) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 11543085061) (lf 8117396142730743578656) (lf 9731956877)) (node (lf 846777897163571364) (lf 139651667968076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972254741) (lf 1144040757645852756) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718415) (lf 6936642382528994508814) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 102258474074117) (lf 8191183127821809025072) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 53332555817045) (lf 1022439170734014478) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548160517701820) (lf 7674674275065304383502) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8412526040113757855876) (lf 1008918475643289676) (lf 8117504250012521594950) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 7527091336166825705524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338081) (lf 1022435873675477028) (lf 6510338081) (lf 6510338081)) (node (lf 3309873) (lf 8191237155624174780436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646737) (lf 3539301) (lf 7010555466210603302938) (lf 1646737)) (node (lf 34637770711055) (lf 14362001454) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 9371954898024021098554) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 614443) (lf 6493893502061884063756) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 13690830855) (lf 8191237162221244547104) (lf 10134659219)) (node (lf 101717107957911) (lf 119861129461846) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038389123694614) (lf 9371981937213971415130) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974947) (lf 7674521152677973508110) (lf 974947) (lf 974947))) (node (node (lf 4228128791) (lf 138547391594542) (lf 8560172052492199690288) (lf 4228128791)) (node (lf 8523341883) (lf 9371981911925203976236) (lf 8523341883) (lf 8523341883)) (node (lf 123160135155916) (lf 1022438071625023508) (lf 123160135155916) (lf 123160135155916)) (node (lf 3514795) (lf 8560181040999756775438) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981128999046) (lf 117656670355540) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047028807) (lf 9371864822732938641460) (lf 7047028807) (lf 7047028807)) (node (lf 123710025113761) (lf 1022421580829409328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 8559982887014198624278) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 7231844335302459260950) (lf 90119)) (node (lf 3825541159) (lf 125353251864660) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1144013269855010868) (lf 7047094345) (lf 7047094345)) (node (lf 1013431976714764496) (lf 1022435874480783408) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3506535) (lf 7674674281662374150170) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 16912449582) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 8412643151291691417676) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941707) (lf 6936642381429482881036) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 688133) (lf 8560181050895361425440) (lf 12013723795)) (node (lf 855785096552530086) (lf 139652339056726) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610110881943) (lf 9371981940512506298464) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 5903651735997144842254) (lf 679987) (lf 679987))) (node (node (lf 1812127759) (lf 918833288956182580) (lf 8191291214212866113584) (lf 1812127759)) (node (lf 12819325111) (lf 1135006070465789998) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 1022405086409916438) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 8117540248023215046670) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3391821) (lf 7674638250666331865110) (lf 1204363)) (node (lf 15637815465) (lf 1026940568519524357) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 8043699250522946633782) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280612) (lf 1022431477239513148) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 8560226083593100328986) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 113261912113206) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 9298167931624653324364) (lf 6510223437) (lf 6510223437)) (node (lf 892973) (lf 7010483400919983849484) (lf 892973) (lf 892973))) (node (node (lf 84023517546404981246148614) (lf 15436144742) (lf 8117396144929766834212) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 810742494416715820) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 1022420478901846028) (lf 15101272279) (lf 15101272279)) (node (lf 8523800631) (lf 7010483402019495477262) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813465) (lf 963870384741597238) (lf 8560172059089269456956) (lf 15100813465)) (node (lf 104466222612640) (lf 927853678659469358) (lf 104466222612640) (lf 104466222612640)) (node (lf 8523604055) (lf 1022421579353014298) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 8191048004439824875540) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3490133) (lf 7674701301061115166742) (lf 188423)) (node (lf 26941055082509) (lf 1144039658604183652) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 9371927874227233570870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 1044959921273897028) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3383707) (lf 8560036935707285307424) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 126456320278586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 9298167932724164952142) (lf 6107603027) (lf 6107603027)) (node (lf 1040495) (lf 7674737324360576057356) (lf 1040495) (lf 1040495))) (node (node (lf 5972959257) (lf 981879282806915079) (lf 8191147093527231856678) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 9371756731943835041836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350171) (lf 1130500273023090702) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056411) (lf 8560036925811680657422) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 963872583764852794) (lf 8191291221909447508030) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1135024762163740718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144036915530088654) (lf 1130524463487221792) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3440941) (lf 6936768486617095995412) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 8560289131788860375062) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 123156845821996) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 9298086856935755857978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1049465172316979368) (lf 1044959922616074328) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456909) (lf 12080021509) (lf 8117414157129253093408) (lf 11879456909)) (node (lf 1499191) (lf 125358150811726) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 9371954913417183887446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 909393) (lf 8559955861018387841038) (lf 909393) (lf 909393))) (node (node (lf 102264984453258) (lf 5637521413) (lf 8560136023695180660784) (lf 102264984453258)) (node (lf 12685058221) (lf 8265069181109560524844) (lf 12685058221) (lf 12685058221)) (node (lf 68725718605901) (lf 1022408384810631188) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457101795695841518534718) (lf 8117414147233648443406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540203047) (lf 1135019265209892940) (lf 8191345275000580702288) (lf 56628540203047)) (node (lf 118211393151171) (lf 9371765743541136310324) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332555735073) (lf 1022418281623388198) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 5903651740395191353366) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 8560009908611962896406) (lf 548875)) (node (lf 7046766629) (lf 139646433132549) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9371954894725486215220) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976446263456) (lf 1130525564072607792) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9597722763) (lf 3391851) (lf 7674692296060883664922) (lf 9597722763)) (node (lf 3288702993) (lf 112162266251316) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 981896874993287244) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958091) (lf 8191020978444014092300) (lf 1958091) (lf 1958091))) (node (node (lf 7748434236364146507923) (lf 14362001413) (lf 8560226086891635212320) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 138553095848026) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999917878962176198) (lf 9372081021903331885156) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1859795) (lf 6936669404126758780942) (lf 1859795) (lf 1859795))) (node (node (lf 6375563279) (lf 981883680853491717) (lf 8560289146082511536176) (lf 6375563279)) (node (lf 139650796044470) (lf 100061195714606) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690001999) (lf 1022421579084578838) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 5682272796012252938260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3359055) (lf 6936804516513626652694) (lf 1597587)) (node (lf 3959808043) (lf 1135026961791287386) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 8265069186607118663734) (lf 14698537163) (lf 14698537163)) (node (lf 130307766132901) (lf 1022424880303865918) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 774698310208405636) (lf 3252619) (lf 8560289133987883630618) (lf 774698310208405636)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 9371981929517390020684) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389501005) (lf 8560009903114404757516) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026202252887867526) (lf 17046741118) (lf 8117423166527531106340) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 94563637510188) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272217) (lf 1022435872064864268) (lf 15101272217) (lf 15101272217)) (node (lf 15638143161) (lf 8191075022739054264334) (lf 15638143161) (lf 15638143161))) (node (node (lf 11208532131) (lf 1026920779524898870) (lf 8191291220809935880252) (lf 11208532131)) (node (lf 4765294659) (lf 1026932871938015278) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 1130525562596212762) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3473751) (lf 8560145016600784257046) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 1144040758250029158) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 9371972910223507357750) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071983720075411622) (lf 1022438074980466758) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957263) (lf 3506559) (lf 7674638256163890004000) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 13690896460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 981902372551442516) (lf 14430134419) (lf 14430134419)) (node (lf 7449927759) (lf 8560289126291302236172) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 1035922481221517356) (lf 8117423167627042734118) (lf 14563877015)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 1022424877082640398) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389566525) (lf 7305703364793423233038) (lf 8389566525) (lf 8389566525))) (node (node (lf 125905692598437) (lf 1135009369605242938) (lf 8191345265104976052286) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 1144034160575987758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338141) (lf 1022413883442593828) (lf 6510338141) (lf 6510338141)) (node (lf 3440943) (lf 8560117993903508357140) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646727) (lf 3318163) (lf 7231844337501482516506) (lf 1646727)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 1135009369000935482) (lf 52232238784583) (lf 52232238784583)) (node (lf 892971) (lf 1044959922884509788) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 12214902838) (lf 7674701306558673305632) (lf 14027202705)) (node (lf 65424767508519) (lf 14362001492) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232775721031) (lf 8412724223781565628506) (lf 52232775721031) (lf 52232775721031)) (node (lf 7047094321) (lf 6124994650483552600078) (lf 7047094321) (lf 7047094321))) (node (node (lf 981886983751221386) (lf 119852807602181) (lf 7969849220534656024624) (lf 981886983751221386)) (node (lf 1135011022429913260) (lf 9298122878036193493036) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718556749) (lf 855765299705135124) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204511576254) (lf 7969849201842958352398) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 88859811120685952419553286) (lf 981897974504865797) (lf 8560289168072744091736) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 9297996781644673400884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510288929) (lf 1022425978204897318) (lf 6510288929) (lf 6510288929)) (node (lf 3473719) (lf 7010456384819777716246) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8191093041535610290198) (lf 1138821)) (node (lf 11342766245) (lf 1026938369496236037) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 9372080995515052818484) (lf 15638012101) (lf 15638012101)) (node (lf 1876195) (lf 1022424879901212728) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3539307) (lf 8117423161029972967450) (lf 11476787339)) (node (lf 97318323159184) (lf 119858847760436) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781587041621250719886) (lf 8412679180088710447180) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056395) (lf 7010438364923710062604) (lf 2056395) (lf 2056395))) (node (node (lf 10182981059645284720644) (lf 15033475168) (lf 8560280130087163756576) (lf 10182981059645284720644)) (node (lf 1405154423445192728) (lf 138553498501216) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 999917328870719638) (lf 1022399588180606988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566565) (lf 7969687072256372719630) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858199) (lf 1144013269854748677) (lf 7674728341350577111096) (lf 6375858199)) (node (lf 12819308721) (lf 1144014369366392878) (lf 12819308721) (lf 12819308721)) (node (lf 52232909938767) (lf 1022435872735952918) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 6789077440436839301140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3490127) (lf 8191183113528157863958) (lf 172037)) (node (lf 12550758563) (lf 1135030260326170720) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1026920777310175286) (lf 1679437) (lf 1679437)) (node (lf 8707908163813707907236) (lf 1044959920871243838) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1171471) (lf 3375485) (lf 7674584212968361459744) (lf 1171471)) (node (lf 31339638579221) (lf 139650191573046) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229322191048) (lf 8412679181188222074958) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 15906676941) (lf 7231916387398939181068) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 810742494416699397) (lf 8117450188125295378468) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 6862999537914772619308) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 1022398488803180558) (lf 52232909840411) (lf 52232909840411)) (node (lf 15571026104) (lf 8117306060842591354894) (lf 15571026104) (lf 15571026104))) (node (node (lf 12013854883) (lf 1144014369366392837) (lf 7674728344649111994430) (lf 12013854883)) (node (lf 14161600707) (lf 1035941170838618158) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 1130500274231050272) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 6493992585651732906004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204805) (lf 3211609) (lf 8560181045397803286550) (lf 204805)) (node (lf 97318390292621) (lf 98967589650476) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 7600977394952135344186) (lf 130306960662733) (lf 130306960662733)) (node (lf 7047258185) (lf 972891875365814352) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288604689) (lf 9060073477) (lf 6936804522011184791584) (lf 3288604689)) (node (lf 103916265447573) (lf 125358016593996) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369429) (lf 1135030259721961556) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449731119) (lf 6124985643284297842702) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 98964972404782) (lf 8560289140584953397286) (lf 12416458905)) (node (lf 68723570810925) (lf 837764094328520748) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224362949183415074970) (lf 936826796073680910) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105000063196) (lf 8560081961807954444302) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 8412490009117514285188) (lf 963882479369502796) (lf 8191327254005001420868) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1135033558256893998) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 882795695173042212) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 8191210134026410508308) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646725) (lf 3424613) (lf 8560009910810986151962) (lf 1646725)) (node (lf 26941189316623) (lf 13690830894) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 8412697184591615311930) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909355) (lf 5682236762817187397644) (lf 909355) (lf 909355))) (node (node (lf 1812111379) (lf 12483354682) (lf 7305793446681575456800) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 15435874388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 9298185953719744233562) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 7010438366023221690382) (lf 958563) (lf 958563))) (node (node (lf 4228128795) (lf 125353251864622) (lf 7305793455477668479024) (lf 4228128795)) (node (lf 69823216705591) (lf 9371954890327439704108) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103053766861) (lf 936830092997951508) (lf 139103053766861) (lf 139103053766861)) (node (lf 1024097) (lf 7674728318260832927758) (lf 1024097) (lf 1024097))) (node (node (lf 819747502366670982) (lf 1135020364117164037) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4899528773) (lf 8265060178308352278580) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212065) (lf 1022418282294476848) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227961) (lf 7969687076654419230742) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8117315072439892623382) (lf 1138823)) (node (lf 11879653541) (lf 1135024762768031830) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 9297996782744185028662) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 8191246166121964421146) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 8412697194487219961932) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 5903651734897633214476) (lf 1941613) (lf 1941613))) (node (node (lf 98966046916740) (lf 15301640199) (lf 7231916400593078714404) (lf 98966046916740)) (node (lf 1515703) (lf 139653278580836) (lf 1515703) (lf 1515703)) (node (lf 12691760790363645214744) (lf 1022408384273760268) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7852564533) (lf 6125039686479826386958) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613844475918) (lf 927841587722567734) (lf 8560280143281303289912) (lf 10551960982613844475918)) (node (lf 12685090977) (lf 1008908577555300398) (lf 12685090977) (lf 12685090977)) (node (lf 6376087631) (lf 1044959918186889238) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 8117243013746342936596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3375445) (lf 7969840199041750106134) (lf 1220741)) (node (lf 33538124898341) (lf 1035953267681312868) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 9371909859828724056118) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798918) (lf 936856482887630916) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 79174434898054) (lf 3473789) (lf 7010510433512864399392) (lf 79174434898054)) (node (lf 33538930286613) (lf 117660227125306) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008921229322158224) (lf 8265123242996786741326) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15906480301) (lf 7674692288364302270476) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 837764092583575557) (lf 8560289139485441769508) (lf 2214797333)) (node (lf 103916399583387) (lf 8043591158634331406380) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 1022405085873045518) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 7010510423617259749390) (lf 1007707) (lf 1007707))) (node (node (lf 55528894308389) (lf 927843786745823290) (lf 7674737351848366751806) (lf 55528894308389)) (node (lf 46734412161093) (lf 123151745450030) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708973774) (lf 1022425977802244128) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 7674584206371291693076) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3342681) (lf 8560226081394077073430) (lf 335889)) (node (lf 130304007577765) (lf 113261241024556) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 8412634134196832010298) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 1022439175163199568) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715087) (lf 11543814188) (lf 8191183119025716002848) (lf 10805715087)) (node (lf 846777897163571348) (lf 13825114190) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51132995510293) (lf 8265123247394833252438) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654017630414) (lf 7010429358823966933006) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1269787) (lf 102263507337262) (lf 7010609521500759752752) (lf 1269787)) (node (lf 16980091067) (lf 9371783753541599313964) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817037) (lf 1044959917650018318) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089087) (lf 8191183109130111352846) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1026932871938015237) (lf 8560226107782356140102) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 819754093865517108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555800657) (lf 1022438072698765348) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375413) (lf 7674737328758622568468) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384601) (lf 3359079) (lf 7674638252865355120666) (lf 1384601)) (node (lf 91276186993368266130636814) (lf 14630469678) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300615) (lf 9371972912422530613306) (lf 114912858300615) (lf 114912858300615)) (node (lf 109412288176133264657432618) (lf 7674485122781442850828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 13691314252) (lf 8560172043696106668064) (lf 10403094675)) (node (lf 105015777091735) (lf 123159664394326) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110882003) (lf 9372081016405773746266) (lf 122610110882003) (lf 122610110882003)) (node (lf 974931) (lf 7969669057857863204878) (lf 974931) (lf 974931))) (node (node (lf 6375612439) (lf 139646432821253) (lf 7674737344151785357360) (lf 6375612439)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 138553499295962) (lf 1022439171136667668) (lf 138553499295962) (lf 138553499295962)) (node (lf 3547567) (lf 7969930266636251168782) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 119852807913477) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416069) (lf 8486430114392524308532) (lf 5436416069) (lf 5436416069)) (node (lf 123709890961617) (lf 1022424879364341808) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391803) (lf 6493974572352735019030) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p34554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c32883110e654d063f287c9913e1f2299fc42323fd4cf61ed8e50a41308bc904533b85120a0299cc4c90b3214ea41ac89f10694c3e26e930ea66f140438a531b807e010498d533585661c52999c741045e0dcc19853318c0a06aa997c2c710f321e444f87e48f8f21dc45887c6a65b19049828330a6571f44401522da45a1c22994c5b10c1d4c9e01f8041262f0a8498b529b8da21cac0f3929b05094c960e08dd2a647080c6fa4cd399a6019a990c31f070e0c1a98fc5270e614c7618f87329107220c4588832a6370c8c1705319913e21e298bc31f05c11e1e457878700cd4c5643b88b111794c4e0a680848f4722cc3d153118a5e0212452c8bb114a1c22987ccd7022a215e42b879b916a1e6a986c35316b549b65a3835316bd335e200852299a74bfc3c24ca18f620692648c56119213276669856f193932462b385651921324e650855f8abe329c2b18cd68abf15742af8c92994333c4650856919a91e36936878ca6170bdc984c8cb0fdb22c43f653078e3e229e45888a70e111f8645d87e090b322bc42c5305910a200a981c37318a94c0639484f9251e18fa41dc83b25ff22d43c652fd82b203ac04252fb86ee0dec5ca52f986aa0d4c49c4a4981da021251ac15b0e6528ce5198a3501091ee645787b8948f291c5248084a5ef038c04252f582b602120b6c7470e9205ae0b5816ca5e71d1c2bf416b804e05aa978c22d06aa0cd2977c30f060e04140a6812ca5db1d1c36e8770a5d74b442ab869d09a6134411a823100654ba639f829f02c2485c29d92e7900e203443552e58e8a1b643b652cf8e5a4b3a426c8b11099223e36484a30cfe223c23b52e390e220da970c0ef01094b7e4068806a5bb1fbc442c89f11094a2e33f928b10054a263a0837725114b6e3a0829f06ea0cc296cc61310e62094316824b08954b5e91288b6a5ab1d040b0858d0a7920be463882ea523185494852d381c20302968c6930e1e155a967c12505f54b361ed863ea5971d24154838706994b262128460a58f105c04251f78e9247d41a591f7055e0ac495647898f12019a8fac7490d3608dc11c91f4a58b1ec43fbc8af0fed223e44788bb10611fee43787faa587132427d4893912619fa960c5750eb54aa63a48713055e0ac4954855891731d242a9871306991dee3bd88b8a56b4ad44264861918e2182911c74902ca10d49118749047205941a552bf80fa4af604081aaa577041409952b98a3613ea95bc74907121dba95ac8b1119510c6218842d0065190e30a8642a567186436d83e90c9d4ac610e82170c69223630c861d03f11e063c0888d0cfd480e901923490d321a48fc92348efb1df443452af9176218a956c43525514aae04e8163255310cc01944278856109c01944bd897a218a953c02f02d14a963298640a5474a5c46552a18c361874019482b913e20aa92ac6bf24a94a7e26385630a714a7630b86b50c691f5630b86b924a91dfe3bf87d4a537190494cc7cf252f22c44415295845e0a02949c22b05160a02900d2010cfd4a461ed8642a51f221444f884ea51b1d9c93e8280a517227c4495289853e0cc2943c22f053e0ce2942c14f02554a0e26284f8a5034a0443048c5918a4a064638824a31f1bc4375918ea4ff218446388b68fa3227c3e8527d8fa2227c466527b818a030c0138079025949e606f80e1075507de02881f6968b2d1c3b98b44a4ef0c5c03387f90f1322643c45275855a1c540848308a4e70ec41f652718082085c0d781d8a4df014410c81f6815f00f413080aea4db22d43d7526b8996154a934c10302021c52933c2a3068949961508308a4c71c4c287526189fe1c5292fc03f02a6021292ec1af03ad496e02983b5084a0faa880c6170c360f3a87bd0f707f20fdc87c50f7a2020ffc87b52598d6e199a92bd257220e0fdc87f525787fa100c87b52558e9208cc34e52538db6109434e50c7840a084c863525180a2086c042411981fe046285dd0bb0a8e42e2927c0ff02a60462926c05308220212887c6ed0de2443a925c61924931d1438a524784ca457a922d15f01621afc13552438676059a8afc03d015d1ede45a87b6801f085c007478387320e8c1cf915e801f01440d781fa800f014410c81fc8003003c003800100ce0f743c1881991662062920c4b3010948fe19c81a10fff1ffc45d87a88ffb1cec3fe88050f021df445b88690a7614f437c866d0ea548f61bc80bb033948ee119827104d60d2c04880e7016148e63a186b50eb148de194832b010948d639e872707061d9a919c41b010948c69178753116e1e043fe88a3066219ec384522f8cd219bc3848331245b229c4588800a45703f408f52118e8e16b4908522980f214c244ac82d0cfe1df444a5227898a146c27c5225918e1ff225ec77b119112de25b807d0979488e3898558a3e747cc2ac52218e9208cc1ae8348a40f184c38f86ad240d0b8e15182e2a43f185c319521d8e8e10a42ab521b86460b7a90cc4150e61485e0b08338a42b04940cd52138e8e132c2db9211885e1542907c747099616dc2178558a41b2324905c8bb0ffd482614e8330a40f0704316520582c208bc29d87070671480e33f88c9240322ec44751ff8e7e131c2b28538a3fb1cfc0b08334a3f7231c46251f98efa233a8fbc5570e260d2a8fac55723e713442698032a3e3163c20f83db08ed) (ReplayFast.packedGroup 6 0x4e9604a80c4a74749a408e52eb8d564baa9a1c563268622429d0c8c9255e224293fd27f0ea54e7e3588752a73b14ac39a539b8d761d5a969c09525a54e6604a80c0a72f12ac2128492a72b146439c5393853a0ce29c8c625271f1384423887aa71b1aec2bb87569177128445d538b81c6030a9bac42326ea47fa9c4c83510cd4e1e35d8758a70b13242b384210a714e0e2b98550a7031b742da876aa6eb219c41a8478a6e7089c3335361898e4d7e2118538a6a30a541498084a68713844218864a6730fb4990c02f02554c06082812aa5e3145428784cf02554bbe2d584cb0aa14bae1e08624a5d303ac0d552d9845e0ce2966c6dd0ed54b0607080c2a53f08ac44544958d1e125294dc3b107dd22462108890929f1c7c9a149419282253a949c74725d54a3635692d8911f107c44752878e7a4a3291dc749247548fe3a0923ea40b0de490252318e7648c23fec22d0ff949ee0269372a48b185c9af52438c2a4c02917c37525d1485e9a892eea3e71d1c8f95209807a4912335c66b245d18ce30b8632a3f3185494d51f18e524b3246ac7472581231e3a0921691771b3c8f848b58e7a4dd2459c61523f122c639e9360915f1d0490448ad85524c82455c73d2671227e3a092f0913b1b2c9494899809e49ea449c373250d224639f929e824300f4090487f8122490a19ac741066918963098624822700dc089463f8c2a18fa0e2c0390389071e01c81c6838700e40e143c580760f121e1c03b07850f1e01d83c6814f00d405340a3806a028a052c035014902a601a80a8824f011c09340bd808a02f20f5c04903d507b602481ec83d301240f44117806e045a0f7c04903dd045601b811487bf012c1ef43e180960f821eec04b07b90f8e02583e28c83185432047c591761f12413c8bb104d210645d884090eb22ec43a4871918e2242424c8c710fd207e46388489027226440947bb91321eea3c8c8990f211f6e44c87da903b226440f4811915e2042406c8af10391fc640687f08fd320343f447cb901a1f2a3d6c80d0f5921464388850908f21c4423482d90e220b23d5c8710f55222e44f889290ef227c44e47e391621f8a421c8b11085205e45888769017202c40b485f9016217a41ec80b1079208e405882290df21bc445480990de20223eec86f0fb91f0e43787c28f7b21bc3de48a990de2352407c8b5101d1efe45987be8e1322b438448a391561c2244bc8a90e11224645187088cff225c33f478b912219fa033c78b00cd1e163c28066a6ff0f04355871d0892028413881bd0c59201e403880d11a21d9a952c6c50c2a4a929bec5a106fa058419987070e7a0cd433e87010cee1d9c431c8c91176218c2a043318e820cc219cc74106710cce3a08332866f1d0419b47538e761d4a3b3c73d0ecd14f639f853c8a831cfc2a045398e7e14e229dc73f0a7514fe39f853e8c4f184c313462b8c2618aa314c6130c5118b6309862c876b014c1da5369809a4da2942c04f25094b4e02692d2a5db16ec976537b842e07da057c0e7015d4ac630b92b0a4e7014c93952bb809e4aea935c74724d5499e3a49266a4bb085c92e524f807e493a08cc03f0231491e048924683f301440fc41fb80a207ea0ffc05103fd0fbe02983ee87e7014c1f943ed80a60fb21f5c05307d50fc602983f08edf1d143b7476d8e8a1db23b5c7450ed51dc63a2877083fb01440fe41d78082075a2aac7470aa9154e3a38552869b1d241a645598e8e15622a8c7470aa1155e3a385568eb71d0c3ad40b3807a02ca058c03d016106ee30e81ba8777186c1dd411f807e047a08dc03f0235031602680c48c9f1864327522b807e48aa096c04f025904be027812e8267013c0994131809e04c2061c04d018502fe02680be8183013406040b5807a02d208ec03f023904ae027812aa6f300fc09046358c2e18d231cc6170c71193630c864c8c97186432546498c3219220eac04103a9077602081dc83b301040ec41db8082076a1e7c043079d0f3602183cc87a7010c1e943d180860f421eac04307a90d163a48344868f1d241a343498e920d221a5c749069518de30b86368c77185c31d475d8e861d723acc7430eb11d5e3a1875688ff013423f53678e764d9a67fc73b19fd4d560209354a5a31d1c968488d80a22232880c04322011ff61aa81610ffa47f29bbc38902d54dd61c285a726c149de06d9276a6e702fc04b80990d394dc62a3816aa2ab1bb43789154a03304940f39018a6df0fbc30d83b70e294db638a810f26d71a549b5530f828600ec987536b8d26027c95051f98d9a190241bc73d0da611e43b391f9106d11fe071848126d10ed623f83b507d94da604c80c0a6cf1cfc3a08c78a6cb1ab40e0824ca6c716542d08cf099ff1cfc39e8cfea6b74d6c0298514a6c31b443918766a6bf187434a81d904d94d7620f84a108f118ce90c8632a17343ec31190b8a6b7145428883b707d94d6630893118a5a4c429a5d34b15b54d5e0a7814d0e694d56036802303b14d4e29686110a8e183a9a8c04f00a20c3a837cf29200e061c837534fa0e6402c0c38f2ca69b007c0108168a6972be42b18b0ea6930c8c1724941927a24d41b98940a65b1854368872b2691253e4a7893d126a250430a86d10e56079c117932ca693079c3205347828249da9a2c5030e694a6694c8280a687184c43987df0c4e)) (q (ReplayFast.packedGroup 6 0x158c53f955b15121c94aae873d112e1ccc14d831f14e5557639795591bae448c15bc2b710e1556e2d7876aaab3088c0ee42cf8e620b3caaac41707a90b3e3988735062208a416781dd226e136c89a5549aa925552aabc3690eb55526aab8a870d6a5522aabc71914f55556541871d14f55526aa4946f14e11bd637d86f50df21fb442682f709f60c44aa9c5190e6955463a2954f85421c52aa6c22d0661552e35d946eaa931c8453d5547845a2952964c4ab259148561c19214aa8b0a8c17182dd02a6046aaa1c6b708c211a490f80e90cca198c04255418ca61892a9fc31d24c954f60aa8530a8631ae4a1842fba65a079c44487f105f5149633085250c9d54eea97814f025a4a14a9cc503060a1c52998c0ed266154de93487a6aa6b09f40f455338582070aa98c12f2a5f04240838714aa5b023c06e80beaa57037c05f54f9829e53e2a94c6810d1e1192a93c64f0ccd11ae235868708c5114622f84510d39549615782370695548e08983130ff61e7aa8bc3f7075e0454a8b83c28f4f054408d41eb8c7a07aa24dc8230f4d125624a849aaa430f0c4058794aa3f03bc260551d88b21302a8dc0e9097d5466340868f08cd545e40587a0aa2b020c03d84beaa27194c1e2551187fa1e1aa87c2a1060d5436343869b04d5542e0a180f509ea049aa84c5050a61541e1ea83cd0a6200943329310aa0b042c048833d02dd540e4428896aa030a241d554ff82161c52a7ec0e3090e03023dec0f5022901960d981d880c7018c030806503861ef43cf879329f7044c00580a2a9f3142409654f789d614c2a7ac0ff023553ce17e8714a9e318c41e854ef81ee0452a76c4830a1a0faaa75c091016153a63de879ea9cf0bb40d681ec817b022405e54e5811e037406054e38e220c2aa70c21f03b1537e11081d6a58f010c9634d75806e00ec6ba54dd89961442a6dc4d50e29335626484c519a9536606680cb219d535e06c80cf1e41535601b803b00723eeaa69c20503dd399e7268df30c7a399aa68c4db0229533e17f8130a99b1c4c288529b88164a6aa65c1ad0385532612e81d6a98f36041618de0a9171d24a4554c582aa4de2a61c233069153060ac853100fa06aaa5fc2b1069552f607280b4a977052c09854b981be030aa5bc6db03ea193aa5ac38529671b543b354b1830e3c9aa57c7e3059152b61b182a30eb21a241a554ab853650b2a54c20f0f1150f638c943ca94f0aa41c38346a73f1c649cf54a58e5a049427d548f85520e34a479490a9470d24348876ca9431aaca2f47918f221e72a4fc4210891527638a810d09aa00ac0b4549b8d7a0d943ac5499820a04b2a4bc22b284d525618e9478a927049417b5491871a1db2a47c6910699523611791fca9170aa438a54898bd6110aa43c51927d5521635e836b0eb14a1e36a9286a9070aa41c38344a9031b6c1f48648a8ff070438f8626a8fb19f419c47018e021d9aa3dc353115d51e615082dea8ef0d749ff5475863e0e9aa39c38906be503c3ac5471863e1cd2a37c3690eb151b615581f8a8d70de411788c6a8d30c7439a546785420c7416e546582c20cdaa31c1c1058d5186263853aa8bf0f04316545d8ef61d4aa2dc4230dae11f2a2cc6d90c9d515e19e8714a8ab079c96754538fe21c2233fc77f0cfd514642088c8a89f149ca1c544d8a3250e29fac6db27e9512e33c8538a85f1c6c358942ea89321044255447811e00caa22c6cd285a510e4659234a8830a6c38d942ca87f1b4c91a543d8d5e1d4aa1dc6af24fd50e61918734a86f1a449f95435824a0f6c27e5433829204aa434c161245e14ec33b8868a863074c31a52dd8e56079c99692dd05e950be1ab8752a85b185439588a6a53f1b5c94f542b84720d22a14c6510c95509e05d86d70505509614f92cea6bb02ec36b935ca847214427d52b9898a4ae2a10c69b04dd4b0e092872d0a364b0aa0fc1250e5a4b0aa0ec42301761b5c23c541b829e04c2a0cc0e508c9505e3f48708a82b10942df5413843607f2a08c07b00fe06aaa07c6810ed9503633e8540a8170a8c16f5409867605aa133c2670d39501e0a5812aa80b074ca01c6b90c75500635b83d0a7ff08cc1a253fd85461c5204bc09701894fee11993f28127024c8af53f982ae02129c1c42927054fde25585730c194fd61f48492a7e70d6c93353f187660f329f7c6d90ed54fb639088a6a56b4ad427d44f987ae13e29f5c6510e614fa601482b2a7cf19749efc6490c9a1a0495893dea7cb197435a92390e6618d41b5836906524f8e0d981d4a7c3197439887330a320ca427c83d70c92193434093df83ee06bc31a53dd87ae193a9edc3b107d54f660b984faa7af1aac28d871d098a15a41e084e1088620ac422485190a2228a9eac57927354f4e36c840f083a19229e8c52d0cbe1cc29e7c3eb006207da9e6c21d03ed14960db81f687cb132c1f285250a1d4f2e1e1880b00cd4f2635a8756a78f103c2088730a78b221c8f846338cc618ca1e5c6b70796487a9e1c73d06fa0a743b388a511914f063be88a2a77f1ad490f53bd87824d0a9ddc095017d4ee639993b7883a1cd29dac1052767053409553b18962183a9d7c3910eb14eb60d49236a75708a43334887884613244408887255e4b8c428854108fa061c27e537d82a60472403c37d100e4df29d4c2b30052059a9d3c1c1129d) (q (ReplayFast.packedGroup 6 0x567610b959cac3700dcb0d563f875e18f41ef563d829e526264ec0dd22bd324e01e80e501091206240848b0d39323e36e87708b7b16f496643d387660f4a2b6d63d192632742b5856d191d58f66488c92a6974d2cb1e963f0ade2b4ab1fcaf12c7b15942b38aceac77137ca8b563981ee0b0408956378bee06aab1ac14f0a0e04b2b19c7c303d958c62858109025958be0829284ac5b055408d562b891e0faa914c07d245158a610181ad038d20762479398800b20743c4800507b948ce0779232ac4f09ac13880e70161589634a86170c3a5814058807b01ce076413548758c4e21d4440562381a202a2b0fc095254156eeadd8b12ac0b1a54b0f4e13863a578a6b5d6051ba2384c1618d6aac43032c6aa561f84e2583c137561d9ac6050c6e155fd857e050408955f9abf2391c1ff8e60a64757f49918de0a9970b0ca654d7b828e04fc6bd561b8f121e7408a5619811e02fab0bc041007a09c2b0ac7890ff20c62b09c0d12c23022c051560f8c2e1874a70560d81b603346aa560b882a0f42b04c14901fa046ab03c2ed17bd5816b028d6d057a3592b02c2bf0582374ab01cde9057e359ab00c07f039a4de2affc459016157f610782091b9957ee01d80391ba957e620384031c7957de06880d91a5953ee3cd94faabeb00dc01d8d72abe7007c03480b085b30b64af155c9ab9238441028df4ab93084c1048de28bb7103cae445d38bb6370c6e485d31b81176e2ed8e590bae397a2edc5ed0bb63992af8c0f7261d57be26e8d7eabdb180c3ab55eb9ae2137471755e982a24de2af3c0ff023d579608c806b2b65578e30b861d2b6d578624383ecabbf188c6de55cb8096011c6c955c38e1e186430d85130a22120c1f645e78bce3714ae18dc28bcf572c2f685e71cc5572e72d85e31cb1571eae395caabbb19f429f55db8c2e187411181d8abb3088c13653918d560f049c855d1aba236f2aebcdbd09ba370aaeac48929c9574e2c484c90a7557462f88e3cab9f185c30d83d0ab9b01c403d80e901de4912ae5cdc10bd6370aae4c6190c3614141f755c78bde17c472c48ed91d223b404255c591c6239404255c38bbe3702ad9c03f2b65387e6f08d810582387aae0c15326f156fe30b861915ee194c57a55bd8c2e1864037806d0ccd56ee3298b14aa3b03a4a8e55b99cc21bc470855b784420762728c71f0c460b1a6cece511cca13d46ce55b5843207e2ad9c0ff01224a82ad8c6170c3256be040807f0ccd56b643592df066556ae20d95a981de12faad3c6b9243d56961d883d0ab47204c42d55a1885e1262acfc21b03f556760d781d4ab37039c8af514184fa4502accc219044e1932acbc2af046e0d129e6c64f279a1922acac63b0446487aac9c6bf04e1564607680ef0751563e07380ef08c950660769418ab1b037c9dd558b885215cc2aa52a98e264aa2ac4c69b046e08e48f9558789921502ab0c3c12ac156160958514ab0710a42a8557f86c61d62a1dd3850ace50eaabdc38925c947c630a91f0aaeb064c79253c5a78a55d453f5579829604b2ab8c7130a8615348fa834ca78b55c454493c50b0e4ada9e2d57b2af21c4c2619571151255fc34886c30dba1b641c4834d14f22a143b7815f084616cc2a08a7d10ce1ca41ed8835278a1bac23b53c58c2a161c2da8a7907b64f12abcd57514fe55c45449579084629e436e957eab030a6c3968870aaf355e4abfd571151255f61c4876caaf355d453f957914fa132439f957115125524361868b0dba1b6453c8a850b2e55fc14c957caaff1d2438a557d87b61ca430a88a51062220423b86eb23e155e6ab88a892af216ccabdca810eee2a1cab89473151155e6ab892b7151155de0a68130aaeb55c4544947307122a1c3bb8a812ae716bc3b752a98ab210d495455718eea2a04ab7c23f0ee62a1aab6c4cb0a1d072e0e59544aad70fa42874ca18f0e3282ab4c6b904dd559e1af9482a4a71864929556586ce0b72ab1c5ab24d54d0e2d59382919f15942ae8a810faf08fc543478b81a60a4405192ff0fad0db64458896859f16d49f7423faa924f5453b8a7b059e156c2ba8a7f0e7e131c210823f0eb20d3c46783bd07822a0c3c5921f0c7614e432e81bd10ce21943be86a5150a1f8c30a86c511160d7c53a822d14aa0db4538829d11460b1c394831114fa45862938734919f4f5453b86a5047e1d649ea8a77059e15d453f842114f6131c2ad95490f1614e49a188670efa146441588cf0886128c53c916128e229ca8b0d5630b6a4582ab1d2cd22c32a2436392348f17161c8b08a7d0a4e1e2c39a955d87221dba8b0c5870b32165c54492cd14f11e2e2d08a888dc34c64433423f94f64f5453b86b515060f0435e8a55059e1d5434f857514fe1084263873f0ab6552490c823f2aba29c40e0862d10e621ec430882d108e14e422184e10b0e127c28c860f0c4b0e8c39a423f8c2645843c5862d0c4a08fc37086eb0f024a323c5c87b102e20b422184490dce090c3c55161a2c21bb437895618c4a110caafc82d10f5557635a8a83078215d453f84c72a920c8ca2794390e664ee453e85190be64dcc9a193ef0b322a2290cc3d5082e4862167d3d50eae1d6c340869f0d7a1ad41a7836914f629dc54183c10c262954aa48a71038218b4439887b10fa4c6442387e9059e1464296852707aa29f426284e109ca) (ReplayFast.packedGroup 6 0x5c963298d10ae4753fc0b45721898e14fab8fc2df2c1249921dcc3b909a922e645c869b0aa95c76389833d0aad5c6e93192850a2d5c66157970306995c5eaca8083082e075431a571580561352b89c73f098e2292b88d58925520d32acac63b2b2a0752321c8850c855516a4294ad2e065512b87c09101655516151954501fe0b8ca6f82deaa8b0a8caa281d700fe088408d82deae1b1f443f752ad8e260a9c9568558ae1710d4019570989a210cc2a843b780620edc09e5241896a490233fc4230cfe509ab83c23304d55496b819524a533079c94c96feae0b08ac9b2534389964d0aa70c6bf2b2653841375703805200b40b448758d42194c43a96feae031f2c46156ff8ca64cb29eec8350fa21b2c05d9427050e1bc40ef93dd08f5553614e83512a99592e30a964aaa0f1054a8355a38802568a08ac14302294f2e1fb93ca800b012c00255238282548a443c59f110d511639e9444a6df014c9b7488f8d4a223a902c74124095a1e104968690a7169c42956258d06589290ac5a724290bee39582fa90d3168443448078b42201a9dec71d277949163419244adf70a7cb7d413d8db24f3207dc13d01f529260278a48aacb0c6cab25639828258e2b1fc4032c7d591e2059646ad5f10ccb5754cb8406532a0f5c20903d554ce1069532a7ef16b49fb535d8b264d721f2c5ad07c95b9e11196e6ad931044b6442d184420b42b2dc1492cb559062fc96408c8f0874323564d8c0a5932ae6c6832b9958163419604aa1f0c74a8751f18d9e47c2a76c40d29d902f606480bca993087ca6454d9819e5362a6bc0db29ad533e0a694cea87f16a4a1f48b38e4622ca449c741112504860a8812094eb4f1453a4c9d811e3272b7ec15129e9569620595a4ab9f1054ae753db88164f6a1dac40d07694dee0d7937aa4e7102c939525d80824972b7dc22d06ee0cc2b7cc17b02fe3d7ab62c2a72d895bde402877d0a7d5bd693e9426a83b167ca0e56f3a5ce0cdab78c4bd0ecd4bd611292f4addf087c0ea56ed914a1fac17a56b382a6593a2efc5df2d655a3e1e6968f07a15bae07480b481f713d407d8126838b082431181ad03895ba6071848927315b9e31881d8a9a303dc0a194d0839b046c9bc80272caa07348af56e581ce5aa2b71c0e127755b8607681aa8f1b1e340d256df81d21164a7556dd82b206aa998c15926615b6e39783acadb312249c556d783ae00c4a7856d58d021a4413556d383063bd208bd67f022d5b463ed87b2ad9f5a7c5848af10ad62c3a919c2272465026e04e809b0d395b3607796cb844e0a5ab64c645090a0fb2b62c2a500655b0e24480e309715ae68f98163006529260a58a48ad670ffc26c84392b47568c1e153fd8e924ff2b53c0e124f55a8e20f8442aacb0a84ab253458a2a4d142874cc3881a0fb265eccc3197a167c6714cc38b4a166c66142838d960a0a429c8532429486e151835b2435214e3d688d124691716b51846088c7214cb5c96b3257e5a7ca08855b1612246458b96a52d4e5b14b6181ab1926118c06f80ed2d765abca8c84972afa1712b63c2a9070e51dab62c9190aa2134423196c382ae1cd2231d2bf282206ac64980ed08c55ad60a596b5025a5b062698550ad4f214c58b855b2d725a7cb538b08ad7f0d54561446388c65af6a008466ad77118c23386b72b495ae6b4f8b09162e10a4b5256b3a9825a7c2ad8b09162e5a9eb5895418ee62c6295ec2a9070e5a9a429d6b30ad6214c850c77516494166350954090a7156cb59856b2d3e2c3c2b48adb0852068cb5894c1160a146c2c8885325da2bac95e84a523ca470cb5a9059032606247bf90a12d6f037c9cc56b5829658c4a4c855690a75ac4582859106e20e2c1c48ab515922a1c39681250e824ae4425885324161eb4449819f02be02ec2aa85bb15d55ace3bb8af8ad63132c2dc85508207054408d94f50206155ab57c02b005e1344b56c1670aad5aae07296a98122457a95ec0ed257a12fab4fd69f0aba158457c56a7863e0c22b52caf30ade2b52b51c6bf22be11aab50c3db0ca6490ab4fcb170aca2bca3dec1370f795a760a682ff02555a6e3c4885b0a41496e24a929b2cde496c36d8498ad33020c03f8530acd34bfcb3456978a6a2bf2b4ac3eb2c8a0fbaa7fc10d29fd5a4e21e969181125a42b43c27d2d0d5a4606480a4ad1f1adc31a568d804200640aa841901095a2e207808490af180c0d5451f881a121c1f54115822a215c28f56898a8e15f2affc0e92bfd5a1e31e81eead0b103c0ac85050bf614c2b41c2c106315a0601380beacff1e7c3fd831884e71074b3f426984d21a24139449b824e126c1f0567f82b2324ab3ec5470afd568ead1851c8c8f191c0fd567b882e0f42b3cc41107dd59de0ea95a703b159d607280b0ace70f842758130ace303948af566f8762102c1e6566d882a14c2b35c0d508760292b34c08b0149599e1148084accb1a1c24e5663aa5e04b2b30c40f07d5597e21c83c2acbb023c06e80b0acb703f4096565981224822b2bc0ff2c5954460259510acab00640108084aca706cc1595651802e007c042564fa4d2046a237c3f908de12a2a7dd2ff29f5593620c80ed0971592e45288810c854f2e02583af27950b4616881d8ac9312c4988564787624a6c1f596458db6192ab21c5072c79590620c814f0a0e14c2a78c41729e1)))) (q (q (ReplayFast.packedGroup 6 0x11ec97187d2a4c71d1438a851724c6053cc2dd52f02556166221849f0c1d615e1ba853ea6670a7c99943cf845e0cc21d8c3b1079d51f690592af28f95be63528b6490db1b4cb7c4813902621b2a3ed47d0a81615621785ad0ab1614e3478468a7434e843b344bdb09a167425e56f795ae5bdc5855851a5be2344402877d099216643b386750a81613e1f48516b09b1b4c2ce8766b0971b4c2d18766b09316b4306425584aa097c34e5847871e0e92c22d26f0759540e30a95032659610e442932cb0830e3c1d357758c260f04bba54978516525a1e4c6b7084e0f240195569846655a2c1fc0bb0b523dca1e4c3c908c15f96bf297cab07b08bcc1b424f84560a2c127583b898a229aaeec29f067114fe14f873f02c2499c29f95dcb073041c099583786624b5e96b8752b043166cc1044138d0254642348413097d60d63448758b06701e414b43e787ce0eeac18c157035552bea5788bca7bf487cb3793deb05f058429d42f583ce20043f682f4b05b0e0c60e556b899616dcab5920ea89722f445b88a710c2512ac15c37317a560a6a9781328c87190c427582789961564c13926aa60b224c982932cb04f10a42c2539f845e4e7aaeed5dd067160963a0822d2df3107cb7c58238c265cd4975556b87d255acb178516b0430dd414f8741098e058493385412aff19f433c922d118d499e1ba829f02c25d821b1c36324ce1a24abf581f82a206aab8fc2a106365c7abebc1af2fad497692e830ab03b1a84145947f0f8f1f1c9b2581b87165f3ab3ac0912ce9606614e82ccb02f1034260581586d248e2c09d5c12bd20e9ac08c1c128fe603e43c82ccb01b21cc912980b86fa55329ecc5a727b16026265948ab00f026c0b358058b424e84a5a58038d7a1d72c00c8a72fff219429c57fd8e7a1854366836caff74894439576b82c21d04a35976110025dac2a057f7a41655329cfc6d7083e1e0244fc355113e4e7a461c1610aca47f440292df0efa230cbfb579588465e52bfcc76d0ede1b742df57f78ea619b4b9057f58d2209bab85d7092e161542b58c4292d615fce350888aafe30d545b857efa44a5192bf6c0df01815fae07597e984320a5aa46c37929195f9e65384a3198d0ab615582acafcb1a3cbef57e395aa0f0458957e1837a0b1a44fd2d7113d0b4e1698714afbf132c2dc8558ad4b5a9458b57ddad621a3cbe550c9a192408c0bd8f4a99bf169c66f545f8d565cd4a2f57db8b3a4d82becd2af28955eae3a0920b2f555f5e10b81f8897b12f49af57d5afaa16a42d08cbeafab33cc2cf8cc8814f022406480a6afa7104428a57d182ca058c95057cf8b721dbabe6c5bb25995f2e2dc876aaf575eac4524f89817616947c457c9a5ce5182ba2d745284d5f1e05f8496af8b3dc4825817b21e55f0e0b09736ae9b026cba657c1824613ea2c5c55d0b155efe36c864887ab10541ea4895912a5a8abdec043008218eabddc0df24f5162e2c59360a77b131c9de50e387b6592a752cea521ca10ec87157b98ae65ede2148466af6b15bc56e575388ce5d4c23452ada55a5ece3498714a4630a7c38c9230a55b0a9495657b1ad8a1c52bd7c7190e765eb62629768af5719ec3828330a463131491857a982c22c42bd3c52729b95e9631183c4af471594a3057a18a5e149c09757218aca5c82bcfc56516215e762038786a0af194c82b579b87825a8a317c62f0d81524e3969492af331fec3c955ebabd638d25bccb790ca62df2bcbc1871f155e5636b888aa4631cb4918579380a2014c32757918aca5e3e2cf93609077079c44e44a9907612a2bc6c2a906995e2eb9b817911215e260d7830aaf0f00dc01d84e6aed31854bb457858e520db2bc1d269023d5e060af977f885e16b42aa5335805e00c499a577d908e1f9abbdc4a32d455de6a7f81668dc70f0438e86130842158c35293191056222c97586e308855dde44291f0aabf557ca4f577589c2211c451577389961c52bb8c5ab2ad9527e2b1949eaedf00c41e49594855b0ab4019576d804e046a743cfc72e663a1ab79d6f32e6d14fe400853f2ed719e445357698e52229abb3c6d90c955d9636e92a8aec74caca1357618e82219443588a725be19ec19c575f882a0f32b9bc5632e6d221e1ed888723e1323e2da8c8eaebb44647988195201d4aa621292a8aeb711ac20596baae2b5c540b85759808200f4134575782c22c3ab7bc4c702c2158c21096f723f95d56015802f02cd5d4e25983d0aea31094233574f805e05c2ba6d4ff02e15d2e26b8870ae93107c2245747a1a641a40c58ffeae8b4abc3e656f98d66222a794cf29032a401ab69cf252006065487450df9e5a402c0ca9114a06f3da4b6990429ed305fc0bd8f689e4740dc86f9001032a3c8a81bd6f9206e060c7794fb39f223ecc0ca8ed4ae873ab473c81951d255d0611982a306c20d2ab9fc4c70b3e108c2a0573d8b3e2242b9dc17f2e73060c77852a9895612628aed15d1eaa5a740bd902a88bb5624954834a889f113c22e869caddb185439581e72dd95cde2639736a6ff4c64415937eae6f108429f5627ac4e0244138573590e221cab99c0e701695cc6340868f08c1439e32e864a9ecf3d9c873817b20815c5eaca971707994a9e01592a6ae5f05cc868572d8cba4f9c31a863908160ec435b83ccae57055408e5729843607e2b93c0e92d51) (ReplayFast.packedGroup 6 0x658415a831f32ba6534aed9963245635aacb1c34f0c2e2c94a428a6f163e60745445961a63a2a8418f8711329a6584b0482deb2c3653438886170c3a0d9cc85960905c1657e53781c1163d2dfe68781c116fd656e30b861932b5549e20e9526b2bb1ddc18f931d329a1c4430b86190e6a4edc20e8307115a199c11183710e6a1c4430c960905c22c8c58c8acb15122bec550852728f60a7458397af1001656e6088653182965661b381d6b29b6534a714e1f9c3e48ac9bc94e300fe2232cabc1472d3513b67138e290e7617243088dbb0ab603640a387532d3622f42769768b2ab362c3788d94b2a711942c15951853a0d4c163594f9ad213746ff594d843a2232ca5c6170c3201f403d866696f3185c30c8b7884b7185c30e825b3293087c0eb5341853a1c7c11681c126ca4d0416359479bbe188c7215277842249daca2c46d0185587e082961eb28708641d553b78c2e186410e93b6b283107433353b7a76e199ac9fc419097d64f61c69424b03b08acc0e593bb27617c42f791e2b27744442f5910aa5ef106497b5939881a02123e2c7c50f9952be35c865d0c6922eea578752910722ec44191f0accb12542ff87570d025992c9bc4ab0929560e2659582b26b132cc93593380de01ac29859318ca62b1ac97c6d92f2564b60ad8530b257086c0fb592981c6037c8385927809e014c28b592583be22b2c91c6bf25916486155871483974a843a3871509a2072c019543381fa50cab45c0532d15629615198a4b17758c42ab56a38ad25a8ab86d2cf2e1a0a1a948c29f31750a1636b81e72521084e464920b11961f8c46687c926321ab4116829d06a21c7c0e0947f2512093416398e1059a18b42018213268d09fe142867704fd6436368990cb23f089414b54258b661dba9c4c37528494d7e211935f271211f2a15c0bf277650aac8ec1751ee561462cc84c930a251f419c88c90cee1d9ac81c40d07dd60ee396872130755f7e3949902af631d1c34984352f615ece3a397b30ab14ab63a384cb0b724ab4bef42f58e560bd2c8dd54d32334834c2553ed898e4fb2c8bc59f0a795fce30997f2b1ab08bca13932b23f9112e11798d4888b112c3368444a58b4b140d25915917e4c64a3f5913a5ca07e2140c6cb265a079c3768280b2231aac38b85670ea5643e39285a70ecd64361b9933303ce4cac140590b8446075ac84c2af046e0d32c83c8670a713b767cc817b1db93d667ac817b205d641637f8766b2071b3c9485901843a0c32a5fc11f2bce52fac7fc09100655dce3a39772b0070dacc0158d186fa6342c7ec38b2a7d630e30998c2b1f71d04c7b58f99e5243f22a0c4c902c21502c7bc59f02c2108cbca880310ce63d6c7b946ab1e7164c1bc8161084663d4401886731e563de3838540b1eb1d0430986a12f2963ce2a0870725b163c61179744b15702ecbc7859f315563be20883ecb1db1b4431f539f8e824e7ac75c371306d63a61b88306b1cf10a42b98460b1cb1f4494a548da44a52327c3cf2d0bf63e1ac71c38b25c9333e2d085a7199d638612980d30499637e2b48adab1bb4c6497558db86ce09aac6cc6bf08c1635e0af9460b1ab0de419a54898b1a5222c69c59f319963462d48766b19f05aca75823304dd52de07394eaa7eb613c1f493f5296e04a42185795845e5e52c66d33f0aca49fabb0d7610a81630e1e086ab0ad2630ac65c835283960863969820b1931c9c3b358c78ad2222e262888ab18b131c1e0856309cd222e28d84e08e031cf4369841f1116200c46687010661630e2508894aabf0f04aaf94a08c87190c27e522d8e7a0a7c9169288b1830a2c14158bf8dba1db2961c58d258562f632991f0a8471d0414f81250e5a508ac5dc125247d221e3948886b173194c8ea56f1ade25cf2c5bc59b270962d632992eab16715bc97593150ea562c614b83aab0bb1b2c05d9497094a6172c57c42f0ab162b62148558ae8b5d14bc858ab90ce20d4a2d58a9806e00ec27458a783ce313ac52c35b068d628e2b28b0ab14312942c596f1a7125072455c5992de222aac4fc38b0edd62761458a6c97771b243658bbab1373c0c9c592c120ba1bc48155899863e0e2c39a85f30edd61061919840b12f205c97553d78942107c9eb54899122219c415842107821aaca4493bcb12b224437094a0b127124cc48c40f07dd623e04a8166b11b0e2cbfc56678836599ac45c65128fd622614d87211149621e0de929cb10b10a4bef5883906a11f2c40c5030e2961fe13096e4b0fb062c81a587b85620d32c3cd2eb0782557ac2cc51909ba61629afc4c90b2e4d7ab0dc0f52c3561de210888ab0eb4a74ace864aaf4b100cbd2576f8d6e5dbab8cc2372e31612e392984aa9431c74a5057a78b565e9a975c71d25d551fe356947e85a306cc168532f8d5a51fc0e0932e97af2f1c5eb83db17715a8e35596a2a5b7200496d42f5853e0bd499958738aea61cc3ab555b8d1e556ac39c6812ab561c691c8b1eb0d71314092986aa3ff08bcbb1947a8cd3131c2b2944b0ea619a433688a710ca47faaa3c22f2a8d61be263856530ad61b61179763266561aea2982f6b0d32a3c2b18a96b0c30204c305867843e0eb227cd3ef2f7e161c27c586586ea0ce2c31c4c7098a338abdec6b52f795a8e1e096a2912b107c44a56a389425a8ac30c0790975617e1b98b88b0bb)) (q (ReplayFast.packedGroup 6 0x1c3c341861b0a4e17e42ff8c392cf630fcb3c85513166311c61685652592393c1ed8c329a1304bc3998735083a35ac30b8c4f0d2a1c4434186190eb23154333822304d60b745a8932517cd33f634986832b1e1194b2880ae83f7186430e821903f533766c381871a7d31fe01f861d0c36025407f8032982b185c30c80750ccd2f66116983697ab48944a74b798c32187410e81fa96ef2a84599cb2506a62b2a178ca890c3218746b581ff025e0bc45998bd517b20eb43888695069637a46f1812f1bce1a0c60a826f16ee2de260ad6ab14de092468f4bd98c2e18741ad835d03b6657c6e64bd583ce18645914b3385e2186459981e716452cce30c861d1ad607fc34a87111bd60e4c1cd834b2dc6350c6d9812f1ad61cd4b17817b1b110bc659986190c3a35ac0ff82f11bd635ac1c74b798e221a541a5812f1542502c49995b296ef0ad4af2960296672ccc14f832d0c3218746b581ff17aa0d3c1e78803110a4cb45bc8d1117b22dda5bcc683290a51bc5bc4bd98c32185c686812f0e6a08bc14f832d1ad61a4c38787170d5260dc2ad8bd90aa24b44b21838f1b1e0bb470a4bd99ad6186467e856519b92f56097832d1ad6611c5e7c12f17871ccc39a8b89883a2df630c861726e52de630b86191a1a2df4bfd8c1496ef0e3c6f54b33825e260e328873285e32b1c0f38ba4825f35ac6c2812f0d2a1c443418bc30eb2260c6fa8e2d16660e5c1a28e370646583c17882f31b3e2e2491594c696670c8c09789831c222f0c7168d6b1b0a37d434186950c32578c6f0826b048a2df45a881e71665260e5ec832332b6187430b832903b21a0c5e187591a121a54388861916f20e5c1a28bcf2c2e0a544c18353326231fa4c1c61d0646185c19481d9178638846b58d850c3237a43bb898326222dda5e7c7110d2a0d1434187591a120a5c93695910dd6389a5bcc6950d0609ac5bc8e2506ae37e25e1ce211ad6361430b86190c3a0e74ae78bc317b20ca419181d90dda65846f198a71a192f0e71095cf1ad636141c8839f073a04bc38786171bea38446e58e371c8e09d45cb8bd517860bccadc83c11b3e2eccb208e710bba2f4c2ff93d5270639bc5ed8565179d38961458b7897b3185c30c8bd90ca62f52710c12f0e61387e2f78e409bb7376c7254dd99bb236fa6edce610c7a37c26eccdb30c7a372a6e7c403081239026c2c6190c3a567a687c4f52d35293e71c86231bb126e66948d2f09ba34524c1c9b9149e079c4c14d098c2e186470f4c17abae358a607c2d72b812fc6aef8dca89db1c746c241e3b29e381a097c6170c324eac20d83232bb6078c5f881e30c3235ac11484ed07221cbc30b93ab0836303c1cf83232bb64f1c03b95bd329656c496387111a1251dc9229379290a183c30895fb0b9204bc21b9371182e082c3788e591b82392c71e8d7901ae051c26e93ca825f183c30885c90b0653ac05885ab182e009c09799550de238cc0be8dc09a131cbc30b86192756106c60784ed073e18441c895bd329608a4ad892c706461a4c34a87110d0634241b7834d26a65aa4ca94d098646576cade994b045256c49638c0f27aa65aa60bce071bfe2dfe6b495f11b4913b60f183232bb6185c30c93ab083656f4ca582292b624b1c607872f0d2a1a0c3ac826b09da2dfc6fc86f11c4d2dfe30b8b7f17e3376c3788dce89db1a0c3ac86930d2a1c441a2834b07324d4c308965932a5078eade994b045256c496383232bb657ec30b861927564f1c20d83f5181e17243978d6b0c3a07ec34a87110d060e5c1d1839d068a1d640f18df31be237bc6e68deb1b6637a4025814701b20bc45c484ed17b60dcc6404b89b0be2fc2276c35318fe06fc65042f198aa2f9c1a98c2083c71a0c3ac87110d2a0d146b586170c3201240f18c4f18a631545f38c210d421c5c14e83531ba6389410184ec83c71a0c3ac86170c322e246868d0f1822078c351871b05e12e26341875917121c7c38b8c1697131a8434187591712078c1784b898e221a541a286191a22305456383531c420dcc5ec42f180921a0c3ac85c903ce2f6c1788e4b1c9a36fc0a380d919410bc60f387110d2a0d141788ba506a62e22178c0491c420bc42764cdd99ba079c61c4d038c2e1864cbb4c0f8c3235ac30e822903f6185c68483232bb62ddccbb997296ef35ac38886170c32341c6818bd31896303c0f38deb1b9a0dcc0e08c7d28ee2dda684c651062235ac34a86170d060c8c1cb83912bb61d6413599791a06312c6078d0916ee0a6c38f8357265d65e61cc872f0c32185cae3997788364eaacbac6170c324eaacb9c3232bb61cbc34a87110c2e1a0cae3839f07461d641a2826b32e62dfc6ed85eb1bb965ce71485eb1c4d65c65378acb06aa2c92bfdd47f2ff65532cb7c0e732db59448af596b8c2e65ac58f8afb07822b72cb5c6171baa657ecaf8aa0b293185c30e9948b2d334a421e8e3c96ff49b45bf8c16a4db49b41ab835517e1349e6938e230876389a6c2c6a9316534f66c28d3d02f63682446c2191119659e2ee97d4b2cb08341088dceb2c708740fc59178846645acb0cdcf0c4637facaec6190c3614241f755b59b9a188c6f6532586ae4c92a71c6190c3a56d4a7155dfabbe36c26b5cd6b2e4b194498e4e1fae4a343a6b5c31f0c2e1874cb082b51ad66574a4281db1c3d6576cae8b249ad7) (q (ReplayFast.packedGroup 6 0xe8c6de813f01f600f404792a101e6313c71182c3022503ee5f38ded002a1edc05c81eb1baa34a407d81ef873a388a0f5c04d044a005497f86170c3a0104af181d729920ad411e8d2929f6584409b8da92c3e364207dc24b299502e671e86170c3a036c06780d51bfe353c6948c4f2992314c7118dd5047a532a00acbe7006e37b402480fb1b2204dc10481ef0f0a00540f58e3c802b00546f680fb1b2204dc1048037009207bc3c282d5018e206c20c840d0836390471c8e4709ea18f405c83e3328a353a00acded01f6364409b8209006e01240f7878503d6005471e41eb81b603643df8dfe802b03ec0f78d911bda1f0440d82d50832103420d8e411c72391c27a81eb0c7a00541f042d59bda03ec6c88137041200dc02487a503de1e14388870b0c320bfc72095c326de38e416a950a85ff37b407d8d91026e082401b80490f4a07bc3c2815b05fe13ac6848e450bf214c217fc0f5026e049c16ac2f31c5e0e5c16a8dfe83df364430c861b07ea07bc17f872f1c8e0ff471c83ed0906121c72281951a9d0bfe1fa87110e16186472083fb2b86311a0f7c1ef1c7903ee07d8e2f05fe0e5c6ff42ff81f638bc17f82d581ae0b5217fcded040a03ec7178049006e0cbc17f8784865f185c30c83f51b9e362217fc13f05ab0e646de41ef880a57e43978e4083db0e5c71740fb86e203ec0a48385025d0526345876c81f705246ff80fb03d31bc471e40fb9bda1a2c1b8814d01f6185c30c876d025e1d9472281e932ee391a0f4cdcf0f82206c30d94ed1c7218f40f580152ce505261b8868b02921db4097414986e237b43e087af0d2a1c4430c861b0eca39141d1839d1b7a0d1409f82090292340ca7681e91c8d052671e80d9029107a671c863d03de0ddc56340fb9bda1a2c1ec82ff1c5e30fc17f8e2f05ce1f0407d813f028636f472096852c6a38e401381e90e5e391a0f4d6872a56353a07dc2ff1c5e0b9c3e080370c2e18746b5820901f6391c6e78cdd03d206b46ea80412bc608840eb82d527f6388c0f68d4f019a03243f941ed809e186430d961f1b520cbc563863d1c72123c28683f283d354d40f68d4f0c7a030c2478e3881f735ac17f8e2f029a0b9c02487c10452384c6ea81ad2a6a07a46a78275017e37fc00b808f2ca234a41fa80fb0f091fce69494c91bfd082602f8205041237fc7238d030fe535ae30b861900fa35ac1048d89a756391a6b5c0c705fe38bc17380490f821e146e78e471c261cbc6ea8e41035a1014a9a8e3d01c6353a1ecc2e71bda01243e087a5006e1c4438586191b220c3c09b80f5024e13ac1cb8dff040a34247228d6b00fa031c6c4936f0f0a353c71c827707b2534a6b5cd6b0732353c0bd8dbc9b131c44385861900fa031c071936f1bd21e126b5c3991b7a035c0b987851b525ba471e881d1bcd342627586190c3613cc27b8e41312238e266ec04904121e123f9c7af02921efe1d18dbc8293068cae881a4800735cc17381fb1bda1c4430c83110006096c0f38dd505c20b0454e40fb81aa032471e8d4f009a48ca001c2070092185c30e8d89007e363c6b58deb1bea36f407581511a12052466e83151b221fcc3fc87a30f7e07a400181ad0f12375410f94c91a5203246a7804d18fe4bdc0428da91c82103407d8e389beb36246b58deb1b1e081c02486170c3a0c5c3f987f90f7e07a400181ad0f12375406894c91a5105266c48149009e35ac6f5803f040e03ac6848cdd062a48cc3f98e470f7e07a40f781ad0c7a375471c821f327137ae0a2813b1b7a364407e87a69ad7362417382ed2866364266ece3d06221c4430b861d1ad60ad466e80d5019e34a46a794c9189e0b726c7c3110e660fd45be4d898622185c30c825b1b120bb46c88d8f07ea373c9b98e469bd338f46f3c3f91c71363e188825b1b1e36f46f38d731baa0b040a095f5040e0124b0a4de7819603446a78d291bc7023c06380be9b9f0fd46e783fd1bc3657471c4d8f8622096c6c482e9073638ba12dc71104b60b7cb074d899ae605041038dd5035a0b040f487bf0fe60c4a6b5c2072c1e37540d681e90f7e1fcc6b58dbd1a1236246b9814106253626b078dd51ad636f46848207035a07a43df87f32456364409d83149ad705146ea81ad040e07a43df87f3062d342615a960f1baa0af41d08e2299bb38f41038049062a1fcc3fc87bf03d2000c0d687891baa57e41fc8041043e493471c4c53811e566a627c08f015d30e61b88c38988f4dbc71c4c3f9c8a30e63b88765025d305606580d71a892f9e18f8d84979f4edc3994b5180ee3052178ccdd02e605d469d412f951204bc1bf82f0825f2f3c6b58617189e0bc41b8812f0d261a0c30d83a507560d3c5cb87330e6a19445f386a116a2315438b87771896180461c967b08c230fa5a8cd6b0c2e313c3418b5097cf04bc39a87330ca235ac30b8c4f0d061814625877718aa2d46a42946f16a260745f34c3fb16630b2619c4650b090bc66b5861705e2313c0978bcf0e6619446848c33290a0da41af8b5117ce5fec6104c3385e235ac62a8d6b0c2e0bc462787170d522f3c684834f025e1ccc39a86510c32314c34586930d06186c62387771896149c61c967b187e59e4c598c2d08c2639cbcf85f30ea6124c45f97771865311e6b58c471a1b1ddc6254c479ad6185c62787170d52194430c8c530d26) (ReplayFast.packedGroup 6 0x35cc00a85dd1b7907be2ea8e4083d7013463f41c389d613bc093c0b91c7104460c18dbc8173186430d99028013002472280031ae61c3cb048d910a22342457f4009800635cc38787112cae5ecc0048dbd002b57a42bf954b0af900260018d732cae36a40b98008801f054401f804f01fa4dac006c0df03550026b048d908007000c00a8e17022208441068dff04b63752001c00d1c7a005470b81410006364407a800f1a52049c089879d00121eec06d80b91bfe37b4a7181fa824f005470b86170c3a0ad416082bf1baa388c13281da801f000c6c880f5001a38f400a8e170282044406a800902260ad416082d51ba9002607a80471c7a005470b8141006e186430d87990f3a1e8c3c483f52bf20fe471c83ef09d6049c17382ed16f237b2001c00d1c7a005470b8141022200dc02781eb001e1fe43ce81ef0012353c02287850f6e08246ea82c12c72044c6d480f30022070c17f8d29048e37fc001831485ff187430d803d31fd08260068e3d03de00dc0f580151c2e05040048d4f008a1e1497f800f0f3a013c08886170c3a186c020825b1bfe0bfc15a811301e6002c07b80331b52024469480a3047a642c10442ff802a044416ac25b1bfe576c104c6ef1c8d00260068e3d03de003c3ce81eb009e005470b8141006e185c30e82091bfe00246ea80412c3e36a407b8113056a0afc93895db03b6388c6f68e47047a099466e8d2925fe022a004c00f0f3a08246ff800d1c7a07bc0f5804f002a385c0a08037058258e40898da900120044b0f8785007a1edc69482470385082600a8e170222096c6ea96392dc636a20f7c0c7019e03546a796191a51003e0068e3d0f76003c06d80b91bfe22346f6400f806e003471e81eb002a385c0a08789009237b400480151c2e185c00792711baa0b04475400f82221c4430c82b505c2548c173800e83d70fd420283f91bc23902006c00d1b5203dc00a8e1703d60ad403181412cfe044a0f5c00d1b5203dc00a8e17028207ac089879f0ff6018c18c408b8116034c05141eb801a36a400a8e1700c6050408880370e1e1c4438586170c32187430d82c1057e3754711804104b60764aed935503b649c41328dff0106391c11e8ded1a52034c02496110f1e1e1ca888dcf1c7257849b6400d802a385c00682b505823754aed8732801b0054088871103d634a40f78dd505c2003471196050496295a006c01502221c440f782e103d600346de83a11baa34a434a86831bfe09b41238a5683df00346de81eb1a5207bc00a8e1700c6050401b86170c32187410495db03b649c4723823d1bda53ec0248785153a195454d42098412353c00a871102220b7c0068dbd0d260bfc16a8d9085ff03b40a58105035655e41ad860325de05aa16ac193072a38ba104c0150e22044416f80411c2e050402696e9012a587c9508e451b2203cc68481130f321e8c16a812683d700346de80ed002a044438881eb05c2491c16f41ef819256346a741eb801a36f407696df1c865aa4549948509b62a7c720856b0c0a2a62006c00d01a2032c6948d4f007a0134b74961f1c8a05fc6c8400d802a385c03186170c3a003415a82c1057e375471181d903b6099403d823d1a5207ac0518089065d07ae3c787930fba07aa031c6170c32080410a8e470836199a006c0151c2e05040f782ff1c5e0694104878f0fb20c4c00696e31a9e060c0bd8e451b22590c70f400d802a044438882e11baa385c0a08dff07b20034b938d28801b00dc12380a329f624ec00680630f090f6634a8683290a09b4b6f8e43152615ac54f4313802a044430b861d04b637fc18981db24e208f4ae68ded052209dc197d3bb1a9d0c4e00a81111c2e050401b87110c2e187416f82d50626548c3fc80f30012002c07a878910fe36446e78d291c8e028c11e990a85ab185c30c861d05ce003c6f682ed1b220414095807f32b1082600a8e1702821fdc18c41ef802a385c0a081110f621ecc3fb87db01f6375412d8dff042207ac0f6c2b5063107ae00a8e170222096c6ff8211028200dc30b86190c3a186caed81db24e20764723823d1bda020ca8882911c7209dc1f684871a9d03ee3d887f702820834b414015802a4bfc07d81eb1bfe07bc6de80d703da08240f582d485ff06140c08e452dd2353a16ace470dda37fa104c61908362d4418f923717ce249c4788ded03ce23920f6c0e901c634a46a781ed0112028a0f7c0fb01da0e6471798310d1617f461c8e4483d7082400a879b0c2e18740f58d29007a0244a64987f1baa388c16183a31b7a04fc08980f301ea4a840278d9083d7005497f82ff03d6353c04480a3047a65240f78dd483d70bfc16a801503d637541d18dbd027e53ec0f7c24b03dd0bfe06887be85ab0ad4af18dd5058607ba104c2d51b7a005497f8da9041234a417f83a31bfd0bfe06981ed2c210b566d482091a52005497f813f2c260f640f682ff1c4508266d482d5074637fc197820907b303dc00a879b02260ad416195e31ba90cbe0ab80fb01d200f400a87b7028604dc7208d91083249445248ded044237541cf8e23048a532a17fc39d1bfd0b566de8da905aa05d46a742d59b7a36a407d95d503d305e472240fb81f607a46ff4209873e388a0f6c6170c3a08f412394df1ba903ee3df80fb1a9e06040f640fb802a1edc5f38ded01721e6c02681eb1baa))))) (q (q (q (ReplayFast.packedGroup 6 0x31c349870f03d612e469681c501b6155c69083130b81054e00183af1a2e0ef4349868302a6119469680cf1a2607ac68c81ef031634ca0f7c0db1a42223468f808f1a36345c02e80c70006071469885df087234bc2fd83a31a4a538c2f282ed185107160a8963682a7023c68d81c51a26033469081530f8234d468983d70d161a4c38786170c32161c23a8517093a32dc3298cb8838b023c68d8d1703d634640c5815383de34ca047c0d10196023cafb8d1302a6345c0e281731a3112e63f98d2b09d613dc27a8d331a5e17e420c953c838b5ba40bf8d3282a70344047855f2bee1f0469a80cb1a26223468f87f31a5618f40e2804d2c3e054a0e2c0030c2e18640208a3d0c4634720a9c0d1011e032c68995f71a325b640bc8d32811f023c6f184b8811f023c2af81278f821cc2047c0cb1bc61fe46a880030abe1f046af861d0c2e53246a08623007a031c30c8419011e34ec41e8d430c7a28fc97a94e31a920bb4626408f8832023c00180cb1bc61fe46a883af0abe1f046af861d0c2e53246a08623007a031c027814f010a08646a1863d024e2054bd284370975049e030805f10de196a047c0cb1bc61fe42af861d0c2e53246a0803d0d161a4c24e81532c8200f46f1861d0abe185ca6480cb1a821fe40a9808f08da354400187c11abe188c34a87110c321f0c093839d1a86352c1a5963f0c7a206c56387b72c520d440e247c38abe1f0439b415388da032c6a880030abe1f046af86230e1e185c69d81530832356428984f51601054e0658d3b00060ebc2af87c11abe188c03080c70c2e18643e18d592b8613d41ee8ce91432206c31e880f1a860f1c0fd821909ba538c04281531a6d1f0e0658d3b0006188c2af805f018e185c30c883d1a8658fc31e8821147e1f0c97a94e71a9120f602881fb25ea538a3fcc0cb1bc61f6424187f90abe1f04206995d0e611fe66ae817f1a751fce24387d88fbb000c1de8a4f0c7a56d23edc727053e61423ecc6190c36330a3e0c41b16f91efe1d783dc8abf035c60a855f01b238143df817f29ca122470647bf9b16023caea8da502f238323d2c0d703491e8e28681272b951e6611492c68f2b2c8457b856516191e2e57a98a3163919565778af707b62b7a2e6c71f30210a460d296d10521157e06b80d11a41143602580491bdd12e606c962088e72c142b28afc88df08a492f43f585b6576a1f1c6eb2b710f663b98c48862b052c0d543138d160e6c3b64301840a092413b878a83df17f40f741ed826e586a0f4c6170c3218149d58734824f0c046c24009898a139a001c003024e00243984127ab9e000a088c3910e69040e6ce810309de13cc6c941039c9a13dc6cb40a182965262047c04f020a0bfa031cd9f0dd63652004c6170c3659ea001c063001236a400196571ae500260478d4f00c6002405085fb02ea36f2050c0a1011f018c004808f1b22040c72285fb0625040e0f68e43009a000c6b98c7f1b5214d434186930206118438785572cba65a4569408f820638f402680031ae6018c0f68e430012172401f80fd02224a847228087011e34a4cb480d5014a1e5441e846f1c72103ccae4103809a000c6b98c7f1b52018c00486050bf207a46de40639c8207b438780031ae658246c88103024e1a4c18a80ff0aae36a4721800900c636f42fe8e450a225a5a093c4eb09ea049a18ac0031ae658246c887a70627018c6de410383da040c3088008820707b4341869308c2390c0018d7302061d5c9a541ed800635ccb0483131b5200240f68dbd0bee39140c58d90862707b46de80032dfa35ca104c70f009e014c2894015809a511a007c4190a6100260018d7303da36f40a88009002a08242a38da90356039406f800f1a9e061c6c842d581ca06aa104c0031ae607b46de80150d26040a0f6c0031ae658246c88063800635cc0b9817b1b5207ac6a74015802a0c4c3af80031ae61a0c0f78dbd05aa1d2c3ac9609181e364470b813900c607b42f78e4128de53120f6c7790e6a234ca6287f703d907be0a896e0802b0c4c00a868b0d0608243b6873503de0c549d7858083df082439a80031ae61a4c341846103de15fa104c3d9290a000c6b986930d061d5cb16857d004e11948af994b04110f6600a86930d0615fc721846107b10b5616a80150ab6070cb4f43d99922157a197d76d22bd0c563418e430eae5a7a189c12f0626185c30c8e470eea56ea189c0031ae60c4c3978bcf1bda582470b8d91329a0bb43ba8aae8627000c6b9870f0c2e186472094390e6a48ac9d58d910836104471e8e390a2617ac27a8afe8413082439942d58afe390a104c68303df303c3ac411181fa58d200ac0151c8615fc3418759290a0da40884015802a5b3a0e1c6830ead044653286171616187454b81db0382375200ac6830ab61d5a004c6930e1e39140048e430aa200546d485350b9e2c22050ce45031e353a00ac6930e1e00242a880031ae60054694934d2b6500560018d7303d6028400a86930d0600242348d4f1c8639143458e3d093265a42e68473190900560018d7303d6353c722801501da044200ac0031ae6005420c86930d060024050846903d6353c722868b09721274cae81951b2100560048e431c8a000c6b9870f1c82070c2e596090a222bfa004ce45000635cc00480152cae07ba00ac7110e1e5ecc0048e450006) (ReplayFast.packedGroup 6 0x1a0ca4295ed016a15e4230405f811e01746c38003077a1a4c387868300be18042fd86051b3211842a8934a80bf023c02e8d870022000c1de868b0d261c3c34186190c3607146ca80cf1a76597423085f70a2259e424994e480bb017402f80610172181439a41c5883607a20a9c75708c502e602e80c72dba1cd4030c06100ba055c02f8011007a031c34a86830172054c16c811b181e09ac0108027044a4904058415380ba017c03080b90bfa1c3c30281c50206144c34585fd0ed604bc3029485073203fc3b98cd08173031cc18406180be0044b7584590386004402f96eb08b2327402e80610746118c70480cd1ab50186008805f2dd6017430284b303d21cc202fc05d0022031c02f80610172000c1de870f0d2a1c4434180152cba043cc188399073e639c1a2816a81ff1a2c3b5812f00060ef4af587652bde3992030cbc30022031cb0c806080bf004402e805f01fe031c01386830d26000c1de80b108c205440d581278c021cd207fc1510e22185c30e8015023a0184a6483a105b9017e02e801100be005405cc3a300c358346a280cf1c09017e16c805d0022031c34a8027073e0e8c904405d8022023c030808f002202e402e805f018e009c3a580ff1b6a033405f8d3e81ff1c3c34980272bfe155c6e28003077a185c30e94c90f822fc43c5405f811e3684008801505e10176008808f00060ef430b86190c3a017c6e0805d05fe005402880531a7e03346da94c90f822fc46ec8a3e80bb023c02f8dc10022185c30e80ff00ba34fc0668db52992049a02ec003011e004402f8dc12dbe371407f8d6309be03cc06394eb086e01743f995171b7d049e00196df1b8a358c26f83bd0c2e1f045f88af480bf0044047805e8173004404780610022031c05c96a9290a023c00196df1b8a049c07f8d6309be2be2093c08f0c320bfc00a806f00a2014c5268d3f1bb203345be8db48173004404780b9002a0bc46d040b9824e023c00880c700060ef438786950e221a0c013810f22be57fca428dc503de02e4a62841902a62fc45be98da8173000c6e1825b09b202e466884f51b7d07be04780272bfe3714063915f290a000cb00968d1b8607ae26c8af882a7185c58e4127811e0044030cdc100bf033c6f18d3e802b00f430e861b002900460a980d3024e07ac0f7825b017200447008d8b01a6381c27a808f1b6a031cc0f80d300060ef40f18aee802307bc0f5825b0172023c30c87c10626004417381fb0746361c6e18dd91b7e13d45814011911a0c4c0f787c103d6096c05c808f00ba018402f8003078e0e8c6e18db31bb236fc1d784f507c2126c41080112c650f1e189808f0746361a189c1ef0f8207ac39b425b8e1e096c28941ef83d6054c06980d5011e37043128e0483d7054c06980d5011e07ac6e08e05074607bc207815301aa07ac0698e0516fa1cca0f7c15301aa07ac0478dc101a638141d18b8902a6034c06a8e05111a376c0a980d501a638144468df11b2a186470c94e305da2aca0f5c127018e5b7420c815301a6032404780c700060ef430b86191a7e36d402687f30f8222346ec873325ea01045f88a3c824f054c069808f00060ef434986830c32049c29381eb0c0a02e42ff85f91b0e36d46df8dc51b921f0444684f7087e37642348c9883d7034c06a808f0d16370470285fb1cbe1dac0978765073638ca093c70f0c32186c09385130a2216c49e383ec824f054c069808f000607bc1898127097207ac6c385fd0c06040c1e38d988973000c30c8dc31c0e17f430187c1111a040c7318e67087e3262093c003077a1a4c34184690c06049c6da41eb8b92034c064808f00ba018400186170c3207ac6da8dbf0f8222341d784f51bb20f8464c8ce910320f0442a851c83d7000c34586930e1e17f430181030ed6154409783c71cd6356c0018ccf097213740f58d7c8973000c0c58ccf09b236b2189c1ef02a6032406a808f00060ef434586930d0611946e08d951c96355472c84f5097217dc72f8493062512e672c80031cb60f1e21f84d919190c4e063818b273236aa0f7c6190c360f1a0e2c6050625054e68b81531a5607140f786190c3612e4207852707dd12e638786190c3614441e3d6790e6107be0478d1b018e17f469680cf1a2620740f78d18862702e412dc40d2b8507160a98d2b0c32186c0e28d33062602e412d83f28627054c69581c51a66176c0478d1b0c32186c95f83ed2b86096e2478d2d019e344a0f7c0c7030e344c24780c2838b054c695808f1a36031c3878587038a5b7428841c58e221c2c30c92bf26dd054e68b8153038a07bc0ca8d1283df023cac68d1a838b062c68c415382a6000c1d78d17011e346c02e83bd1a66071469680db1a42223468f825b03de17242fb85fb1a6226e4697843909ea568a12dcd151a2e000c1de871102ae056412d8d2529c626e468e82e10582581a0f7c08f1a36031c0d541c59a66023c68d81c51a26054c02e80c70bfa07bc21b96dd1a2e345407a8003077a26e4a8b41ef8bfa4afcb6141c59a66054c68a8003075e345c0478d1b00c2033c0668d2d1a421f0469a81ef038a34c418986231a3a0e8c12d43138006137c1e3880b0f421ef20f7c7c102ae056439b41c5811e346c063963682a7345c0478d1b02a2054c27584f709ea34cc69785fb038a344c067800f1a590716275808f1a36)) (q (ReplayFast.packedGroup 6 0x741f5813d11f52056475883d071601cc00c812b07120dc429f865b102a23ec29f8077003a0fb4162807512ca25844bc896d0f820f6c09289770cce415a47dc53f00ee00741f687f305360b1418988fb158e28244f18a4b14361d04a3d84c50f821cb44008625147923ee00b80710a7e030418988fb13f2287c05d83db024a3bea47dc1e70e561b2c3f9829b0a7e1cec38d88ef137e270c4e384c521c523be1a9947b111a200c376984291d720f41c4838b06e214fc3f98313136a256c4cc829d28f61ddc40089ab0cb620544d189b12f5e269a474c53f00e200f402180770ede1db4340868f2a5211a42fa84be88830d4cc1e42c58a7e240c03880770a7e10dc25d883d062600f400e804100ea0b144be84a308820a5c49a877712e6205432d83eb12da25e41ed8ec72272091c8bf444180e201dc29f843709760b1425184410f7a25dc1e08968888320f43f9803f0082010c03a807722663f6c16082c3232e46941c8844125ca1ef43334441907a010c3f98041226600fc7ed82c1232e0b0c8d283910a7e4754972801b003a010c03a807703f20fb44bc91530c7a4742162c07100ee14fc21b84bb107a005c060831300e6006447482c508822544251877712921dbc40a838b025a251449e88e58176049477e444180e201d4474829700ee14fc21b84bb002e030425180bb007a010473f8f35048e3d42162c4a30b0e02ec038807511d20a5c36b841f00ee14fc21b84bb002e03043f98313007e00f402080431eee39fc79a8ee311ca3d4423c8441048e0b0c162883128ba2542474c6d7083e01c403b853f086e12ec00b80c10fe60c4c01f803d0082010c25180bb1aae3ddc73f8f351dc6354c472844105860b041628f651eba23a42c3847910621dec9008753045e0d744e748e9aaba20f2472c03d00863ddc21f8e7e91c7194437948df85165c1229fc53f107921563bb897290331b74469453fb17e0dc43f988190e361b749c0853f0eee16f43b597cd142a161c51184c907160e244d589c905361cb4bb5453fa7020dc44b9838b071216f4be6895b12be25b44b8872d0ac2132429f481d8302064c7ff48198dba1db4189897d0fe60dc41c58389136a273c14d92cd045e5f342de8587145e287c26488c70e5a0494bb586f5100120569c08077003a196c1f68073003201842d985272b09196e00d801d00ee638c40e813c86d755340e08bd48627237c32d895706260dac0388075290a1d6414b8939102a1aec40c885491bf0ad41b5883d0e86006400d801d0eb21d6c34086830eda1daca39838b11be0acc39a871524c2150c26a48df856a0c4c1b587590d7620f4340876b0d061d6c3a18019003651cc18f82b30e2a150c2be48d387161db242ac36b0eb21af442a436b86d20daa446c22f321921be38f946286d70d3c1b58855907a51ccbde807500ee238c48e88e911ea237c14e86ad0382253c912954d26660dc447792e50cce4c72428c22f045a24d241ec80b125d208e0f397de8627208c9ea97bd101601c400e807500ee0c4c50889d530e64e0442a89eb097628241f686670946194c98f91df07b627f2189c80b125e208c9ea97bd00ea01dcc39938110aa199c3988519107a161c428831312c24ef44b8485193a24ef44f8431380ea5ef403b987310aa199c03893d5270212ec41180430dae21444ed8a2b07820c4a42ad3810032006c00e80770db24fbc97285b309aa0fac92593cd0606193a428c4c710464f54bde807500ee199c398931f0a3220f42c393bd13ae5a844f1483d8e661dac3b78681275d208e9ea97bd101601cc038807500ee291c4bb8a0713c261cc514938113ea208625196f0903b4fbc2d983ea90171dcc3ba880b12fa08fc4b9480b90161dcc494480b903a196c405481d80e201d4a42829690171dd440e880b11bd207614589172f7a4f5440e891d038223a240ec0410086447c47d891d0782242240cc98700e200f40208077132213042538eb90496448240ac28b1271202e1b59758887b10f48bc47f9807e01041a7934925f11fce03a807300e201dc47642e3807e01041ad82e28f8f0a6c31247b7878215bc3db47c386461cca3e0c04100861adc31d47bd8082010ca0147b7a85e4c54903465b807e010432d41ed808e07b23c5c72724591cde1e081c1226d1abe72892068cb70da49a446258c264c1a2efc4c910a2507a2bcc18f030e40322afcf2f03163baa28ec5f30ed5144685982c321ad12e683694b1200912a6ad6853a8937608409286f488e342e488b440b8d521ac44a643dd8d622f621e3c71d27210ec6a3f83510f8d0c4e25198b883f70a74390856f0d5e07ea16cc2a12ee5096e2b7889e83f70d4c96b833283df149ca3841e9ad2211c42544067875e019c41194f707b9071620583b082a7091c80b40b9aa6653a4b1c40b5a59a4fbc1f840638e56540a030c38b2849017e355956080bb1614c56857e8023023c02e8d870022017c03080631a760134b2e8c9d290a02d46c580db1b2a11642318d98816b089c1d182730e69018e02e80cf019a36543e08d8a80c3023c02e8d8700c2365406d8d8b07461cca030c05f011e01746c3801100c21164a5e94850b09018602e8d9900be023c6c3868302a5017e047805d1b0e0044063806100be018c302873080c701740638011011e361c030805f00c5018600183bd0d26) (q (ReplayFast.packedGroup 6 0x20ac22486b311b924fe9ea8039006e27644ef93c9247260542ad834f06be26144e989bb053a293a49bc93711e600d401c89131292241a49bd3d511f123cea4285752792555c3ab875b0d3e0d3c1af88f3007200dc49b894b127e1c7c14e980f149923ce01b88f311ce246c329829d0b9918a601c803b0ca618a2527c4c70e425e1cbbe82cc949b00e401d871f0c59292e26397868f7700d401d97488f3b00e401d87170c59093e01a8039049d022e069820519a6022a089d4cb05861eec3ce8112802f005c97b4a49802e4ab20e5c0170395291e00b97b09487005cb454a3f802e5c4251ec01727e90f2600b83c888bb005c22e42ad802e0ab251bc0172e1528ce00b92409463005c5244a2f802e5b12515c0172d7128a600b92f49447005cb244a1f802e562250dc0172465286600b9570942b005caa14a11802e541a506c0172759282600b936c940f005c9a84a01802e4d624fec017262127e600b92fc93eb005c8fa49f1802e4a4a4f5c01723ed10c600b843093cf005c9554427802e109a4f1c01723e5278600b924c93bb005c91d4033802e00ca042c017010910f64ee843d230a10ec8bd443d887e10f24eecebb1d7210e475b49db94be29ac4438a6493af59440b349c783ce271a4eac205042245224e8c249048a39ea4e7c249048a3aca033c3f700cd272605297990631271ebef92a33095270e9c58902937f07f4a09821d0e7126e6309871f053622924dac70f0e1a60a24d8c6d903f126be00b841925c126ae1ba9290934f164cc2e46698e7619a2497d815125d268e39f93ec933f0dfca2a499b842a0c620e3c0d1038d007614e801c8b2f165c9af49998e4a61424c8c37931a9261e389971a93031aacbcd497d8e32634a4bcc55d291122ae39288aa92ef1cfcbca49738e3263324b8d79f164925b638c986e8b9b1ab42e641e1809607824b4c70d08150ec611683b092cb0d449a049618e3665421f1c49f07c5257e30e992092b71b4cc6849578ad6637a4a8c71d3189221e3678886929b1aacc3c49498d56557a4a2c59b283d0bd61b982f4822704dc08940f781ee57f23dfc3f70f7d25062dc94dc927b1b1c5dd493b8b7264d233fc73f0cfd24e638e9774926b0de4bb5492f86d25512209c68f082524a639f944a924b1c949ec491d8e465ff2461c7191185245e362929890db1cf443649098e3e4cba481c385307d1b8e39f86e291f71a94bbd48f5802e107411392fc822703d408948eb84ba5b92474c21f074921561ab8aa090a3522cbbc44fd899213f4a2d883d906a213a40ac67d0cf61cfc26393ed2ffd202e00b97d125a11fe63b98a388fe705d478047c18f8215842ae8a0c8f8328042b58a308f7b1ddc52947b98d021a1c24b478d8302064c80446f9830205f478146e189564e5c24a952d2a3106b644886e125d502e60d680b8829b0534b1894f330b5124696084912d4d11f605d86cb08fa11ec33e86f1284d1b06124808a8cb7005c91b4639802e599a0f0c3fd03c114de26387270d8e0ddcb89870906da232496f87670a6e0ce231bc3ff007603640a287848a7f02442a3816889d3005c398873504524fe2271c30d28da0c22220c037006a3a12205c1552c9d0f9e13c8277229d0c4e7a98f4304ea3dc2126c6a704560a2c12642e3a25255648d342c580565d3a128c6bf046a02ac13641e5802e1c4cc9383e70065078601c94a8838f1e34b0940779d8a5ccc8bc407589d21be42714073802e021497a8071844e1cca021c01701de48cc97a87328083005c0279312807f4714760843b237500f638c856524fe5c8200dc39705ca0b7c10f81b303ad0066a5e97330751005e405892f002e0c8c99380190c3e01cc00d807500ee50e43998667027a0784a8493ee803300f447a8017007e010400c83672691006600c8017101601cc0388041008601d403b81c70c76291c19187330cce07843bb8a32838f071c4a68017264e24f414f8041008618e4328803d00321cec3fc865d12810786167865a838f202c49786810eda0dc400b801906aa0b14171832326361ccc14c83cf10061f243e881c70eee0c4a0e3c017264e00641aa82e3045e0ad4205889d051607840f2828304a209340e380c901121ee43c780a4881726bc3e0899a86270b8c00c8355002e4c6c14c83cf10062214328932706261854368932d304a26ac9c0899e862710dc18986c10cba2492171c019002e202c0208043130225dc993863b0f8250144ad86810d3e258449a8851053e0d544b4876d0e3215bcc7542c580320104021869f0c76102a01ec2e3002d00661898928802f0b1441e80190f7a14fc01e80170882258229fc0410086503c31b40178f7a14fc00b47bd907a0064972801b008601d403b86670f7a1db434095948a7f1104162853f0176274201ec83d00324b94162803d08830064474883c807b278c32989e0802f006400b80710a7e03047ba801b00ea20f400c92e503f2005c038853f01821fcc01f80411e8e3cec773827505860b047ab8f6b073a3d8200cc313102a006442a897c8033205416283130032279c3bb89dc8033006403880770a7e205425f87f311d60a6c41e838906e20c4c01e80430f8211aca94855b2f9611044fc8a37139e28bcc798a4288831fcc351801d0eee272200ec71b0881006603b853f107a23ac1c58073003204ac1c483710036) (ReplayFast.packedGroup 6 0x149c5058a1d098a1ca41ed85a524864a0c328884f263a221414289b2800b248c46e800500b2290439186cd00b6287412786290ca2199431f89b309ca0e144bd44e591b6146450584c50df627dc51189fd03521b3439184e50f762734c9288b28df71b341ed85a32485139646d89fd0352282c26285190d9a1c8c01d8037144625ec272860d0ab601d4a2888b489cb00ec01b85870b5a1d9c51688cb11920584421947d0df613923ddc03b006e220494b8841119601d43b3855b0d57161c306463f9416131428c86cd0e461152314ca0b098a146498e89b308ab169c09292b511c10b2e0738296849f248c46e8059000a290402d8a1d0e6a1b34391831106460c7c4ca89b305360e0c092930b11c1016e3668527289e1cd44ca8311063e26cc02d88cb287e48d44fb85870891016e14d8039006e1f8c16587211415016600287731246016402d8a45049e4c7c510424f8d464c744db824f0e56185450784c508a9093e14d897f132e0dfc0f3943112a6093c3e2889c88ab1c6439d803b006e21c43ef883f0c524e54272405b924600ec00180370e8a4e0498e87310e66146429685270646504c1f8879d00b625ac4d2837f03ce1eec1c48fc080b700dc02d89e912ce26841ed81e71f85016e394873b0c2a00ec00180370e3213142728845107e221443882990e2a016c4ce829b1311016e01a803b006e0f6c8f88fd91d164fc437584551fbd0166491865100b2291431f8a1700b6281231fc975289e0184a128993135a0dc41c488ef1395016e38c938113e61ca41ed91f1110e169402d8881144e50e43f085af13261dbc47383891395016602c892c8c5300e401b83110646265c38d82ca80b3198c32886a312461b1401d8003270218a41f886ab0b0e16bc02c896313de27a438c891b0aca211441f87c9110a2184912824f265a48144a1899d2d8e26f202cc5af0ca21cec45894390e6a0c7c18888750c7e47c4443888113521f8402c463f934a0dfc31f48b18b5e161c9c087450cca198c328803b000600d401b85190a5e1cbc2fd8875116202ecabe83890d220e9c1d593f306ba4b04cb7879d1ce922c630a887511620f6c4439243098a27fa458c9c531ee284a43ac96b110e25ba355d3810e8a194435186ab10ea243c1ed890090eb00ec001840b007200ec01b8fbd0c623f623ddc9a5131a23bc4e2479da4d25caa355c76f07120e2c1b8938128721cd418883990c16183c2ad938b0f3a1aac4ce862b13111e7601b895912aa257438d829b06a622ea355c0bb0c7e0f6c2d28f7a8c7f26944c6862b85364b72314d3810e8a149c03085b326b64d5cc2d44498a4e1cc439a86630cca0c7c195862900a611244f046298a4e4bc2224ca0d2761016601c803706220c8c02c898e876b1cec26393c1267d016e01d80370a32149c50b84c52506512427240598e3624fa02bc3110e7101561c089c6800b18a4491862b116221d4355879d10f620b446c884710e6212438b85c9006a00ec1da84490f7619d4483805500ae016c02c803b006e62a427385210dfe216c00286530c7d0ed62ad856f13f627fc29392ef0b5655b41da860690eb1c5c355879d10f6211c46b89a1124621d438b86ab0f3a21ec42388d710e647ec50786cd11c3169c91a48d9806a00ec21085670891235e01d8037122521d6355879d10f620b443988490e2e00e49c088d7133a21d44b148d78f765f7c2b7896703ce2682458c6ab0c561e7443d882d10e6212443088d727020e2c458876f0b0e16bc9c298bd13dd235e31587170d561e7443d882d108e235c43e87e910e6212421b803b006e236447089138ade0022470c4eb0e2e187c50786cd11c20f5448981df2549244e18f803b000622b44e088e713160a84a87830b2a76596c6ba48e1863e51a447048d991ae0c7c2e488d9141e27ec3668527289e238639c898b0ca2239c32099251381236602a805700b6016401a803b0ade11243dd98a90cea1464290873910b61944002863e91af1bfc39187291162283c2b79786916300ec9c0806113da27ec2b788fa8c57237431589b311621c7450548b1807221d44bd462b91ba00e450594a10e3a21ec4239471007600dc28c852709ca131450e46299246237446b89e512f618ac51688d90b0e238452887230d4218a443991fb109222c4b7f92a506f626cc0ef88ad139923869c085b313ee2874329888691b325ec3158a2d0e7e185446c8a5127021dbc4fb8389139a1a84c7b48d992f600e446c8a1d0a4e513c4ca871f28e221d44d948d992f600ec45a88cd2632282c38e90588c5723645289343143a22d446688850c5616b4c5e89f68c57232c42188cd263200e401d80372706282c261871d09ca521c31548d9807216bc3b7838b141626cc38e887491af248c01d80370d521c5c3ce887310f647ec42388f9120e246c46b85190a4e139426184c514264e0c2d785871295235e35487170f3a21ec42388d910e621248fd892311ae12cc303858712264d0c2d7894b11c222d4496494b92d6288439194b49227246c48948d9923615cc48948d791ae24dc39a48d78c3e248c03688d70cce5bfc39c831f11b124fe14d82ca926f0cac1948a0d1466184248dc565149523ce2d5860a91cf00e401b835330312376479891311e624dc49f948511ba239cc0a891a91bb241c21080350076158c3908a4b108a)))) (q (q (ReplayFast.packedGroup 6 0x42124e5d12b048e3afa4e3c7590d020dc43b6832d074a0c7c4ce87590d020dc43b683a5063e265e1bc8375132d27161bb8b8e9383126424e9591302d26f6376918691d30dc491c9485137a077419488e8937b48e4a42837106460e941d3821f03ae00b40d987a705bd26ee60d8c37169a25945ef49b78b2a16442c68ce293675f4c39849ad87060e145c049a796560e045a4499d933a269663e982b18952676c16837b06ee2e424c7c98f06fe0de41c28c208bdb1fd42f683751722265e3ba8b96931f25e41ba8b81165207045c94979974a0e0c5c54917922e0dd41c18ba4922f2e04594835117151fd61bc837f18421dd460e45ed97322e7c5d08b9d12f22e6a129c58f06ee17b42c7837713124c744d28252851f08b41a881c10762253c2e68909051a48940a08337062e1fd43cd94ee84a715f43ab869f0ca208b41a8891703820ec44a7947f0b9a2424146828f244a21f40a083370f960c5c12996690fe92626a42898f16a626241c188d6931f52141bc8b2c931352145a9863f1695245e3ba8ca291b71ad4314865d063e4f7a2f6c7751851163e15a94851312163c46d88d7132e245c36d89950bda318462f92cd2f9a16f497286130e3e161c62d8c5907161cfc264895518321cb42ef88970a324c649f5947e8bdb521415a86db132a0a741a8954d244a263465692e507164b342c385bd2f9a553440287ab0efa2004426922506a20a7435393a7133a327c5d78c97024a2514365898f02c217b40cd491791b6163c4c48917053a269a48bc8d718c22b1c36e97cd17321db4145822b0716269460c891718bd269e46d858f13120d44aa69225134e32bcbe686a7274e269465549a793125534402877d10021fb4912835111b6163c3538add0dba269c3b6838b133926a632997fa934f5f342de93a7134a325c4cf8bae934b15f49e449a1836618ea4cec351185a4b34be685bd274e161c6138c251856058426493c90ab614ea4cbc8db11ae163c4c4948518ba32a4353829d06a2553436e9225175a1db44cb828b071632944468c28932f0ad436d93a7132a328a4c6c6ad274d236e3ba8ad48c7f0d7c46d458f95aa12dc4c482b50e86263414e8351045a553440192250f921f442c786a70eea322c5d393a7051622741268c8703be06f430b929d0cba3224c868c2328e20c7c1c5830d0ede49d4b1a458f93120ad425b898d0eea163c56e84a50d9218fc4c78a768c7f606c1c5876d0d0215f43ab458f894a1b24353954d100621dc442922506a20a742c7931d274e1944379828b0c7e0e2c5d592e523e22ec231fc651193632b48f8865d195d163e353954d1002213440187c9244a0d4414e863f185a326c396858f195e4e9c5d98cad049a1974c43458f8b1e0f6c9138c94932b1974c3a463f894a1b24aa68801109a263c5d58b8d0b1e1cb431f8ba8931f1a9caa6880310ee22143e887c9045a0d44145889d049a237c37981df037a1944bb3929d19560a04615498d931a1dd446b8c61094a2e644c78c59132a0c7c1c593b925ca0fc456383db237d26564aa8c19132708ac36489a701760f5c1ed970d158e077ca2c498f97321294a4b89a70fa60f5c971941d18b6132cc0d97cb0b721a2c931498d98ae262e3ba88d69313521452e46f58dea24d202bc65100ad1abe14e97fb2a9a194440188010e724c643f183110d5d261621d8a8e92ff5214530497b92f617bc2f891c292f743c42f590ee92eb45342f790be92df00bc01882b292d75944b2a816e92cf299c4b1c77514dd25767fd817b1e35256687a904d02e642624aacc1905362fa24a9cbeb0536306a4a5c37d06f22a224a1c375156d24fe2b28a60925f0a940eb492d82be07ea3f5c29f271205843f541f7818a030c014807b03ed248e18e87328fd751f43f5491b8422328219ac22f06f60cd2489c433148d2366018802d09a9235ea3988d91542235c497490f9d2a05ec73e48d986be48e446c4907a35e3f84161913a92032c642538adc91b3235ca3988d91621086e10d81f6886310c41d248d991b224041af87590d3e4e1ca4288d728e60ad4a9281db14de486456e81c10e7e184c21083c12942252489493c510e6090c36587808437086c10e8732920351cc58f48e787824e3ca5048d786be1d6ca3988d715f5237695881f691b760d4ab348d791ae51cc1af987091af15dca398add078215d458c88d70e42156c097949b14de481c439887b109220b442396a311162bb45838129164660243298ab7265a4f120f2c2af056207140f248d7a8e604bc55088d72aad2366a398afa91af52b42a493fc9177088c11482e09163105c1d983d0911f089411082688d9f1b3c16e82a503ed21d607a95fc8b6f18541ed888e8253132c2db81292ad519c633a86713001213e562835516392106b35843b2a411f8659680bb16c11f7e30b87148f8b06b4a4393bc8f771ae431a46cf85420b7231fc125257118b61bd94b28c57622446446298cba1cca218c7330e6a23d41d342bb9d86092c89841f58c260b0c15d97350c5907160e283d307aa143a094d481256608740fa83e90db65e4c51e850f309e04a40a78431002e1272272d29b092d0a1639f9876849f0e24a1b957c80b702440b34059b0c21822002c92311ba01640028a51270227dc4bd805b28721cc439a89950ca20c4418f89b306fe18aa02dc6cf0a32) (q (ReplayFast.packedGroup 6 0x2d1c3b6873f07162c9c59a822f0d960a7c4cbd28b28d5263e1299485247229a459d85a10f89211612994850dc62cfc10980092472235c31f86c7108a2cea371c253152e084c12980090eb21a7c91c873f08421b8c46b863f0d8e21146018bdf131e2e0a422c5a10f8a4e843938be28dc7084c1299239132e2a6c1298a930c2608b412987590d3e1a043ad855b098e1c741e086e3108a219c27088910a32161ca38876b0e7e2a2c550829f0a6d265e1298a8c931f184c11585a1240523e62c78a8e842723e4109947104a6002491c9387290a2a3c52e8ad7159e2a9430986af05362ae446b86c70e4e268c2d0944291fb0774aac83290e7123e69c38ad284274e1c569851904a6002491c9387290a263c4d389c10a4e271c5478ad1157223e452e88fd15ae16643928213132d271e9c3863f15a22a9426487250d8e11524e0c25300124e1c4dd49a784a600249c388d7134e163c0b08be8934f1d64340938713821d6a4c7c7590d024e1c3ad89a7131e27062f9876b15b9263e12980090eb21a049c3858f128e2ff43b6838b0ed6161c4c749a784a600249c389a71377163c3ba8bf6934f1d7c004875b0ab64e1c29389a6935b2bec2cc8aee934f2b7456886c7115526960d981da86d70a741a8836a82df4fa40b749978d8e1d9a4c7c25300121d6c2ad93870b1e2fdc5ee8bf328c21dd443588d725be2fa411695dc928f094c0049387290a163c59c490b939e272a483c6cb0d921b145db48e981c20ea246ac0e32775228e25884af01091fd638e872118210fa628a89b30e620fa49d547e78b42337a3f2ca5d14de29845328a590d8e1c9c9d042bb9fae468c89882bb13751d962d085a915c51d8e2cc859d15c11d865888afd152e2994571991b15811abe1a886ae8cb317c42f791e488632b542518ae4859308540a282b9a58a0c62129c3230eb21a0c91c94850e86046415c825305bd0ae6152990b0e65094e205943880131d64341874311d2002408cc32305ca102c39a4019853a094a004c75b270e00242be83713026046400c88e9290a1d6434086890d0e1a0c2ad92390e860ae419583a330b60b2446b83490eca151c46a89ad2dc6241c21889c10eea262432bc4a316cd10c63b2836d0382405c0be90ba86db1dd458942c980120dc408c80190eb21a043b687f5023200241b880190eb21a043b6899706fa269215cc371074e03ac0d5806b08610066a42831f263a10c41138069052d002608c875b00120e8c093400986e2269c3ac86810eda0024554838315f500261b889a70eb615d43ac86810eda1a242ad9239270e002456b83710c262a3c5528add15a60a6c1bb87610eca268c55c886531ae0d22004c00906e2269c3ad8575290a1d64340876d138e006415c88d70eca1f1454b42b994ae263c5464019938e00241b889a70eb615d43ac86810eda1a7c2ad9485003201d4210836d0eca0b2415c989486db2b2c4c78a6e8593131c39f871d0c261d843b1876506d901d65888ac106ee2ab200cc9c706e2269c3ad857511ae1d943e28aad070229fa004d23900122a6c3ad93870eb21a041b8876d134e002403a85750d12156c309871d00322ff45ee8bf50e7a1d843b28377098e2fa41a283490532057c451877d28c100663ad938724720dc4a428019134e0e9c19587590d021db40048075065215d408c86830e86616c1649591052d0b2616486eb207a05f487242c9a5d621cc43082c921d6555475242c9af162a5a03acbdf0706301a004c371074e0c444d3875b0aea1724c098119051223a49c394850eb21a043b6869f0ab6271c4ec829b0cb23eb47dc8e8701a200e40df81c114c21c7c16487e7108e1f9498c8a5d12a20f04975894700ea002432b99568cb30dc44ec829b0e3e184c1d383110cb2242c1e0887914de299439e87610ec61d94263842106db20541b6487990de21e4903490b8e3e184c52e8add15a621bc39e8761098e505a32cc29b06e20e9c18885c9003219641c18b6c8cb300dc0e08909216a3ac4068813f1216195c32c8ca093b32aa452c8aad156e2a940e087653129271e1b889a724722ac43ac868106e21db491c8b1f070208fa4ddc2c314ad269e3ad94710c0251d24c7c35115420ddc545424b8496188c5344979894a2a4248bc32d15f60ddc4dd485780fa215a46ad5912a3e215e041829682330dc43ad83a507520cac08c959110ad04661b883a5065625e408c8917063e0ea447487590d021db434486830eb61d0cc2d88d511ae0d1415889a70aea17dc0b48095131e26b24d3c75906e21a043b688e907520e94195831f122e25e446a88d70d061d0cc2d81190356037c4d689a7131f263c3b289070de245941618fc8934f4e1cb44875a931f1d9479c8193202d23560b588d50fe925e648b8371074a0c7c19583a911d252143ac86810eda1a2434192390eb61d0c1a4985b12f21fd42fb898f1fd2065c83c4979922e0dc41d2831f0eb21a043b6948512f2269c5af49798eb21a0c3a18371074a0c7c195985b122e0ea44749387290a0064340876d0eb6271c3fac7f512f1271e2fb8191031240ac80b82471d39245e1b883a5063e0cac1d494850eb21a043b686830eb61d0c19689c70aea17dcc2d816b122e27641be97a893b342444e9c1971fd9245e196868106e21db418f8379122d27364e686f10dda429a4e6d07f0dd6) (ReplayFast.packedGroup 6 0x2c5436d899484874e34004835f04862b0427c85018eea2b2a27cc5bd14ea628455d424383ca090c35d87570ab64e34004834f053a08b427c85bd0a0218fe5718a7f06f2525c995954c89f307941168243053a1aec3ab855b271a00241a784f90a0316340b097c928c913e63ba8b1089af014410e808484874e340f2800906d20d7c1a78a97151a14f42de8a711522084e145899083cb1404121821300120d7ca428a5b14b21d0414e84d727aa4c7c2938a5d0ca21cd41c88c0f284a29bc1bb872703c9135ea42800906be296c1218a6914ce135c27c8a6489af0024a428a6706be296c3a0824314d2084c9c684d70eea29bc2de97cb2a8e297c36198c28a0352141218a6900120d7c0f78a5b14ce13e4532981b12c513e63ba8a6f0b7a2954c798a5e84875214004835f0486296a031c29b00c5090e9e4855b0d6a084c390800906d20d3ca42874304864e3427c9471063e1464280895f2b2a0ef453284c709c220fca468a548a03146439084c30e26140c18583092b3a0dc431d83bd09c220fc91288af14a913e6121938d2792156c3a18213290a13e432e93e527ce1cc428087de89f31c845328a6b14b2131c395985689af26242c74243a7921ad4319861700120da41af94850486135c2ba977304a6606c4b344d7a90a15f40f78a5884871ad431993c90c2e00241b4835f290a1d0c17382530fbe5dcc9f8857d243e149c121873484a725bcb8b83cd1341090e00493c9290a0cac1c8872f048615f4be789668487236c10986b50c664f24a4287430aea509453782e7053a185c1bb87270d8e090c46587670b0e1124c2d935a8487299453586151345084e0048369290a295a0f2ca692432184c38e83c125d63f4c8dc974b10e50026a42875b0eb21a0412982130aea00240f28b4104865f2c3ba8b4684871d6c10985750012251ca42923914d2094c0f28b3b07821c745a0855b167a135c28d84c511162cd41e3883f0e5a1944329881f16861dd427c8b4683cb521491c800914d2184c3ad82130aea251c3ac86810ab61c7c0f28a61078218fc531824309ae13144458a592b0220fa31fd7cb12c5135e3ad82130aea5214a38831f263a48a4a6096cb0759090e3ad82130aea00244a39485247229a439e874111ae2d645af93d72f9a2d520f2d48500121d6c109857514cd00263ad82130aea00243ac869f0486079426b863f06d62b0a31fc24309ae00243ac869f06d618fa357d4a115f518fe00482130486079426b875b0aea4e1c2c7877503821c7c3ac86810c7e0f04a508acb10f65f2c42398c7157d18fe004821303ca1dd412987590d0231c43b6838b2f962e6cbe68953183631a44c98c6289af135c1299387151d135e0f282430c261d6c109857504a61d6434f855b24724e1c5498a8d15321c741e084a709ae4a343ba8aa114e25f349cf8a9089af2a6426b853d8eea2a8226bd2192f9a12dc8d242e3898a1e2a0f2c8d704261d6c2ba825300124e1c4dd88d70eea18fc46b82430eb6084c2ba825300121d64343868324724e1c54c873d0c26156c38f81c115e62abc1e094a10d8e0a6c393887310f621c48fd882d098a1d9c47d8aff0b0e2b94bb9922303c9090e3ad82130aea48e4589898b0eb6084c2ba923906da094c91c8a9b24722a0c91c8ac5051608ac0048213247255344018b1f0fa25f3414180bb15cd084e12192390a7a084c26b8cef094e0b8c37180090eb21a7c34086af18ee553440187d110ee1b9467c876d07162f2c62186cb0516227441d86f303be50a467a46e5a472090c29e84d70eea33ba357c243247214f426b898b19dd14f617186e309ae090c00487590d3e2c241b5898b1581135e17182430dc6084c12980090eb21a7c3419239270e52143a1853d03de4c7c29392192f065564585871f03821abc5788aad15820f0446b91291f7644d46eb872709ae07d229ec24324722c2c17182430dc6084c004875b0ab6184c38f81c115e22bf4a5084c510e64c6447392250a325534a388ac1155a235c14d872d0e7a225a171c243290a2992121c24311ae168429e82e304261f144bf453d85c6184c3ac824311ae084c004869f0eb6156c29e93c508421b54115828510ce2334c8285388a7b090c2d088d685c7090c31f82132472235c9e28ab10e4e601457a4243a4720b8c56282e30486211410984210dc600243ac86810eb6156c91c954d100a1df429e43e987d21cd229ecb1f0ed6161c29e42e3908a1b8c00487590d3e0dac55e88450dc6070412182130eb21a04c4a85870ed62b2a121c8450426108439f86e304a61d6434f875b0ab648e49c394850dca263c309871f03821b1c55e84c707825284473894910e614643c088fd27d6090c896955505c5263e42286e524722b12372c0090dc65534402877d04261d6434f92390dca2bd42d088908dcb553440187c9045a0d4430997fb26ca1b94142484584261b8c4c78997053a168442249a78eea299a422d485247229a430984210eb21a7c3e286c71089265ea428a5a931f521491c8a6904261d64340898f16be1dac2c387c516ad263ea428a6f290a48e4534821308421d64340876b0b0e1f144c786cb165d263ea42923914d21d6c2ad898f0a7b058429e498f8e7e219caa397f2908b1cfc597822f132d1b8e10982530eb21a7c3409239290a1b8c5348b3f0c2610844228b37131e))) (q (ReplayFast.packedGroup 6 0x2972010c71500ea02cc14c83d500420acc01189fd0ec217e400b8551079d1d86059860d087a161cb568760804314b438a807501660a641ea802129fe59542ab83cf002e183421e85870ec30a2c3f243cf81e2127c2fc8a230ec20f3c56589c315750f3e1e7881f3196200a3f3c0090eae1aec1af831f07221a043b688f3112901d601480748bdb1a0432581b70435120e14c8531081e1924add85ec87d700241c887570d021db434193c9073e0c7c1958329062200641b4835f290a1d0c39886510e2a0a644b7890307d6120c2f6c7e714cd120e3ab86bb00120e7c1c888d687d70064194832b063e00241c8839f0eae4f2439887430d061c541af836912de240c340876d133a0fac333841b11190faea42800906be0da400c832906560c7c1c8839d073e1d5c340876d0e621d0c34193c90e2a25bc48186bb0d0e197cbc9865b0a4a0fac2f685510aae58ac241970f01e1240e340861108364eacbc988a307d61492480cbe9158e255462f8b530ca6242247ec91706ee0a7461b88f98dda2422479c00907221d5c340876d27920c7c188836906be0d3ca42888b11f223cc54648f991ce2acc52c8ab11516194c14e890891cf0ddc14f8b1f14de239c55048f394b62a8c562829b11cf0f0443c42e394d22c7c5588b1b160208b430a82e291af235c47385690f01239e87985ef2395235e00483910eae1a043b6877515f522565528add06ee2ae2446c00907221d5c340876d0d760e7c18f888b111a2a9456e838114ed22362b4993a911700241af8afb03722af2434c123269e05cc0bd8f1890a34dbc4b783ee82a7054c8154845a1163e9c16090788b1f00241b4835f0b1e2fa2416c7270e461c9461d481f95d229e417a8aa68fcf0d3c22289091625195e25386568f8b29d452d981d15891e06004836911f11cde5508a91120629c2380c28b11191bfe07080848b831704c5f85be8dcb062480646e3958605845844625936e1f9c673859b19e512f625e8e8d01b23a1225ec0d501a23eba222caa10eea2a62147ce8f1d7a0b0475a42438eea2bca120c29d2ff60ddc1474019848210dc00c800906d20d7c1a794851526298455e86b3053a08b41218afb06fa1b1caa6836b10062bd49e488db0eea2bdc57986150aea0a1457842438b7a29ec56f8379079e4caca4b4241803200241b4835f069e521412093d5271a1aec5798af10eae2a4c5308abd0ab60a7411681610b1a5194402877d25aa14ec33a84230dfe2b7c40385bd15f5090600c8ace8427109436d849683cb013c028830c83730dec4e24077837208ec03ac027056500660048369042600645478075290a00241b481e50426006425e92190a02090c03b85bd0a7901de1e085690b9212dc2538e3f226601dc1208a910d92630a03bc3c1088a01dc41486ed312d12f603a80190b92084c004836906be521430b86b5279218cc2be977304a6606c29e4243803200241b48a9a803301d42e4821303ca00241a78243045a0a7425e92190a02006425386e5096e1c0431286e316151c060e083c12265189603a81e5048612f400c8775163e1894be7883106e25fda372d219053a08b42de8701241e057c19b9225131a1b92380c5690b9215f439b86e48b170a144334019897a090c14e81e5045a01d42e4821300120d3c2c78ad706e226344309225066e057c2c585bd241e006456e458b959a162c56987752f9e2b72372c775163d18962de8a8326ba2b9a280c00906d252140ee955909f30ca439944bd83ca090c03a85c9042600241b4835f290a1d0c30b86b5279218cc46d855b0afa132cbb982533036257cb8b959500560ef4428920f045a1d0435385c90eea2b744808b2315da18543628894848701d42e4821303ca00241b4835f290a2ae41218ac50c2e1ad49e486330afa5dcc129981b0a01090e0e094a110f620b4b518abb0b7a140203ac00906be01d4561800906d20d7c546852700121cd41cf84f907225094188931f0ca207bc109824303c911262d8844884871c84004836906be0d3ca42874315962b04551873d098e0a6c3938909158a1ad431988db04a62b1c3ef861527e21c2431d87e92fc101d610981e500120d7c1a78743045a090c0f7931f0a4e194439a831106520cac1c8839f181e509427c84bd053a242431280750c1e03fc20d92f130b6014c451935b11b62b5c3728b0a80eb156c14e94250b0e17d42d8822d0f022c4403a8ad315c61a9c2518e310e011e0626386e515ba21a455246e5845a1b8e0b096f28c4b13e4a1293c912965bda27cc57511e512f6004836930d22a5c5458aa1098e21a2121c00906d22a640f286a7045a084c004836906be0d3ca42874312322b5412184cb097a1ad431988db0fbe2c5412986153036257c58c9717005610ccbaa89e3241e0df42c3870115c912f656a829d045a2c4c90c81c1131a0f049128879066e0c440af8733241e556425b84312265090e0048ad50e420da4a42857d16124f242638563162648640e083c111ce44dc28c88fc8427090c9c693d503ca00241af834f16122b0c25e8b190b7a2a041098ae4897b079412193d500121a9c1af8ac3271a2c241b48a990d761d5c2ad834f290a12f4557831f06fa0a74aa6836b10022c4c3148b150c2a1c8c4d144bd845a2a6414e84c70e7e1a9c39096fb0e4e0ddc29b88010c4a12f430a8b1315ca) (q (ReplayFast.packedGroup 6 0x29a432898228a6f1c9426286152ed221c44328873090629942ba93c9316a29a20dcc3bf053a1d049ea82410e42008400c8009069e1a9c11685370ab615d429e86c70b6e2b440dc8ad28b6f00640108241077e1c849ea8741053a1a9c11685370ab615d429e85b715fa131c210891d160618a439a87330bda2c022dbc019004209041df872127aa1d0414e86a7045a14dc2ad85750a7a13142db86ab161a5da4400980a8d57002400c802104820efc39093d50e820a74353822d0a6e156c2ba853d0e4a1b1c1a788068b6f002400c802104820efc39093d50e820a74353822d0a6e156c2ba853d0e4a1314363834f0c520f3c58585a10b6e4e8229ecadd160e618c58884210a7a2c8c31487350e662c7c2f6c5190ca20f1a29ec6150d8a5e1229bc3bf27aa0904004834f279214dc56e8b1f0782481c43e87cb11be08fa29bd3c9077e4f5412080190a6e2c0456881c1301a528229bc6c727921a9c1df829d27aa09043908009069e1314392853728e24c7429783cf15ae248429e8615163619844fe81a90b6e646cbd58ae71192228c35587668b6f0dec11f453d845a1d044538897100221b4142833715ce5e0458543cf853a1d041e745378e4a090426293c9077e0a743a093d50e4214dc5588aa50c260704a2f45378d8e00241a78536877f0064004836906be0d3ca4283bf15421b1c5468a57152a2a2c29bd6fb25be234447043bf80120da4550801900120da454a80090a6e1b1c1df836906be0d3c392853d0aea2a344038a968a7b00241b48a988a6f00241af83690032090436393c90eae1aec98e8a8f0ca22a3454a8a7115360dec975887323f6643a1dfc00906d214f2120c00906d22a4c4bf8009077e00841af834f04820fac43e87cb11be2e6a1f5c98328fd090601083bf15f61a84399865104810efe010801900120d7ca428abd14c22bbc57a8afb0d4e08b49e486290d8e156c57b86150eea2bcc9ea8575159e2bc44d684c9050a1084c8342f58d8e06e63928806816715d49e44021816600240108391063e0c4400c834f290a06e41df92e514b229ac17a8a54877f0efc52c8a630a6629bc1bb859912ce4f543f243bf94de29942ba89a6848713143969434837302cc11686a7037200240108755073a0e4418f832b065200641b4835f069e52141df85b707d6090c54e8aa1088a185436696fb27aa15d44018a8f050a2a5a121c311053e08b43a087210bda090c29b8b0716461314a1692da8a6f1c8414f855b0d8e0ddc3ba87272df6200496f88430fc61fb446882c705ee1d9c0de863b077a14dc58184c509e6138229bc29f045a1a9c3a08615285a14dc2628afd0aea2bfa2f6c29f11f225921f5c6a707d617b454a8b0716020ddc1b545ed8ec2131439685ed0c262c7c4908a9b06ee1dd4c8d8dfb16262b9c37888a31c611d8638e8721153517b614f822d0e821e2c4388aa1131a2c7a2dbc741156e2aac54584c50e4a1c8414e85b707d62ac41e7c613079d16de545829d0e422adc55584c5045a1d04559976910020df419843bf816608b435381b90e8200241ce8391063e0c4400c8369069e1db43b792e50dba161c40f83bf15562a2c5598a73098a16dc390829d0c2a1ca45528897271a25dc55643bf8e820a7c1df8a85047e2a0453e95490c2a1ca428d84c50ad30f6c452884b25050efe14f874105160dcc17a93331bf62a74581983b100106e6059800907220c7c188834f03722bec55492e514f60bd457b41b981660c7c0dc8019063e0efc41686c70ebe02cc010800906d252145498a612a9a1dd496f8af311a215d43b389ad15e10efea428a6100120da4a428019063e00843aa83eb0ebe02cc188834f0d4e0efca42800906d2006418f80210eaa0fac1af82e2816700241af80b315790fae32e899527ce487c36d93da816700241ce8391063e00641b4835f290a02cc3b692e528261b0c36e8ac7151a1c8455f8a5b154629d455d84c50e520a2c14d81e707b63794b2540b380120da41af8a8d0e420fac21b80b300420c7c00c800906be2b2c55f8aa3158a1cf4262829b11b62b1cbb488650eea2b0c2ba8ac10907166444843eb80120d7c1f540b3a90a00241a7835f06d20c4418f80b307d72b2c55c93d507a71dd456140b387822a3452d8aa3053621e2010c00907220c7c188801906d20d7c1a794850eae4f24340869f0d761db401084c30166225444583d315962a3455f8a5b15462b1439e872103820a6c392861310e2253a1e9c8e714b22ac454583c1053a21e21e7c871274d0efe1bb88fd17bd02ce194800906d252149e481dd181e1d5c35d802107a6130c1c886810eda1a7c1cf839d063e0d7c1a782e3077e29a458f8ab1158a2b5c54d822d0eea02cc390878b079e137c6b743bf877e0f0487683cf0bd246ea1e7d1691fa602cc26d91b90e5e1bb48de43bf879e2ae2171ca9314c22af41b58af484872b1454d872105c502cea6a90f31faa44bc8b891bb01ae04fc10583c1077e247c650402180120e443ab86810eda0da4a4293c90d761a0c18f832b062200641af874307d60f54397871500ea02cc01085310906103c20c86490fce1e0401f856904862bea010c009290a1d5c35d835f06d20c7c3a1868307d61c5419493c90e5e0e44340876d0d3e1a1c1cf839d06560c4400c834f0bda1f9c11f802112022b5c1e7ca8f06d6) (ReplayFast.packedGroup 6 0x131422ac72508a91e2e3768ffc8f031bb478e47619e4a41ac0c390028e033fbc836817b1e211bee37d818d02ee062477546fb897205d40b98ef68167004c059817302f23c0a2afce911cee06547504013802602cc2af40139e0e3f9c0ca907480174c3c26e800b00262102366cf531cfa3b6435a8f4c8d7740a48128e951f2a1ad626f843f159d1aae574932d14f113f615184fd0b13006456444fd85461a3415184fd0eee2b0a27ec2a309fa4e0455d44fd94ea0a8415182a509fa4fbc15082a315462b1c2c48299079e513c55f43cf83ce16941ed83ce89fb2a8c2c385af0b662b0455f80bb0e5a049427e83d707b604f4563469f83ce3cfa346c773159518fe3bb8b188bdb0c8c1d345b78ee62ada2c4c2a10b12163e1bc837514e5162615082a315460dfc53a457981ce647a2a1c16110c24894a0691fc8a7b149c994453b8c32553a29bc1610fb514060ab80ed0c710fae264859b0a750f7e1c2837d14e90f3e05d86d7259e5c343f7867d3105005e0268016877f0ebc40688112a260f7a1b6c3af2cbd0dae3468697092d0da6349868b092d0ade09b963a84a703bc20d84ba847754bcabc411589ea03d408a41fd82b214c20dcd37b043a1b3a059c1750af101de03f9832804329ac542949715d100663a1948500120d3c1af8369003200840598733277219440fe8741056e0dc41c5823b00ee185c35a93c90c5206e49c698732f9a094c38a84c30a864fc43b5863b0d8606f4aa38781047e0dac390829d0662200c40087c906da29ac1268a8486db1d0430a942d304a29621b5ca9d152a220c54c423f95222ba453c8aa70e42018a0dcc0772792156c01086290d6a08ec05982b7071600241b881fd0e6a146400c8369069e52143a181b92ede551c11f836b077a0db41df8b0d155a1c0453f43bf898e138441f922523f90db61a787212a922a743808a8a86d7185c31d9595005a06cca6d423f94ae298c52c8a650e4260820dcc077279206e42be4077847602cc15b838b00120e541c9837103fa00843998735277200641b4835f290a01dc03f823f0a6261cc0b54077aa8e194428c834f0cce1b649f7858700ee1d5c34f86bb06da0a741b5833114ba29a4c6e880286db1d8454d8a951516184c262942286d755341b5880116022ac442684c5294908fea0d865100f601fc3308531270261cc11f80c306da0ec64ed8a6286db0a2c1718161058d0b8e31f8a96858f3c2c834817b1fd508ee15b800906e20084399836906be521411d866514c21a9c171423b847602cc15b838b00424ee43998735003200241b4835f290a0b1c03b876a84770adc004837106d20d7ca42875727921a7c17140778e861d5428e92290a6256c493d836d0b7e15f4212869d00ee1c541d883b709aa00b4013823a876310944288667092e5dbc22984d5005a56521b6c5430a8a1c5403b869c858f008405982b7071600240fe87330ca20d3c36c8a7b15524ccc4018885265a2bda15bc02101664ee439a8019290a1db43b786810eae17cc914853100fe0564c5841fd804202cc399865127721cd400c800906d20d7c1a794850e860adc5f58c6916ae2e6cc0e828b18da185c9e486290cca2b1c0fe876d0ede1b742f98c6307e231ac91484a507b60a5c25f917e83fb2b1c5cd8393071654ec60d81fd20310ade004836906be2a3401087330ca200241af834f290a1f14390802101661cd428c93b90e660064004835f290a18a43328ac7056e4f549c692290a620a5c0ac83ab0716185455f8ac315822a8c39485890e7e0a6c2ef42b780120d7c0108629158e02cc39986652792194439a93b9003252140dc857d245214c4be6829702b20eac1b8858f15862aec4418abe84833e747d7817b1dc506e69e486b50c2e008405993b9003200241b4835f290a1d0cc39989904a61c549f888d92b2902ce00c80b3058e0fac16394850166269c16387250482131415b800906be0efc05981b90e420d3c35383cf06d90b1e15b948500120d7c00c8021077e02cc0dc8a6f163e1a9c39a873327720dac298865106e20564a8083b0856f0efca42800906be0da400c8021048202cc0dc829d0e821c841a786b5279218a42ad82b714de2c1c58c8b23045a131428d86150d8a1ca4bb488a50e1221c440088810fd220fc19884e106e20ef431d93bf2b2a06f4ace81b30ca20b1c183864105d22ada15bc01901660adc1f5c77515fd0ade0108629077e5214004835f048202cc0dc829d0e420d3c26283eb263a199415b43eb8e820facbb4877516290fae4008775155e5bec53342b780421cd49dc80b3003214c40a78725048213141df800906be06e414e8721069e138c1b897ab0eea232454088b5162906e61e98aca81670efc120801900120d7c1a794850e8606e45658a5b157e1b1c26282b7158e1854059829905362a8ca38931d0a3214b4328936f0df62aec3e2801900120d7c55f872511ee4f5455c8021279219942ba85f313fa2b04b32859924f20dc49d040b38e4a131439e93d515721c84453887110ca120c4c68ac101662b1215bc00906be06e45658019157e1c9412084c50e7a4f5455c948514b60efc390802106d21d0c30c86290e6a5e0c2808ac507aa184c0e083eb07823eec89182b710e506e69ea8241077e1c840108019290a1d0414e81b914de298c52e84c50e4a14dc53586290e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dca552ca0706dd07a606585c91d563e1c88190fb21ee10ec0f44a5184c25cca522c57d0be617e42fd85b50b5e4d2c5228899147929162be85af269617cc2fc85fb148a0e2ca0d87f2948b1db41d5868b0e5e1fa44e685c5148915f652897cd2ff20e4c52897cd0afa2a92527c6f1149d2a969148a9314a25f34a608019311a15b4a0d8a3d947a2a6e50a910a95271064260486990d22732541c6190c2e65041f14a5194a229ae00c858494d31db425c868f029e62ea528c5bf14a24b449148019018610c425b85c513b228542f496a494c3442c7d78ea90d6a43e252ac6f1058d294e7a886ed1f0929165258a4494a307f420e839f0e65293e375918c949b461437691e8949705d40b986f11df9291e37889d8858f0b1c522ca4502ea05cc7784a459e42061c7ff4a4181c201ca51ec6f120525cbc84040b981723aa2517c56d0fe527be3bb8a8693b34024795818720e121a60b9905e8fe7276443487f3269d0ace0c48f6c80470214b2a866700460acc3ef43e78cc20212189c3e7062627bc8b843e3ab720f8c3768e048fd3443c3f44a2da15a05cc8324a2782fa060477a4a21823a4e8c013915f13e528769fe879c942f402c0c98f2c942b428c0b9905a8bb7176c84d8173209d091e8779009031241c205cc0b9048e42da4edc80713b63c12509d709254d283e84f817f1fe5282eae789fa885711ac015842b2d7928168ad902305da450a4d8c38b136127feb8e836e93f71a0c349846093ef02cc7b48fec93e71a0c3498468925f24bc16f497992f22a62497c92f05c927be13e9144879353fc1e449ed945e0b7a4f4d00f2232062c83b49e5aa1a12624efc99705860afc88d4471a3ce05fc82d420f85ca14442388a9a81b303646508807041d20b6023882c93b705fc7c649d990d23fe2179c6ef05e625da4e7d7090589272e0be8f7093634f4cbdf93cf2ecd06be0d789b092ef25dc0bf81732105271ec9f84648b8b053c2e249c5844e1bfa4e1ca99162e0d4c56145db82ee05f47fe43e787ce0c4a1b4c5db06d127068c38f51032a409a138c6830d2a09c2131c25704c61a722e2c7452cc502c62e280b093771a1ca1049918d025fd245ac8b5132126b63a289a7a9fe601a218c431094e12945664267881e0fc212cc25904cd269635f846683b703c4b2841b18362076a4d0cbf909462ffa4cbd11d22b20b047e348f3a0fe23cc7a8499598921294618496592ca594c3ef45118a223ea47d582bd1f59257e4ca895f1fa20b04895499592be0afc15e8fbe93271a8c35396f8817302e47d7495fa24a3f2c1619190806b00dc01d80351d111c06b3b806512bd033e0678700905b012c416499192063e4409d8faa931f263c0bb81732045263e83e817d1fd5033e06b80ce8e03033c06d80d31d511bbe377817302f2419a377cffd02fe42ba1fcd10d03164022179c6ef12a50bae7b4903c842b1414327420f87f23df2106c20f041a085489e42e985d2464c82382ed22950ba6175903305d24072175c2eb05e6452225cc7010971234647388d102f6060c82e48e791ce3caa4c6c61b2669262e4038f6a9313201c78e495392a605cc0bc905c808b011c022497f9e2605ec7f840b9a186436c83880b9216d10b60c18ee8880f126424a842d07dd036606c84071941044e4038f471dce3c1479d81131ed5254e852817f1fe9225601d80d912a5012602380488df7035c44a44b989721bec78381931fcd21c6438889492ef3fac0bc902a92df05cc0be817f21310a4606b8290916b04fc45a487181b621c24b3d677006206bcb4a43fd87fa45f41fb918287fb100c1fe917692cb26940ed895f8c3a1c524aad05302e642724a9c3ff19410ade1228a68822f0834160811681eb03d421f82b68093012c024901a808b01240228eee841f449c107919e929f014410c80849297252480882c3205d144628882bf058242d24a4c2bf0582404a4a3cf5b02fa3bca48fc4c930ad2476867907f02e6409a47ec8fd20fa064c7f548fd831a061c81146598bba196243cc8fd10f1245e04a81708ff31dd43fc490f8ede1db434084908c5f3b840c18fdc84bf097c3174909a00e436486080f505da081ca914903828204fc09b90008c6f05ec0c08637206124064878ea28dff013437f48fd91fa05d40b98ed091fb3e440c38ed48e031bec380818102fa3ba247cc6eb205923ce0c3902691033d443758f56819f033c06880d91d71033e75180d5219d03264408f2101923a8a065c0cb019e23ca46dc8db1e55033e06a80cf1cf123ce75480c91e55032e06880d9019639fa473d009032a443246dc78d21dd23660c0817b20963a5cb49904691af05ec0bf8f5491a33bf40bf8f82916b051409c8f9681bb013406e8084912f02cc1634895a9b2535c7a847e9a19e1bac86a47e78fd21f9c76845238812148a0f0ceed1e0a078477d488d9e423ffc0ca90d291175cec8ae488181a2032c73e487d8d0a1a5c23341178282045a43cced31f4605ec7c74871819a3caa436ce99049240f2428cf15108305ec7fa40a9848e02a2416c0451df5207e06680d31cf1201e0c1817b20cd1fbe0c1817b1f411fa60bd81811f3507b679880cd03d91f9e0be8ede83db3ed40f6900e884f109c50a47e582b259b23edc6830d26119231bc0451d2e4114827904701120854b3592ff0c6d1f2e10a979c8f8b) (ReplayFast.packedGroup 6 0xcf41d59477049e5c0c953934b2dde5d7caca937303d21f9c31b81a5128e03ec79b41e983d2236a107c0450b5e083c004425f8006328444a83f71c9501160048045245264fc36e85bb041f55f40b54171a81248e2022c00904be48a4b54804500121d1420e85312b6253fc0fe825f0e5e083c3b4887f02e20eb42a7826282e31da43a294ff012210742df817106820edca96871526de0ee424b425f808a1cbc20e80090e8a07f429895b129fe0064107876907120e2c2a6871504be151ca04857b058a5d340b783ad0d7e006a12fc0450e8a107429895b1001253fc0fe820f0712153438a838b0ed25a640b5854f04be5edcb5d852524b1097e00480450e8a107429895b129fe07f410783890716153438a872f00321da412f807702d616ec91493bb0ca2590c44182a52eaa086cbaf96610c9e10c453089030eee17a43dc918523ba0a2c5eb490388622392441c01900120114397841d03fa14c4ad8820f0ed20e241c5874529fe153438a825f00ee0eb40b5854f13fd1ee65bd8b6516d2220c5b7425f84be28d44d2454d8a9a5c5212fc74529fe1ee41d689ad02ce097c1728074841f1d14ad894ff0e5e590cbfc820f074e0eac2a680770e2a0d743dcc36727510ede3a294ff06820e3438a83b709a90b1630b865d29fe245c2df82c52e9a62443dc420fa5ca640427140458012083c1c49371122a083c1c4804500121d14505848da9fe016a107d22932660114a6080092ff21db42a3820f2e62105432d848d30fe0eaa022c00912ca151c48a80452f6e11ac1c486b712052456b4c89650b7626c4004964312aa15344a7891492f31ddc54f494f8e8a1ccc191839707c653fc4a78714922b5a644b285bb13620024b2189550e8a1db4345854d00321ccca7f8715064624549d4496580124ddcbfc494f87124ea248ac299274a10c49e288e50eee2bac5828b21156a0f3e1bf83ce92075d54b0548b181220cf40b3420fa45253aa022d7f90eda151ca8c40098012083c2fc85f311620112183c307124d22c63a28a0b0815113e3978329063e196cb2a802509aa2594b4742e384ae12e2022c009041e0b8c297852d27aa16d4a7285f90bf616bc2e48745116212e41b88769071221042be88790dd6039c4a783970922240c022809332de113c100822710a2225429d48b18a5e14b42fd941b063e0e2ca3a83ab17862952227d5cf089d0b8e004820f0bf217cc23583bd0006171410780090bf217cca8c876d06e214bc9ea846b082a16d42fd842b27b616bc3a2957d07160314420857d072e0e4c24886eb05c664bcacc88b113610b8e3f9847326ce0ef4001879507621ccc9b9863102320b8c44384c9047e2b7a239c47315dd0b8e1718ac089230a2414a8293140e571448288f7122a24acc78890c860f241448a88871221095e1c9857c841f083c20c9229327e1224be681fd2c8200642bf96cf0fe5083e248952d2d320c1ca60820f0afa0e5c25c420fa982002451a849124525a643a2897917860a5c35f826104ae083c1d34a35885250524bcd4c1092254b4b4c83070af91246b4c8307245264cc00494c109221cbc32d84152a521db41cb886889235304b4c8307003248a40048745148a2f0c14b840b0d7e22d424880cb14d216ec21484b9108221e43b4839304aa04644bc8511129605ec0b98f0d1e1203ec51a4a698b7e15fc21289a4948b5304b4c8307003248a40048a690b762912549c41d0e65134690e846b2f6e134420a940094d348a42df8a4f0afe1b74212841d2d7610acbe34a4f8afe293a458c65d27b622c42928a088cd31c643344a4fad9e291a4efc9df1f8a0af47db4a3d8e221c3c50442f185e234f240fc0d7103d28d62f881a494531afc13748718d02614a37dc6fb10e1276619182dc908327645148175108128a678a81731df926c64d892e4942b3bf47ae82ed1e8123ce1598ff51e2a064c84942b391e60acc77e48f3831a061c823420d841a23ca4aac31f0716138a183d635283600b4083831f07160c1a29dcf3120ee061c807448f946a14c2246c3a9074e039c514420d8dda061c82f40098a7600242f9875b001216bc9a585f30bf216d4569853b041a0e2ca0d87f3258228f2106c52f0a5a51d41d4941b149d002629d820d00121612106d22915262b4c10685bb086212341c580c3283623943f985e913b112362dd80c314d1083e3b4869c841b14ec3ad922915265a6456987450b7e5fe49a586dd15ea0e5cc468bc3052e506c2058a2f116a123424780bf24f6095401580290d725d7c9379527041e01241068a150be21bac44a895495eb1d145418ae7aa7628f2569c5fb298105261d6872f029221a2472cae515022abc4728afe949f0e9c52784b8959f57cc5039732959b3d4c8148187210105262e294cf029121a63f489cd02e621a447cc6f111f121a63f4891d0dda21a2562d2c109712ac6376905e860f644c1834a55809e506cb188a07291e55441b74a45818615f24c7ca452215176e4c786ed0bb5293e11286fe949b0e745e14a4b9c121bb473742d785ae1cca21ec6f1087924d6264872d1269291e5278a4c948b1bc4868497f9c121bc472d453b803214ea428d06f12fe05d40b98ef88afb0b1c52a8a471496214229dc57d0a5e14b42f985fb0b6a16bc522874526964b043f9804f2c6a506cb188107291e1f7c55289230a76)) (q (ReplayFast.packedGroup 6 0x4e94a7f9755018e059cbaf801f03da17242978045098603c404282011e460ae408940458b92031c45a82b501923c8c10883190fee1ec40d280f521bd008e004876b0d161dbc2e2839500321a3c96680230292155426182e30792030c378895307f264a2011c5850089001600492cd01b21dbc9608397072600643b580050092008c20a80070d1e1a4434093ef04ce03e4ad48453025a284cba980cb2b265b3431a412dab161fcc00980b308e61e544fb8a0f07b61d4457540f980124b3406c876f25820e5c1c9838900321dac002804900461054003868f0d224fbc13383712a32156c07c852f0ae605ac4208f2310f2004c059849113ee283c37582bf0caa0ec4546889f153d03e6c999699245215fc14b9593019600ac018975513c5036600492cd0ed600140248415000e03641d6815b0a621cbc348868104de1dbc1c480230e8a03e425a80f10fd24e9417940f9882a056c2988329089e5954b2881672b15036600492cd0ed600140248023000e1dbc1c8838900321dac3488681259a0dbc13680cb005600c4baa96e7018a15ea065d4f10e650126347868110e211942ff804881930c5c44640c7903e0322024d229327d008e3a2814f025a00bc0848107041d001e3478681000e48a43f289c6800f18043029518800b00249f792cd04ce1dbc1b88745009258f400296e3105a008c261839b00320e241c58393072e001c0638f23116a032c2c285c901b240dc0d287af0f36081c12082bf2bfa21d41648a7101f22a72103c1a50f5e1e6c3d880350f960a443f7862f1dae081c44a4291857e57f443a89a114e203e654580f905f5036679196d32e863ecc47382bf151e10ec48440c7882a4fc44c6975e804700243b78049000a5b8cb1e92cd07360e241c58397139e5d7c39982530c1a10c44728a610bd211c2002c0090ede0124b1e93ef259a099c3b587450abe0e241c593a5018e130c2df85c90a5a14bc00280f100321a2c2c185490226008c19494ff13ad008e18b80f1019e20b400c86910d0222d41d68f2306de084411e826d26f6008c8aa80d9052209dc52940238446008a2dfca6b018d130e2ff84b6818f00243b780492c7a4fbc966826707160e242af876b0d1e1a44340875f018d0c5e46b9739205503d6ba18fb301ea3ca421f84df191a16946414113911a1bc447340f5a1fa441407a900c818f273cbaf93a50032057c1b8816b0aa2134c26181670052007c04381130ca21cbc45a83ad06de08f4136822303da17244fe80c71e460c5c86f81a50f5e4bfc0518ecd03063a0218bc5bf034a1ebc3d887b525fe1fdc45480a3120208441488319062e1de439d874d00c62b1c57b81fb15b116feba18fb30d6a63e20f6c4b708622342089c21b0e660c4419483912cee07b444586ed100e044c4e8898a83db495c44690c70dda07b487f911709be3ed22afc0090ede0124b1e876b0d161a4434092cd0e8a0564b2696b70abe107439781fd29fe18041c483950352273c0b3826f142200a4b8b990b0c6e257c2df890b14ad16fe35d85bf0d9918de21e86f1076e2a3a2dfc195230d157e004876f07321cca25dc6eb0de2463c81681951ead05262c1934b0c1a4e2c3f9408ba696291a024c0090ed61a3c340876f0b7e14b429784bb0c0217fc02487590b06156426993f1025a05241cb808a84af004c42086eb0ddd022e96692c110f2004c059884110a23c8c4fb855f057e2612024c0190b7e12ec2ff860100124fbc002852f0a5a1dac34786910d024b34133876f0b06156426993f1025a0e241c5839307220dbc13688b5047a4dec12b80490792030c3788953325243dc754808b218512ee2df852f0a5a00243b5868b0d1e1a04966876f0e8a15543ab934b097618dc004876b0d021d5c3478555269616fc297868b0d224b343b793ef0e8a5934a5c838b073654c41378a470ca20ec456686f110da428c0c591e68c6f00243b586810eae1a3c2aa934b0b7e14bc296868b259a1dbc3a286370977183425d80e3071654c43f9463780120e543b745bf80121dac345868f0d024b3491486370eb216142aa85be8c6f29ac022c0090ed61a2c3478681259a1dbc2aa87570b8a01122dfc5c52982030c517457b8166004c44b86ed1311153637883c992ee5d1a1dcd5d9010901162b684b7072a0e4c4c7843108e10026022965700110ede4ef8996858b0d741d442639d3205ec73f41e19562409a07dc431238a1e347c04045801201142d7816b001203ec04880450be617e42d7874503c2282cb9141e98dd61bc48b341e183c21cbc0f441e1801201142d785f90be603ec0f0809114161d14b91420f8fbe582a0f0c0450b5e03ec00481e10e8a502c048970f02d25894a7f41e9801201142d785f90be603ec0f0875b29d64d2c0738a4683c302443a2833b2a0a05a43b6810d0d161c5207dc045001216bc0b580450a5a17cc2fc85af00121d14b8192a7269a03ec2358a0b08560f24b0540fb81f61cbc02280090b5e17ec2f9820f0b6a4a9cb30875b274a17e4b21851926965d7c1c480cb0b921db40f486810d221f9c90f8345027e0b440d287af0f664bfc46c89cb03c1083e00485af0e8a0cec19e876d0d16527207dc0450b5e00240b58045041e1da42fd83a70012590c02285b5041e1b6413393a50bf617e406585f30d021d5ca8c8769116a14b42d785c90a32) (q (ReplayFast.packedGroup 6 0x15ec18b802302e605fc0bd87810532038c148848b098236bc22b927a80470c5c01181750dda0b5a18bc2c7052225da16bc04505223c120f0c2d72989070e47c81e080eb151c27f8460804b009400181c3077a01d44fd897f0ada5f7410942b981ca5b72148c489053100fe35b9750804b15ac01285070ede0aca012c56b0b2a1cbc1d5801900ea14ac29484630356039406f80250522132cbe78317077600fc152c2b90eea1ddc658403f807e10f482d81931f010a4603a80190ad6165439783ab08c614ac0d580df054a00940b58461067a13fc3b78291040e083cbea4025959a1bc4012459580ea291c2b5801908c6293c1d587e90e8e132c18f832305fa1c542ed833d29fe4ea22bdc7e9139a21a40bc8507048115ae1ca801900ea0acc3a297dd07125b3c0b58ae68abf0ab4184454d8a9a2b942cf8b088a9b16342c98ae28a6f14dc58c85a1161114de2c6859516211396a9795390255006e1c9801a86e70dcc47744d1a06e5b4a054c0d3015102ce0af80b286d30ddc29b427386d209ca266c5b52ec912ee2939770842f24ec524412d8cca04b20d7c217035d124626d985880871064021446986fe5c321fcc6d70cfd0c5e3a384d108560fe203ac52900ea11a425b951b062d01d603a84698b7a0aca22fd04b212e062c8e743b99e963bc40c48f0a86730cec1d542e38672531203ac529096e546c171845f077210a4234807487b312443ba83d888d31d1cb8e926080eb1d1c265921d24c253fc0b38469063e0c8c03a4469899648743a394ff02ce5abc00c96b108520eac399846906de0b641c744919a1a3152234c6bf04a253c42344471a1922074778817d1e41117e1718299003214ac159874508e21dbc1c5838930b6117a246c17f03063c02238c01909fe141cb6787f308c3099c0b5445fad9e05ac3f9445b8b8639b4cb38dc688b336dc6a381831c1d0bf6295988105fa616a227c17903063c62209c71529fe22c21fcd4ff04ce059a1ddd1012ebe099cb57426384c62efc5e0856117790ee69099583096d0ce61b3832e85930b245e8877317a50a961528e5c86331d0c2054317ab9e27ca183c6650e650b263ba82c885e7582cad284cd0a2d0bae3e08a031472159451242e3883203b425f42c98eee2f6a15ccca70ee632a2159c01904250a963788e0a8533038cc9f4291892a4cdc139c6930d161262137c40f07d9099e3a4945684c7098c2ae856b1799098e5e4856517a1095ebbf93690aa909363fc87bd147509068c789bd23d5084e106820f8eee4282106cb190ee62c5a103d18b0de2479a0f6ccbd0ec62b8c2d18afc83bb186c30c86930d16624a0d9d65d32463272078c0f10771031e10980c681f3087c07c41a5843e5674b238966829304fc7e6412d839e1eea089c037268d03e649781dc81eb48840498348818f1094a8c84e508d502e605c8a2d02f205fc7fc40b9a0e6402c0c5911480933a7c749818b1d5900260de824c800f0c8c1d64005800a00243b5868b0e8a102a002c0050012031a002c00927de001405c811308b203d422f952d08b6001c3b78393072e0e2445a8f23025a095c02496e500b6097407986eb11ce0904175895f01f257f2096c0e7083a089c9b9829704ba18ea089c0f5000a044c297852d159d044e004876b0d02001405c80f514a21d642c240f98f3e1fec4cd40f580124b34002876b0d161dbc3a280b901f203d404894ff00b605a41a085490e2903e622c84c281eb0024966800529ca001c2be40b980121dac347868127de4b34133800529ca1dbc0038757071202e42aa87f30166004c06c84730f2a0f6c50740b9812205acb608166800f001c00480b8804b0acc851400781f200243b5868f0d221a0400292cd01ea1dbc1ca80e502b206ac300852d08c2001c01296d5241265b401586652c150096a788223004a09ca003c00500121d1496680f50ed61dbc1c4868b091a54b400340f980121dac00292cd01ea1dbc1ca80190d1e03940ac95f329d652f40d589fd2daa18041118555011503d620c86052a35036656f8aeb0aca2b8a067c6f1231e22040ca902c8197065452940c7b13e506a05cc39b0edd027e88c8f3108ea441a043c0c90dda01264ed975c808b1bbc4f440238f163faa010cf8520be061c8534007939a12ec1068a52800b001419180090ed61a0400280070eb252543b7868f0d224b349f7826706e20b7c17287330e2606cc15382230ca2107433381d30c6201241dd899300460eb41448077138a0a5c0348033013e057c14c890709fa551c19c88030fa2221443b8021008a1bcc8f884a315a1008e00492cd0ed60014399800705ca4fbc20e82230ca20b7c389868f03fa18040d48551060e27f2003c0090ede1dac34580050b8a0ad49f792cd0e8a008c003804901b20c8c1278393116a032c1708713010e17249c1816b01724e2c06380c91e46004c10882b8817305ac17082a503fe033c48e89530171033e0b5854c810f1d14004876b0d160014966876f0b8a008c02480d927de0c8c06582e1054a07fc1538713000e22d41c9824f003210dc15a9229327e104c06180cf00ba059c04380f501923c8c473826313aa272207ac6f10191036618e931701970b4c1d980ca808b1aac553402380121dbc1c98005056a00243b5868b27de4b34133876f0e8a0c8c12783950e66171420e88b50046) (ReplayFast.packedGroup 6 0xa46592885514dd0a3614685d70b9643ca146d1cb0ba243c212cc7190e2e1c6c6014251863e1ce2126c35506ae2a32118c37d070a2e8a100d0f5239a178c8e741b785420c7492e9466836306dcc9d416d82da06c204fc327013d06c60d885d50bba44420f0c2310065076e2f485e121e106de2f285e90bc244220b6c5cf02d906c68f685ef222905c62118863309905b62f085e92225043e7eb9195058244c207dcf2f0326403206bcbdb26063202068c38b25ca138cca1830c819f000c21f84391a5902f68329797215902a6054817d02f63dc2054d04b03023c02053c00308060fdc72940a59f1605d4856409f864a021204dd20d0c5901d657d8a6f15422b743db8b1e804313b458f40018002293400c8020805301345204021805200041c98021014a084a010c00101360e4c1d0802100ea141c10985852f9e15b407d409b80020e4c1ce809f013502963a2890e813f49e4061409b80020e4c1d080210136141c109876d09721a3c340987f2cfa119a04dc001072601d63b7821280e701cc3bb8775199901ce6648773198d009686f848d20ca05ec7c5402180021064a8f802500420d7c9c6816a804b009400084192a3e4e6c010c021000100a62de8212804b006400084192b52483c2bf4021883256a42de80ef049a14ac039400d831e3c9a000c019004a000400683e30136008420c870f0a561ccc2c2967d0652145c05387d880434c74b17400d804a00043458019001a59f400ac76b0425003601280190b0a009400095cf00321074ad8994b2b7a021400682e30afe1f6c9079514801b009400095cf0032652cb6e80d700ce1c3c388810f001a1f6c00a82f0801b1074ade870b2a3a0a4451e4001804a00340008159013e01d4067872f00320e542c2857f0ede1d1c26584292ee653fc13396e12dba50440109755005202a4052836f262e616c4c3864707b20b24174837f0de22812054c6bf04a253c4a0c409f8032026e01280a90b09011647e83b880471a1434b8464801b00345358024801b0004397852b083a009404f802308ae02f4333804500ea05b4010809b0c8a0032022c025008a000420e852b0046027c05e866702e2005c01284b90026141405487430aee498406885c282e34acc25684d6817b0094000802308ae1cbc295951502e201d40b6802101361214006c0bd003200320b8c0250046545490780dd803215fa068c6d92a4e06dc181813c802702cc009895d02fe10b2011c0010a561074068802301b903460128001019e088c068850301ba0084b17846104ce094498b938d06dd037606880d78a0e140c01a802481a3034406b952d0af9035e048802081a3009404f80d100ea0084179809d2a5211943b58755042503460128019015302a42bf40cf88160c6497940cb884a4da204fc0010e5e14ac012809f008a05b405ec4e50755027e35b80010cca009405e84530c76027c03a816d004200ac014809b2d9200342bb817102d60d8ca4d81d4813f0064000841d004a02f4332852b0d6e114c31d844d0cba15fc05380670e8e621404f86df04b102f600c80bc804700840488022817b0004332852b083a00942bf8747099602f406e84130af902f601180a9b10a084a053c5bd095a0934042409f89fe02942bf85c30e86027c92440a58e8e5dcc04fc2d327c5019ec13857e808b141c281803580320172011c021012a076a010c16d29fe05a40b3833d2ee5003628b84cb0afd000629580012dc2000400680210a0e09040118881072a06648ba86eb22d9008e37686f114a606641ca91c88043070c0128001001a008c010888100ea061c4e64021804a000400680230dda1bc403a80208047070c120802313821bac06740238de2032a006c52b001900062958529004a13ac01185030a0e14240008a6b03c21fa4a8e843708ae1134229921f24ae00d40228ea321aa434c86690cb1e4211d41df878f2d21011616b86ed220e43fc798809f0f7e206c40692ff0f2e029c14580bc806b1fa414c8017091611b401a8db721aa43348658481075e1efc40d880f2f4a42c41698259036100d6100844105ae034c3768fb5220e43fc3df80671036050497f90e10152088485e4001804a29ac2948025058e5474011850703c2156c21b845708a6035c00084590089000628483fd0a56005c100829908da122c07185070a120a34027852909d600d400080d11a4649ea01ac13f028a196c7e24001809600d4000878500ce4bfc0528eb6851b380c8c08183062e3d3a06bc035243e142428385030a5614a41a784eb01ae1bb4374833f05fa0eec21e83f7075e1224260853b051a081410596230f1e1e4c406881111520f841e183c50e3a189c4398817109222f445987530ef2164c89f91571ce60b4c938453b89120fdc02580d70f121e1c3d9878f0f4a5a442c98f8c8983035c3df806710360a3497f962289133b3c0c18e82887b476c0c18f7887770a6400b848b08da080403383ba85fb04fc0a28d8305fa3f3a1ddc0e31c9249ea19fce5523c2060c18b8f7c80cf012c03343178532038c245927a858f008c2bd816d008b0bf43994023804a008c02282c70fd101160118025008a0b1e5358075010e05b422b82990916120419f89a6808b008c01281c302fe01d4120402380461fa402286ed058e0a441e44045808a0a4429d42d78dda3aba011c0250a52)))) (q (q (ReplayFast.packedGroup 6 0xc01d868b0d261c3c2e485f30bfe14740ee855904be07b46e440f1801603c42ff80fe81e3078c39981e3178603fc00581e30d162f3cca595bd2b62036c130820b040a107430c861b0b92149c2f9851d31220774286814103da15cc2ba856b29d603c2130c6170c32170a102c2ff040a078c38882e10032000c1de86930d060eec1308c3287771a54388836f07260d3217fc205044e002c20e8003077a1a4c387852f0be633f42ac8556840b078c10580db040a03fe07f800a840b078c5e7800b0d161a4c38786190c36172429385f30a3a62442ac81dd0a1a07b40a0c0030076372470e8d7f0282097a0f1c00b03c617fc07f42038eda084a0f1c00b0e5e15da07fc4e90565002e005873481e709c400186170b29002e2be82030016000c1de80f313f6179c10240f38016078c00c80f32cfa174a079c323003203fc48c82052cfa15fc1dd856b05fe270c07940ff87222bccb3e80fe81e703cc30e41e380161a2c34a871103c60e7418f83970696571c3b6899d0bc9081600186172fc62bca06dc08f1b82036c6da41e3ab8e002c00183bd15e6078c3788e591af257c46d5400b8e6a002c101c6170c3265dc39840d7924224341e088fe80171cd42be800a812309c400183bd0d261a0c23286171a4e374c56b8a8f03822972005c7310b92024434185e10eb21844307800b080212f400183bd0d26119431a803b0c32186c2c185ab0a8e59e43d1825f0af610040018be70c5e080c6ee8d652be2368a048c7310af6081404886830bc21d6400183bd0d161c4429d96e5063e0e5c3b693ff025e035c3b995eb15f118760018e29261e35b2102c5e10b921a2c34a87110696081418f83970eda179406bc6830eb2035c0974205840a15eea1c95da840b08a434195b1329627843d185e10802172434a826b17ce08142bd8c9d0df515ee31a800300761e24650885b1b86187466b4205800608145bf8e06841715eccb2820b1ba1002e20080031b8637040058d628803000c1ff84011cb118d66bd961c897b000c04784bd1b863704005c00b1a3518be0018d1f1be637c40058d668bc31cd41ce85e08c3b000c1de8c16846304bc3b982308bcb000c71a8d712be2369a2f0c68b0e6a0e4418f876d058e176a06bc77301ae2b222edce330de237f22ebc003077a185c30c8dc51b7637645f887511a15173e60787328b970c8ca6245c5aa5a09ca2e1c223328116fe11182dc8b2b36c46dd8d1b0496372a2bec3232b81157e23285568a1f1cd4398870f0abe143a2bdd9651bed15de1ce83e281e317fc30086950e22185c34186193296199c9cc88bb01e20dba2b5c6930c3a186c0b28a2a8abf4f1ccba45578032160a29dc69532964822102c20b040a373228fc399068904ee28f8db90276361a28fc139028a3632285d54f0a16499228ac37f06f23072187c99104d226ec3ea81d882d30c3c184409d813a153c0b445059eb2435a27fd5a705a113de7f6817b1e1d0ee61dc85eb11e513a60008004808b011437888f2892f26444dd849683d307a48d886ed22c512b628a8053136613a2235c46b095913d691594c529b9138e9a289e10e71052627181450291138e86e81411f6111ae13a84e2836711acb9881b3255113ceb6a89e489df0f9c32544e58a5614a404243e78cbe0f9a260c4c128ed138e13c8f3c89830b44b8341d58446075225fd1b309ea410a256d1411e911266af3811f09a64872246c9c509310f2e33183ca891713bc27b903e89131cb43e34485ad9a1ce223ad4692a7e1464be0446d85420b8206bd2fb01ad07c633081f12c89119e1b38a07000d118642c852084db09b41b7445fa35646a4279903a88b351a42059494885b197421693e688af50e49e880070a5e281a004c7c90011114e1d38aa50755113627984ef20a906be0d782e08883232c46497d913450c3eb94830e887f1c7402f443d853a266202bc0572dd910b69ed95a680bb01742a944178e5a0a7c45344138e92287204dc37b013622ba11bc6db21cd06ee11b82af037509f613c827d228d0ff68e386f122e50f86835818b20050b8e1718958878b0c6483681971fcd07960f2855e878717c47bf43bfb2566112180c08906010eee00183bd0fb5091e50c8556844308840ea4081810201e425f417d82fa091a1dcc3b9077641240c38f6e877706240c68efe864b0c941dd43af875e0e840c48f0281ef461c85291af1d923f8407b9198864b196419243bb8cb2444c2ec9108862f0c5c85543b99e2e42540c98ff6875f06341d04317a3123b2c7f191b3233603de07b87910d8100fe1e8803f27e10b8e18b82e287433dcc84c818720990d8e85690650312117a1afd3bb09290cfe20b84d6867b53f4015851e864f0c9c0bb991c864f42640c08f1a862f0c5c4b78ffb030a3fba192c5eb0baa443218cc18b03224012182c107060a04ca0bec17d02ee05cc823417da12605f47fa431782ee05cc826417582ea05cc77a430d8fde3b92181cf73209a05ec87a40a98152285cbe242fd8cae2d8a179cb172d7e299a063d6bb018d0bc658b8a9906ae299a03fc07f29310ba617882e906ae4c32178cc0d17da0d545a042e996ea0d4463d407580ea2c92171c6e520e90b5e1bd92d885a72b2454f835114d90b263ad8212851b0e0c1be8aa284030a3410042c78b1e29d41c2837f156d0a6635186a714d9) (ReplayFast.packedGroup 6 0x3cba006c10b022a0034836411582f2060c788410b864e43d2081c1310971036e06d860e81ff16a42d38ae081e7000c2a4826681b7160c2e485870b5e16ac2d680db01e250e40798aed15ba2bec55084a316663f448d284dd235903ce363877315b62be45648aeb160a2a7c25184c50e4a1c849e18e3b1cae13746bb40f18b06151c2c3855b294e4f1449e82c701e22c945768b0715ba2bec55b86a30946107c05d84c50e5a049423c8833106220e442688270f5a1dfc27d84470342067ca4b8147038d03c63b98adb15d62c14251841f01761c9441b40e992862b2a06dc7350b06151c3a3839101b203a43b98aed01b62b72074cadb15d6036e251817c81b3000c0a640d7895606ca067c15f075d02c612388b8815f149432440a782f20c62048c29f30c9023e29489b280e71cb42ef40518546072a026c71f03e9012e339867080771c641da401f8e52190a008c10b02dd003e2d2824280170fec08a40038022002c00186050075000e0258003077a27ec007804d002209cc034801f0d2601440588919120a23fc25080cf1cb5014e1aa83dc8097002c00886010077003c035806903550046007820900a6013c0058003077a244408180110bee17f44fd80ae8023003c03580690356002a007c00f00164cc439a800b001e03b400884190cb500460058157001e03b431c8730801f003c0258051002200ec00540518a4e0142025c00f00161804008803b82b21cccca581aa8023002c1d18144801f1cd4008800f0d061d7401d800b08c60e8c4bf403b80160e8c00183bd002227ec0058607001e1a0c3ae897f269616bc40583990462176a008c00b07460044005800f0d061d6434583990405004600585f70d26002c3989975278e1a2c249876b0a1e003c34a87110c2e1a0c30c832307320c7caf183452aee09aca5c82c702061cdc5808b03157e26a4531400f801600ec0ac800100221814007401180960044399404b80760004ca5804b001605640d580518d061d5c00183bd13f6002c34585fb0ed6077406c404b8016010630096dc80771cd4008c39f0017036c5e1800b0b960c8c025868300161d6406d82250e5e056c00183bd0d26583c074803b2b1e27ec521841917ce010c3d180a700824c8c2eb8011123201442f48e6e807703a406d960f00961a0c00587590e5e056c01d9733015e010c04880ff0ea2033c56d403b81d2036cb07804b0d06002c3ac82250e5e056c13880e714861e8c053807308322f9c02093230bae547c008c0d70022000c01d85c9194101ce00580db044a056c025960f04e2039c52180e90d061d64397871117ce0c7c1cb94772646175c039808f02b6290c3d1800300761724296825f0082035a074c0f101d2036c1128003077a1a4c341958f052d03a6078868b0d06012c06d87590e220e5ca3b876d0426000c1de869301b61a0cac782250016056c296857312d603a2078c04b0d06002c3ac813f0236036cb07804b0d06002c3ac872f17ce4c8c2bc80f30b0a023c18f800b0e5e000c1de95f90076186430d85c90a4e62443d1825f01e204e4a0d8d608237036c005811b083217fca8f411b8016036c1cb831f0096583c13880e7296e1c4434189dd01d201ce2e2868b0eda1a0c3ac811b133a0a9403984a31c65046e3ba812e81d3002c06d822502b614b42f980290082004a06dc04b075a0c8c005815b01b6000c1de813b13f627cc074804b0d061a5438595e304d62884025800b0e5e04ecaf181410d06036c00183bd13f627cc07484190eba046ca8d992d24260bac32d411b80161cbc09d8be72b92012c341875d0c32186c2e4852731221e8c05385d701e2046a09dc04b075a002c09d85ff02b61064298804b0d061d64345857f2f96084a0a2c72f07c5050634a868304d6000c1de86171c5638247378ddf328e0ada07fc0030c2e39bc6ef824b1a61036e02586830eb2002c09d841901b61ccc0a08145096e64b490980fe828b050400580db0d0604ec02587590d261c3c2fc855101fd0506005813b0d06012c3ac813f8bfe161209dc3e301b7012cb6d800a81b31a4c3878551269607b4735404b949a012a06bc13f02723582057c0030c2e035a028c6170c32014449387dd1241012e00580d90832012c00080af091d03661f180af8096002c000841d2b6214c2025c00b01b61a2c2fc876b015e1a0c3ab804b2cae4b4430c861b0002624406c8dc51cd605e46d640db81b6173c02540db81b602bc00183bd13f6002c025965725a2172430c861b00026244341872f07ea1d5c10593b70a1a4d2c001803b1b8a386c0a2825e81e3000c01d80f0823735a43768d8081e3023c09f8ca08097002c2e480af0c32186c0009891000600ec34586930e1e1a0c3ab80f10bf215443b5811b0e5e03646e28e1b1c9e38240a4808f00960fdc48d40d98c324d2c3ca8473095607b499e80d882371a4c3878551000603fc25581ed1cd639c46bf84df2b7d03fe9a58a4a81e302bc34187570016000c1de86950e2227ec1f18a830e5e652c11188bb075603c419d94eb04d903c600183bd13f64b449a5897e815f002c00080f102aa303cb2b811b004e03fc05781410016000c1de86930e1e1a0c2f985ff0ab2157a000c527000103fe078800b298a0b6c607820b02aa582409d80112cae186430d98912b9603fc0a0ca930a6103fe30c861b3122)) (q (ReplayFast.packedGroup 6 0x156c1c782c7023e09cc1a785ec84e71d2c139811f8ee6047a139c77316ed042e130953e814f0b8c08580a684a750ccabb82de81b71c9c36a80da83c7197435c93de82d34bc42068cc326424d6a09ec0bb0fa220d4a0e86f10505018e2cd859f1965015e14d805700c500f60b08719053a0d4c3a9803d116e19f4bf741118ca6018a06dc3812741032639681e2816b12141d64099813205a203dc07b043e633a017c019005d02be117946b0e0a0a1204ec40d016900be064809d00fe17d406d85f5313e4fbc3a293810ede02bcbf28583096a12cc32d802f2689036e9c082d6805f0fb409e802f2d390326129816b0ae601fcb6f85f5013a2354c4f938128721dbc3b5986101b64c0408880c9132213440a3989d150d094e03f809d0bea4ada0e3c45f091612fa06dc253038d02be4da957702620c1439c87df2b5d027605780db00fe156c587857315b609cc5758b2515f2127ca38841f0b521b4c55a943f119a232c4158835109a260423b8b1d07ae12ec9f3809d16090b86baa819e85b7287c96542d986b6117216bd38b00250ade5838ab715da208c59142a595c22b7c55392311575047e5838afb156e48c456540af81b6047c057858300fe17d4a3897a7054a61843a38224854b5e9c26598af0183041498093b3273902be06d811f01b601fc2fa80af0ee651c45838afb098a1c6456e86a30e762adc396812504e62bb4c3085a5083e04c48318d9b28722a84060829b1f42229c414849084e712bc2588272852f038c9cc427f86720eb206dc07f01b612d425982738cb61cd2001c0030a1509c600197ba84db000c209426b80061162133c0032a9d098600196628477000c11d41198006046212fc0030f3909560018254849b000c924424b800625a2123c00305b1090e001840a847f000c930423180065dca112c00330b5082e00193fc8413000c2404205800653fa0fbc0032c9d07d600195368397000ca9741b5800654ea0d9c00324f50686001925482d3000c34e414180061c5209ed39d2671036e299858280ff036c2b9807f161e2bc408f8b0f0ab6183c2d98afd027a2b040a09899155905061ba923106a650e454b413d8c1e16cc57e85b515c60e240b492e5155a2c349e2800f251e208a08fc573015f1dcc588407f81b615cc0a0807f15f2156c30785b515d65e3c432886b109a4b7c0578ac902c22b24a1c9899153e2a1c2c7822f272502be30785b3160a16d4575838902d24b9455a809d801e2c8203fc14101b601fc0a0860f0b6616d42c380db0ae650e4c4c809d0e32068499f886b25be000c38c81a102d61d142ad81b331560f5c0fa81cb0db204f4057864f006200b40da81f70266047c26a8451141107d655f8a950b1e51ea0e5c3db158e608455941b394ea29f4c108a7283432aec5709821154d027656f8aef15522af453d8161039501fe30785b30b6a15cc1c4807f07124b942ad957d278a1b0c0d98003098e1a8cabe86c30d024f141c492e5137e50e42c387450e7e0684211933f017625cc4339375069e1baca5183a9074e4e94a7f8731044e0cac04e92c7052a07d494f83b083eb18546a6837f156506865538ae9047e0dfc0f381a083672b7c57786550176165a0a0c0db0ae6156c0d981f5164a2be41048ac9040a050458242098daa2a1a102c60f0b0e50e429e8a9f15d60a749b0975710d64b7c16b8a8682832b24bab814083eb06cc307877303ba156c35181f5160e50e42d88b7712fa2bb20fac6a315961c640b0982107d62adc3be946911822ddc3a941b383ea2c942ad81b30d8e2be4263860f0b0e1cfc91a872711924abc29c94390cf2622454f420394de50bc55041f5a8e2036c0ee85730ab6183c2c393c503ea50e42d885b7278a1b2c16386a3098e1c6439f877315422bb414d979112fa62ac05d886710ca0d3c14883d726ea4c643e8942d2a4a0efc11986eb0de22c8ca5f828304fe4f9c3268815163e538432f82ef0c4e539405682c30cb63b6a0fac60f0b0e171ca1c85b7098e1c643a4873f0ee62c1c550872d053619a414886bf0466494c59181e38c2a514c4cf41dd8ee62bea0e5c0bb045e26aa0d0c6eb229505a61c6807fae320aa41c6993d291e4b9490b816900fe07e20b7d491291e0e3415486d92e06485cb9499630e710526c8b94611969027604e853f08c90456220923481b705bc06d40f1883e23ec2518825105e11e206dc583022a156c06d858301e2052430785ad28e20ef4363877315b62c1455a8aeb034223820a4d66f02925dc4583414995f651c40a441c7872e1ce2078c0db0c1e59bc2c184bb077a17242ad85870b5a03c4363877315b62bac47d882523f648d40d9d471156903c62ad8afb164a2b7457688fb105622fca1e834f01e1068646288fa833f00ac018843313c505f61ad940a82df183c2d78582803f1c1c00f414d99c2330467d8c45179a31e414f83ce82932b2c5928ab706ea48c41a7984116ed051e1268a5b06a6295a0a2c29b079d05061be88aa827f3a4c804843b200d04ee1868fb2827304e4583859b162104e62d085a715f90306b049379023e579c03c802709a662bc0608012825f0f840bc817f1fd9036e09780da814f0b8c05383c512de3fba097c5830e8e1cd400196b2823708cc03b41158b56183a085c18507890036006810b032206140cc8f06821700341939075031a) (q (ReplayFast.packedGroup 6 0xe5c1c5838907360a241b8814900a60584030822f28d6200c40088050fa21df4a138263061a4e0408f92c1029a0c6c65980630e5a049426486f486371594bd1858706490c360b08af312da5e8c395858727de4b346624263909a098c5798cc70b7a4b3467285870935098e9c087350a32149c4a28cba80a70dc41cd838907160e5c175801b04b6052400c829f00a62f345de8bc90e32047c0a68bc50e5a13140029381176a00645e6828928721ce43088b850ca2127c1a997ab0cd61b2418d414d8a4e0ec2029c37107360e241c5839705d6006c12d814900320a7c131855b029a01cc579871900a62dc414a82930d460074604830d287105366789381005e147429386d90299098e00d822f06e20e5c175825b0292006414f828904c633c49c0838d1981098e1b8839b072e0bac00d825b0292098c00283970e69098e14485bd04c650e41d783b18b66182a1d7ccbf18120d4cc3642638512149c294852b197e281cbf8986c82930524131877706321b2c1178019051216f466080bb284e164c25287d30efe4b8c45084790cda260c379426380321ddc5e641498b92006414481610b1a0ec413183af0eee2f040a48b31098e219c4328295052648bc43b884d0cde19dc9618bc70b7a13945dc8739094a238a1d8c58d02c20a7c117946b100620143e8877d284e0ec43bb814987d651840a485bd19a10ec614f946b100216342b0855d196a16f4668872d024a335437a43af845a1ff491784c717810e36a1387cd24165d5c96c4385a83658bcbf24381af9a4b0219cc72d123d0c96177941b0049072e0e5928484b7096c192801b05d60e5c1c5837106720e041938734870331045c8838106a60d545f08b4f28720a54149830c870308bc4618c3486731ddc192425b864a006c175838b07360dc41c093ef0ed64b3412f8339000a14ac29497e50996030450395a902be145cb7292732a521ddc5798b4f04b630a21c0c32500360e2c1b885af0b7216ec0028339851250e43bb8b91185e47fc5f0432580320e2c55a425f864e16bc177422782c2167c21198f480370e2c1c48aa305d60e5c1c9838b07120e6c1b880190036089c12f8325023e0c9c05ac0b50c210c96144832525820c6419c877716b50ce63bb8b9f05d22bcc632822b2e8a31d42dc97e50182134212fc39704be0c962de831884bf00641c4837107360e2c175822700ee2d743538ba304560c9463d801b17de215c1cb83930e8a4b04ad48c67017612947ae8f2b1eca0afc2f78ee304be0f0a192cba305124e049608c67064a0bbc193c52700090c9605d85af0b6631e40988c7307f2049469c422780360bac1cb838907360dc414a8293044e27f439a431b91361bca113c293052a006418c84e50e7219442de95ab0512089c18d8c7b173e319435180bb23f22b1c9f785870b7231d44e18972863716f419285b906361ddc5d1431b8eee319cc508c788633001439a422798de1ddc579401b85d60e5ca1c8733044e006c14a830d89ca001200dd4390036513c002401b872e1ccca1c80770ca20e4c1c4839b05120dc418d801b0c522b1c00280190b7a0c349968318861b22243bf831903ce0c3218dc74503ed0c665d18777173d08569f786d904290c3636891f905b208ac05d8b5485ff00943a884d085df00bc30541e38432078a175c38911ee0e5c1c9838b073623c4030822f05d61cac0f386d105b21f3c94b89830c810baec97892685c74d5c13042df805e182216cc3a7075a0dc499d4115845e0de491e87ff2725012e025811485af4a044c041afb1fa0e2c469950f05420c6cb2d81ae85a702ec1bf869e851b0e0cb7a943e850f0e242e092b684a704cc083825284e75254b0498fc8133025c04c80c4846b0de41c28aca830f222417d877f030e0a1a030c061150200644f7406194ea1d04aa4806114fa08d453f82730b5e627c9f78a73150a1cb414f861514f6131445293811096003c53c4273aade2a2211aca7500c21f5c11a835314e255bc544826b800a50e211ac7d70d4629d411a837106fa2a246478a7912fa29ea11ac7d70d46018453e859b14ea552411a88b70ea6233c53d42358992150a030ca75046a29fc3eb956f151201849c085b327de29cc53c8a85053e167c30a872b007629ea11ac7d7046a018413542358fae29d42c7823504d71dcc5444235a89e29c49a18a770fae29d4bf2892d14f5078e9bd86ce83c308d40f04147828e0b4a0eed7a9159506962f9802e825f568424a86db3121042e0979091208605cc8744073805e14b429780730be6627c293855b034a1dcc351810b151204e45658b1106f200743fe82731541042e01780730be614b42978527034a1dcc3a5874702160dc4351989f0ab62a24565801d1542099c233826b04c21524537839305160f220d2c74904c24af2085c31f0216114a039c02f0a4e506c0d2811f0a5e14b42f9877303ba001457d80050e32146439d81e3154204e45888b07053604946cd807283c71d241ad80070232486c10f94f50dfe004a0eec773005e149c0028ab6834b00bc293800503ba00bc2f9811f0a5a15cc29380050bfe1dcc583855b0a3200141468ab70e32506c39d84c50e5a4f1456e8aa1024a0a6c064893916462c7c0f1865d2e5a4f9c0d281c2851b0c8c16c965702f90a1614680e884e7119c537411f805e149c002802f0a4e) (ReplayFast.packedGroup 6 0x2ec7c48f7b1e06002c772404d8c0600ba01cc019164a14cc57d8039011a2a84026861f0fea2b2c119835d2a4a5384056863f0a665b1c1198749003225c435f84c70e7e4f1455b81111646494c576978f10ca122458385270e6a4f441c2408d809a035400c8aa1011a29ba06ac01915f614cc4b8408d95964f14592829104065c0446f407589820e9201ec5650079013657d8aa10d4200642998b2512e200f201ccafb00722b2c56e856307821084263807515421c7c119804d10ce21943be931910862304a5084e70586644406a8b24809b2b74026808d112103561b286bd26fd0236328853305ca04e4a408653164500e656e81ad107e209402682a50c462a840df862100720a7403a823d0e3e108457d84c70ac6527c4a881d909c2110c06a82c3081224c43c292ff2c22028c04696f2854b06b443986af15b906b656e88612f862bea03ac61f003201d2026c04d15b9017e2cd8540809b2bec0d6859b15422bec39f84c7129a06b42b183c70e3e108402f80d5094e1014975887310c25cdc43d884712a20764026852110ba22a43bc404d87821a843db84ed2c2201343c784f108c10946c8a942e83b3131c2b183c112a2050c270407b8466589ca92807b03b1012e2d0804a843b149c16f421982ca0fd20f9c4c50c2a1ca42b441e380e618420e9d31d27a218a498f972d27ce0ca4b37896683670c9ca1c40eb8b0e4f72071c6910d12038c0d940a1a57a22b418f83872d8e028407581d30756086422e848483a703b40a581d304a2106430281e281d70284456831f070e5b1c1d296cd04320eea050c31f070e117c05081a901d60e94152947081435b1c456831f257a117c0a5838705525fac1d28315010607cc10e825100020284298948f069a18042fd86910d3608e4b5a80bf080e11960f68240862b4af422f831f062a0efc39a445f88be0c7c1c383a7257a1d24a38800104c1117e456831f070e0eacb6380792fd111760a7841a8777094418f841907760e9a04dc351013509ce1b3827285f717dc039404f809e0bea0d2c04f03490b7e02782de85df013c1774063809e018a08fc04f023d097e027825e80a7013c02941e1809e0782170c04f05c100be027802e85b7013c16d4073809e01ca0cfc04f033d1166027850088af013c27743e7809e0f9a229c04f09c9114602784568163013c058409f809e027a223c04f13d9109e02784268883013c451443f809e1e6221dc04f126d106e02789ae8827013c47a4043809e010a206c04f0c71102e027846e80a3013c0284401809e28fa1ffc04f08b90ab602782ac87f3013c51b43f7809e28ca1fac04f14550fb60278c9287d7013c51143e3809e286a1f0c04f14310f760278a0c878b013c50343c3809e28021dfc04f13f90eee02789f8876b013c4fa43b1809e27c21d7c04f13d50e6e02789e6871b013c4f14033809e00ca042c04f01090e16027865a832712ac9a5414587321cd2037c1931ff501b60bf8f2680d74abcac340698d6e5eda027c04f003224aa027c04f0ee624ca027c04f0eee2462027c14511ee0c9cc97892700d601a4027806d00de2554a1c88f100c20dcc4764145a7022414193992f124e01ac034804f00da01bc9e292b712aa50e42d988f111da051448843818ca610fa1b6c7212f590d562d7955b0aa90ce628d91e2864b1b54c87431b8d92107c2518478861b0584264829f06ea0ce43a784a885fb0494c4d42fb8bee0692176c191031640e2175c0df303d012e39084c70e4e0a6c02542e986b60a8c4ec4105820a501a172c7651622167c57642a5800248a2131c2bf2cfe21d212dd65b286648ac12ac50304cd078e00081fc83a7106c26b414987fe0db209fc29b05f5047e0d481a7010902ce2b7943c80ff1fcc19d8f6680ab2ad45928b0515d60154590406380fe1842029c5b305dd006e175839b00a6097c03180532f9a0e0400c825b00360bac1cb839307160e6c1448371023e05249f7876b0d861cd41c280b309a204fc5c38351000a2cc4294852b140d04fe09f88931996200c0f398e482930e5c39a80530b72001209fc22f2ec6224a08fc05307020bac1cb839307160e6c3a294390396047cbf280130ed205242a58912823f1d141c5943903960e4c1cb81e300c6014c1c0825b07120e6c08f87690b72153c0a4411f8e8a0814be687332b5650e420e801927de1dac9b9811f00b61a3c34084650c62046208fc13f03a6047c47397e70bb2403208fc183023e41720e9ca15023e3baa09fcf2305da098c50a8f1f023f17c4bf3406380a65f341c0825b00360bac1cb839307160e241cd874500c6047c15281e328721ccc0e5841d2b5609542a3965727de1dac79184d105ca4dcc1aa88eb03a618c4a94813f05da098c50a8f1f0be20bf2131c17b032a431209fc2630fc204fc0c1905120ba10ec74e4263942a3bac78185dd05f90956152943900a6047c12a839b07120e2c175806307020e5c1c997e504c61da40a442a5823e014c1cd838907160e4c1cb82eb00360e04174801900c6156cbe6825b05120dc4186806130da0a92186c77713850ba603180192fca16e4060939d011e1344503877705d1098e00989b50ab1095634785450ed505263a28733083a14c40aa82e504aa01da08fc3970e6a014cbee800480c7047c2d782ef0c1a14bc02140538032006c12d829f05d6))))) (q (q (q (ReplayFast.packedGroup 6 0x22143e8834f06f202cc140943906462c5439981b9042903c60688061015a02cc05780571586112c40180f114ce0c8c1b3943904e61ccc0dc8aaf0ca208549828b1481e31f4402b8ac300c20de405980ad292e16f457240d1816602b4057805702be085c37140b3815a0014a1c80af8032083402b8ac300c22a6414e81290e3602cc057805715860184117801913862a6414e8379066220143d581290d461c6cc1b855b022202ec58497dd15fe16944d5923d247e2abc0d18123063e0342057c05715860184117801913862a6414e83790662200c44287d102521a8c38d98370ab602bc533815f0dc65f34bf2800b15ca2bfc56a94270d7e10a437683b123e21b6458a40af80c202bc58c8057158608b454c829d02521c6c00c89c306f20cc440187d1292e02ce57286dd0b7a4b34be688d315fe161c5848935155d015e09480a1155e02cc533805701e2067454c942f0ee622fc58c87d107120a1c9e292ed06fe525c57240f181e206760948773049e2c62078c0f100ae02cc5338129153250bc45b91fb038a2c24909819d00162b520e2c1290166299c02b8a99285e22f40508aaf05362bcc38c873b098e50b458a80af2af62c620cec0f101422abc90996b115ca50fc58c40f1825200642bf8773163216e495b405780ae03c40058ad50ab6006409496cf2d62550202bcaff01422abc094873b15e61c6426280af16320014127957d00c22a6436c837f00ae2c52078c019041a1b74abe40b3803208341c480a1155e0d74abe92212b2e018436e86d904362b949d282d3162902be3af80ad8032083204ec6c70d923332031d49700c100ee29382ee8017006401d800b0ee62be2005c09d001602bc01d85a901e20064364852700c61dcc98f94710e6a2c843318ab507ba1c8c1c182ef274216ac587400b8016006421b821303a6018e057803b0b5203c400c8063086e149ca278773163a0a941e08b0f0b5613d40e291d723a63f7412c84db23b100ee078800b003202bc0318b2515f615bc01d8b23033a2c7c4c08829104a20ac109881710c222fca2794a12e7a02cc10181bd16220d3c056419d886e074c109403b8032002c5928afb0ade018c05780f1083e0e0458f82130c2a149ca27931f28e21cd45508663156e0a6c1ee872b05de161c2d5803b162103c60058019015e1b2421b8169033a2c9457d8b070ade1ddc58c806101760c6c078883307824a5c58f81d316460adc39483db2e4a63b20e9c6290cba0c8c0e9419d815e002c0b4801900c61dcc20f86c9160a0674466883508f202ec030419d8e4a23844ad8ab501422b220b4c5a90b4a2c1a04ec00b0565007e1e781250b4a0f6c00f400b8032002c21b85850b0606cc19381452ae5002e00c80af086e06743bb82bd15e60c9c03080bb02d22bbc2d2831b10624abc9c28af10b5e0d54303860b313e0274b7e92bb001505a62d997dd269605a215ec19d0ade1ddc15e8061086e12dc0578063104202ec5848f812fba52e444c93a515350af60ce856f015e10dc19381690b0e16bc2d9856f0d9250e4030882101762bf454b831b01e220cc41883bd07824a5c3bd8b0b285e0b5c328865d23e22c320b4d3ef0ede181c3058389071661849c5816900c252ec0d6809d01763e242268f8a833b00640578af905be0c9c15e8061160a169441080bb161e0c6c2d7957306aa20e4305837102be1eb40d1819c85bf00640578063086e12dc0948957057a001419c8b04857b0184bee82bc85af2c2cad38a64857b208458742a58ac60b5cbed4259896e130c02640af815e08d20d9c327005d02be05787730eee2bb457293ef256e627c1938ae900c22aec553943906e62a42057c5870e761dcc3bb8aed15ca0c9c2d785b328722b8c5708a91316e132438d886528760d5c1a98a5f15765b1cabe8aa70db252ac57440638d4a10dc24f8431094609643a582a515da06cc2d785b315c600145708567316e219c43592df00c617dc15e8abb0dce02bc03042bd893e10c4002806315c205bc9e28aa7297604941bf8389209506ce25182a515da06cc95b8aba8367128c1528aed00c2627c55393ef15d2096421b843106e606cc54842a58ee60966251823580322baa094c019162d00e658f8039162104661df802f078502b608c80a1015a2b2a08cd4af163e184c3a3811900322c9412c873b15f62a840948b7704660b1ca5f8235047b0ffc02783ae846b2adc14d8163046a08f458385272f4e16aca0382ee847b13ac09292bb12963e5c15e8f92846b2adc18893b32f4e2c1c396986a825301845508ab705361c5c309873b15f604a42b9934309322c1c39684c50e121fc496f933315960ebc16392bb024a0bdc4a48f9882532adc14d8add2f6a13b41e080b30ca222fc45e882b0fda23ec1638aed2c8a04a40ef92cf160d02b63a3811915420a7400c8b25295e2c7c3548717065a2ddc18f806115f608bc05697b5046a60da056d4af085215cc35f96af2ea602b439a87330cc20efa0dfc7330e6a088c297811f078a0eb208cc32308a24f4439981190446047a0d6c019160a06fc06a8061160e4e0457081ad03b3006458241ad957e1dcc58386a302222bf40d681bf8eee2bfa0d6cabf000a16bc9f7989f16062aac1b99439152904461bc84230b3e0584c7d87030dee1bf4382976081ab0064046c7731609002e2d280612972) (ReplayFast.packedGroup 6 0x216042840b0b7d03461898060819b00bc977408f84fa3d1413a8f54811b08e4019408b87c61cc2028c44107ee002c56e4031863e00c414281a902ae0f742968051081a1cc2028c3dd0a5a0ca419180190062022c1cc81a9073e0a1c02883fd03d22ddc2d085a70b521dcc58780d507ca2baa028c15713c24bc4a5d81ad038e2ddc2d383fc80630e7c0d48399050e022c01880f52b2e09cc00c83dd0646023c0288221058e50ac06882bb0522169c046408b819a022c18f82c68117022c066804f07320e7c1438c8f25ca0c7c12c95972946567cb5b806106261d44235408b8032055c0458399050e0434647942525ca16bc575831d160a2c84587888707b61bac376865322fe2c741e583f0821b033400c831f164a0e0c55a40cd809e00640ab808b0bf60e640d482870b92033409b810d238904de09b916d02921bb48e44149a38610fc0f591b6826f1bc4375916f22ea08a421f89e122d245ac21c84d90292204c2b840cd82ae022c0278399073e033409b87510de21e0a09bc39f0732013c0ab808b019a0a1c086c6f122e103368d087512389031600c82e4815b02b40cb819903223ba2051d4cd0611025678c81951ff1022e2fe96e0810705acb5b8095242204340b34031802a08cc00b803101ca5964b3a80832b2e4fec16f95b707960e12041c017028901962f58056806305141a4401782b200540728233256e005c1a596752cb20b5499880410a4e0efc50982230392073cb0582193246119200bc01501ca08cc00b872f070a0e6420a94c309fe596200bc2af05621c4c95b80192d8e00540728233002e0fe401885270a5a5e8430281bf2a5a5c1cb2c84f30d7e07b49a580bc80630ae400a4017826e005605180cd002a005c1198a29290a55a4134803100ca0b4404181bf0b0100c611987490696050410285850a4e14b426a81bf006256da00bc08b002a0334ab4801704d1022e0458015019a5494a08830e811700541349569019a028c1198a29290a14b400b8605023e088c0454017875a5494adb4015ad8e028c1198a29290a26ec4c8826907fe058c94282450aa20054062852f0a5a072408f860d07d6005c17f831c848b0ffc06680a3046628a4ab482690e920f542a482450c020eb4447872f0e0109164c894850029060630080728147028c39a82332ad209a4168851e8147028c0c0860b059106061198a29290a00bc2c2413b88b21cd2066c0072e825bf490d40c5a4460fd42a49708814726441c4877081133ecc3f78ed102fe04ea028d24f26fa04041a34025818a009413c8025050e02a2012c051004a0e5c0c040259e020ebcb7e8051004a09141c48061300602ec10780570b5a2bac3b98aec80a3014481480cd011101461c3827700a240a47cf8f01208201f416180a3202909de02883af2dfa493c13f4051875e05940b18050818b0ebc0b2958d11aa031482d900b0be2612402b4245875e0a1c12296e3015109161d78397030201dca7a4181a06a0cfc82040cd875e41041228249202a3a6cb558c9d01523c041a19483014701849bd8320811341047809029065a0ebc0b2808906720c448058f010152060c0c08387071229640308a6f04ee09ec39382f9261248d2044c0cd2dfa59c47cf8e9b01120c04051901f0f2620241ac82b50586567480a4339875e410481a83392dfa0cfe7cf940b06310ce613f83ae864309dc80f4319857e01f213ccf012052412c13c806085fb5ed459242fb8e7a1c9c315923483c700bc30840c3a07a1bc4810407d80fa006454f407d80fa1dcc550407d8672002c5478321152a2a442d2800500322a7c3bb805700c202ec061832b063e01f40988a8b05f60bf2061c321063101f6548806101762a54194832b063e10ec1fb8131151601f40f1812506fe030c1cc8ef686732064545833f059e0ce219fc061153a1b741908a9506fe079c96697cd0eda161c54b833f07122a3219fc4c90fd50c86190833980ae00644bc43218b7a2a442d9806100162a3c9a18a9700324adc54f8a8d02231a8c088431d80162b6a18dc33f087e0c2a18ad15122e609dc7b942f792ea52e479f4187853e08bc36881e7265a061c98242ed8e82105a028c36100a108661cd821884db092c13642e5809e59f2071c69901c501362ff804c85bf0e9414383a6818f109406342dd8e8a116a16bc45309c50b4e1b38450857b0af43bb851517210af660f837917290ade5518a8b06a62ad2153c3e308361ce2143c3a3050d09ce0828272854b0a9468387731a090a963ba87771a210a1e39a84130e650a061bf806081eb5aac07a4273868e0ac4a03425980c2163c1bf8aa2849b14b43318738825704ac82190910312468a095c2ed13a64232083c12b0262133c083824c807f0ecc01f420981c6082210dc0010e69085e00094388427149c25641f58e8e07d2106c41d09ad047606f8151314a5a0408e41fd854e0b720e2c32130ce0b720cec2230c625b5a094c419025104de0728040825318140fe41238a6a2bc2078cfd71f4e06247d040d1a34640e40ca8f62816702cc068817f03063a5ca968ef681a30c0ca968ec2816743d48028ea7032a54b47934047826e00dc02383fb1a1d02be1d080ad815a063c0c58ef6815b3c440ca8fee80070c74001409180322f4202bc0d100ae2b0c030822f015a02bc00c80f105e609cc55780911006)) (q (ReplayFast.packedGroup 6 0x17e0a682e701a2017c275826b00fa0d4c0e380eb8eee015a02fc14d00c208bc068872d06ea13ac3a0826b00fa1c6ca3d837300be1ddc4018b0d00ae1b6416793ef01d62b8a068c14d00c203440cd80572f9a1644365822f0e5a0a7c11a84a50176007c23482ff03be1b6432783d704ee11ec41e92268337053403080d10b5e5f349f781bc81a308bc1ba829f061a0d642cd8239118e26ac210842301a202dc17c8235099a015a0abc6130489014e03a852700a505360ab8acb02de015c0a6858903fe01cc0cd800b000a2ae439a81e3096610ea0a6c58902de015c0ff8073029a1a320ffc16f00ae055c56580b380ea02cc002814483fb0f9c399419b82de015c9c08157159505be3bb858882af1dcc2c4412d94ca24fc184410385fa2bea068c8050f561df4400884d128a574c2f181250b22066a03dc35b05bd01d6a1280050ede55cc3b6804f0d021a440818075050e18440778735070a647c1ae93f3244218cc259807a80eb50940029573020605bc3b686910ede013c64781fd00ea184439a81cd01a211c4195832907ee0184005828b14b9034603a82c5020501d63b6876f0bfa013c08180752a325094002957302de4b94b8c81ff191e07f41a480d080eb5094002957302de52ec3b785fd0eda1a0464781fd00ea5aac022407580ea18cc096873502ae0fb203ac35d00e9040ea128005040e55cc0b58c8f03fa1cd4195831f0205081eab9816b191e509400281fd0ede17f41439471297601120fec273297200ba0e6d3b530f64eca029c0b300a506f617f801f0469054603081eb15960a14a3d4121956e0a7c57d84c503d61c643f182ed2f5e184c5918b1f0cba5cb40de8733062225843e1807c803f079c368801e82030604a38409f813e06a4914409f82a2607c296810102420cbc3d381cd013e0d9c0fe4101b03e18043d385fb0c0a04041d796fd0496154c1a48287040e0c9c09c43af849621f40a043a786460b7a0cac0b3284901b60ca806c874b1cd422c8730854b1ceca20401980320a9217ec01905f9019e00c8066813b006404e43a3803265c215ec01905790c7600c831c841f00641074055803201520a3c019028d0a4600c8290874300645bb439b8032265202ec01900b90bce00c82f28533006414c42f180320bc21c6c01907b10e0600c884e86df00644b8436580325b3a1b0c019304d0d6600c975686af00642b6435580324d8a1a8c01919fd0d2600c934a868f00645a243438032340219fc01918a10ce600c8c3c866b00645e6433380322e1a190c01919750c5600c8c00861f0064678430d80322c3a184c01914d90c0600c8ab485ff006459042f980322b6a172c01919f50b5600c8bc085a3006468242cd80322e52165c01918610b2600c8ce48587006466342bb8032332a15cc01919d90ade00c8cc0856b00641b742b180322f92157c01918150aae00c8c12852f00645fd427d80322dca13dc01919ed09e600c8cea84af006458e421380323362100c01919b505e600c8c0482e700645b540f5803232d2058c0190b01012602480b102f203d2058ce9d02e63a82019c3b5321202c41a68433086a0ac401940ff81fe05a457641f58ede064c00688e90032003405382c7017e009c942813305de019c100805683270c7c16f4123a99e596ca3c40cb85565e22059c527028902be0c9904b209a3e6c05780a70166401450981830ba23bdc02b860d052e12bc25586b5079a4112057d04b04d23e6c065958d03ea4cc405740cb8032412c134904d015a037c12b952d02464d2c26f84db019641148248605082a10acbad86e12fd9064e82681932dfa1e9c05680272a55064e0539657032507d682382870de2408a091d04b209a02b47f782570245064e00c904b209a41242ea80570c16181cb7e87a7015a009c0fa81932fd902be8268ef70306401405796fd209a3bdc0c190050c0e03b482590491f36136c109876f15de169c57d427780322be213ac159041901fe03f80a884e74e2ca5c861084d30064231420984124e2a12fcaed16460f6c583425d898a091638e82ec811b6424046834c835f0e3c16f40038e8a0e2cc4f8003035d044e08997fa8223091400c805727022a8c55a8aa700c20444556424580ae13ac1358019056e071a102d3eb23e1071ebe6800504be55cc2d7839529760e249f782e107e6071a0e0c29d06fa0cca089c1c10d5a1c7c1168351053a200c40093190f921f8c903936531c221bc16684030422044a0d9c04f036500b60168027040a0e320d9c2450c0206cc129c0310e6909160d9824500e607aa122c019005e1dcc0268af9043a1b1c58282450e5e169c1204245898a14641d583ad06e20d3c22a990f0b4e2ad446588c921a60284426920b159201844928334836706cc027876f0c02051211cc89325ce561a114c7212785089e0b0843c8443091c02c41eb80322c920e7c25d059505fe1bc817e8393166c396873b061a1d3402f417f82fe200c433822682ff08bc09e4059af4e16ac9a184cb00b215d406798552fca002c18e877315b901662d593432426558c082962f00b24c02067c1052c5e0bba02fc29f06ea1324abf805f0992499a047c08f062901be06780af00de3c6a0b3c18b031e3c020b1d08930fa46720a4d65b292a094a09bd1ed0bd6479a086c5270c1503d60bf8e9081ab3d7c77282c11e71) (q (ReplayFast.packedGroup 6 0x19c93580570a6e04da020c3950ede023c1348041056a100406e8625026e015a020c08f287100d603380dd005600d4386823b006629ac214802d033e0a1c02080bf01da0394046812b07720bca05fd83105bd02360f08a288083037cc1880410e6900ae1ff83950801009e06f80bf0056009c04682a9280d03561ef8930813f12e49b880a88137026c1594019803218a41a1409b873a13a439a409381ba05b2047c0010067530400bc0170a4e001a00bc5270142024c06a8395013e0a1c00b809b035217ec3008605017a05640198a13011e03fc09c835f0432103c52181f107dd023e12082752b1a023c0304033a97605f403e809b050e00ccc84813906c604b407481d5048103a60878845051e06240a9409381aa0e541438017013606a430096a92a5a024c01992cb027203a2080c223037503a6a5d85fb00dd03561438017013e02f4302809b02fa0b7c1c394bb0a32018406b80d5160e2adc09280c281af0a4406ac6d50ee603460ec83010f8a09da05ec0bd073201d401840c1890e52e205ec2b3000a0c7c0ac92e907325b7402b806101be09a410792e52f9e504c06e8312802f0d742fd801680f70c8c03d40aba576579c0ae40a58b72627c06097e481370e2403a409585561b6c18a40838ec205d427b4007800e06b202fc05f1e3206447b8405f8332063c84b405b817a059c04a403f807e41cc796818f222900fe22780a4803b001c0d68003a89e015c191820f042e50e43e18003049e018412c81b902de19443bb82150602061c17f4009850e2b12003c00700ae017c1074007807e002402f84eb000e0a1c01881a70352007404d8ab7050a52ec09280d1015616b417092112efe02bc269873501060e540fe805b2662624424b40ab80be00fc0f580ab0299034602f809b050a00fc55b80070352069c01881eb029a060439c865107ce2c8c0c3806081570724588409b803a017c01f81eb000e1a8c0d481a700620024275814d01362bec03e803d1622040405540218ca20082055c42f2d6a484438987330e6a0834185401d80be00fc0f580070d4600c400484eb00162b7400e809b15f60e8406b85732d5e10a4b5a80ab02521cd2055c4290ae61afc0d481a7050e5ee4c6c80ab055a079418d839503d1001e003801d807e017c0a680090242200400e80d0800f00fc02f800715da13aca388169007e017c003800b15ba002404d81eb00e613ac3518afb0742035c24c84292d5e053403e829d0e320c7c35f8aed0e821464296852f03e60f145918061075a18a4ba983d101760994a7298d90bf2035206bcaed03d62c440f68972800f017c01f81eb0d4600240a68007063e026c57d807d01ae00f458840d783d601cc2d693f724225dfc177860d15ba1c4c399815f0a5a14bc25884d731d207ea003c03f0012017c0a68121000e200436280d705a62c8a003c05f00120a1401f8ab7029a04843e7880101ae0d9c169800716460a2403081e72529035e01f805f01a3054403e403f80be0534068820f00ae00fc3b983010d8e035c3638369061a16b417782770a321f1206bc1a300620da4429830d02be049cbbf403f81a200240a680d700fa1dcc14e84eb0e820c0411a83773096232c07482ff085a095c01f827681d30db413b40d780120d9c02f832305be0e3c068c00900be053418f820f00ae026c03e877304ee1b1c06584c50e4a169c11440cb8c26185412b862905fd026e18f83672aca51a429681be80c70a8418f950f02460c2a01fc61304b900761918367035d002602f82b3007e017c57d8063029a29bc11683a303d613ac18f806106f20a2c4618b110e8e00740d3828703ee06cc04d807d056a51ec1db80091005007601f805f029a07ac1d18afb14de08b4031806106f2230c5888747063e0b9c2758073003a01f4a34852f0486026a00ec14d06f2017c0f586b1126213ac00e947b0226040c4018b1f27ee1f4441a862915da03fc12f847c81371d1c18f8923054211b413382e311760674269830b0196075c0fc842703a5018e0a6803f00be2adc14f8a6f045a0e8c031833102422002031c05f01d100fe02f82b3007e1dcc0a68309046a08b4031830101ae051c13b814d06020ddcc2588cb109a08b406b85a30e4a131406883db05fe4f840ab838080c7168c184872504ee131404d88cd11961f44426811106e2018a088c31f05be11d415a409b8e4a026a06bc37732324a2204dc95b029900fe3b9803f061a0534184822d0d8e0a6406b809b05f20c342cc82770692155c2418e690b15035e36385990e4a13ac1be8369044e0bd43b3830100fa0d3c466831f054251a4b8f81230fa20c2c2fd806103be0b6204dc4ab0ee600fc1868599029a026c3078607050e05ac0d981610de2429204dc4ab09921664184872509d6146413b809b0c1a156c06b811107ae4a0c42592af305d04462559397326e3274a9440d78a5a12ac116925b016e01841bd862d24fa630204dc52d095606a41438041023e1b8412080d70cca569201fc5ad013615cc9c1958b09564fdc06b86072d5614b401f409b8ee60c2403086d5029a0dec13b842f0b5a08b439282f90d66169c192809b119a01f43e8887705162274c6080b701a20f5c24e84950db6127c17f863d0de50346465884d0e4a5134941405f89d6001402f80d10eee51c418040d180be015c088838b00e9) (ReplayFast.packedGroup 6 0x1c9a185ab032a05341a985270352069c018877305ae1ce41838add00422bea01ec007005e00f4029c1ef00b100f6017800500fa053400380570566068c2dc92cd00c20c7411a98850b26057c08a402f800a05340038077032a006600b8252800b01f40a68007000a01e42938053005e078c00c803d0ee60d64186831d046a12cc13b843b2e7e0154435834f25be070201ec1eb162200f457d4079800a001c2d5803a800b001c02b8079000a083a03cc14d000e01de02b820f0eee16f4186823502fe0182038c65d164501b6030828b061101ae191835b05d2093402a81d1023d01a6191835b24360ba4a928055002e5bf439c97413215019e154983880cb04c409980792d01018e2ce817080bf065c036402d8e8e00b202dc20303d5015616f80090759001600283892f9a029426585b912824fbc28b82e104dd007e19681a30352069c00f815f00fa13f4018921b05d20d6cba08739010a5494331990a808b16b41774041a4360d6c191823d2dfa010201ec161007a0d4c14e866f0cda0cdc973972080830eb402a82de80470e24002401f8b4e485442987a90cea01aa00dc36f15f500460ec81250601002600d8055003e00241c98397050e01dc42b804100be0e1ca339471263a0a8402d8011008600a4118819d008a03f412d94f900460dac058835705b9011615081b7008a0c2a02fc3970726006c0048041071e09b4a1c405580aa0024a27801f00360e4c1cb805b871e0524a338063008a06da02ac287003e01dc1cb839300120a8c0e282a703c609b4a054041a8f205f41c7401f8012006c1c98397008201541c6892328e2007ca3c404180120e4c1cb801b05ce01041c74055852a0a4c00483bf28710106a0594392cae5d0201ac03509a100261c98397050e0024020805500b6020c08580e12db201c408c405b8082016c003830507260e1c1a5811b0261015600d82b28083006c159805b0012010495d963d28e101061c996e3050e13440d28f6700360e5caf3805f0a5e14b42fc83c52dca01f4003806100820e1c07c96ef0c5254942d6806900aa1dcc081405f8e7205741f181e280b70e5c00d91610565012e29380cc805f149c01740458c525f5a020c5110a0a3b74160894b02f63cca004c3970e6a002414a829300360efc15940359e460afc04440098012051a00cc5270b620bba004c287003601141c3805b072e0104196801900be215c03b837105121b1c01a82b1068e0ccc0bc82af0e4e48d411580db051a4a1c4668297062a077c0f387d1084a12ac04a82ab0506078c29e864b0012115c05b85f301ce031a01ac287003601141c3805b072e0104196801900be0e4c1b8828906021b1c01a827d00960cd202fc587007604e2025c22b051a0adc3939235250e23340ef81e726320b943149645311609ea01ac6c70b4248d446693190fa200d40b982d5113a20eca4b81df040203d431496453116084a01ac5a1246a232c14d87270e7a1c8402584c7288a156c3e380b50a32149c22a82b90c5209e200cc73d088a00d41aa872705361dd40488af3061e52d439084c7119651143e3801880b7018402286c70eea0e1c020801b07260e5c14382f100b208f402d82ef0a32035a02dc059018a02d428c80d0808b006c148404180361dcc148401f883a05541e24011843e073a004c3e309190016004876d0dba1b0c3b7858725ca01d4008801f00820ce4165839b067e0b3400280bb07b611ec419929704090106004800528e1007e004876d0dba4b9403a801f0082024200fc06105ce4b94004876d0dba00144df826b06fe007c15c832103ce02ec17b401f86fe049400f831505764fac09f401f803e0bfa020c2c90586007c16840118eee01fa004c76d0dba5f3c032807f0102019c020805f05be0024a5c8287017a0e940b580448013019c02d80652f9e1dbc3b686dd00ea1d141d48009002208fc4bd95ab0e61017e03f80670ede1db436e80650082000402f839f12f6076c9c5809e80bf01d404d805f0755016e0c9831f04350106032807500b60102040c217074d01fe03a805680cf1dbc28397cf0eda1b7403a805701ba019c03f805f03620204083407f8ede1d1406c82de80cf1dbc283947080cb02843b780650a0e1db434881cd0e69019603a92e500ce017c00097cf2e321db436e86910d0201ec04d835d075601fc1a687130e62144c208806480ff0d3c03a93a506ca037403f4067af9e1db436e869125ca01d4a518345274a4a9c389806706ca037416f80bd0151019e39898ef0a2501963988513275649ccaca405f873e086a02dc31f05be026c1d5808f28e1010614082bc806b1d7c1c680a107a500ae13480410056052c0d580df00b600d402f91cf1f160634856405b87321cd402d802b029606ac06f92bf282228c4019850900ce49ac24a854c80b700ac1cc92bf2822052c1f68a312c120104134828701ee016c01980671cda06d202dc065062d00ae02d80dd00ce00aa02dc08d07320104134828700b6058c06f82eb03565b7402b8135017e1754854818b20c102fe8da918b20ca3f941088262811b1dbc020803504d202fc1b1926b0a6d01061348395008206ac0a5808d01ca0374015c02b000d03963b780bf800e015c20089b706c5023602081ab0296023c2564041811e0e5413480ed00821dbc046404181da01041ae8006811b)))) (q (q (ReplayFast.packedGroup 5 0x5c9c08252802b14b429785ad0e8e015419484410c1a15240a08341075200a4006c02100f1000600680150732000400b8734802b00341438015003206440c580850002009c81180af009a1bc48234027834e005ca3882248033003400c8519028a00040138005289e001a013c047004e00341439173000201d4018823300c20a2c036877314dd00c6bc6807e804f000403a800d008e0a1cb048019002a17240c680310092009cc848ee51ebe00dc0a194d109b61e8408b82df00b205f442f8f390a4607547c64049800a0534003837d0442077201bc18d00ea3b947aa8f8b1ebe00dc0a1804d1f06101416380d505ce49da023c04700321464024800100ea0034018805d01060b1a02ec00701460a12023c05f002a0124037952d00ba000403a8019001a1724826917301a600c48ca8211008e03c408e801c808f011c8e080c107f9017e143800c80bb3a740c48ec2809300341cc9553003300040068017050e462437686f123de04ec8f240158002005403a8019001900fe1108006802b00340008017287200341438015000201341ca803f211e1bc483d403f801a0e6414380150002069c9bc804d007e1bc40d9403f9f4a0c648434015801a000400b83a50c0d0036000800d0e9200ec003400d80020bbc00a8013007e0034002403f829e01dc130400d802a00340098001070e149ca0d401580020bbc121803f002a0004026810c807f005410e8000802b54b4000802b000a00fc02e80a70092017c1ff810b00120f2400a8249061204b403980b880bf0164053800100121834039806d0791017601f802b000a000430780a1283500fe0158005067a017c01f805d070e019202ec2090d020004026847f0aaa001405c805d025a00241e4828b00c101760d08348807f029c033834c8057486c0034001800200ac02e803e800300040028081010a01dc003403f8126015a000c089004600ac040805d01ba0d9401f80570a6e44548568177239e0e1c032800102d90226011802b00ba07d400480dd06ca00fc02b85372a5a462c8da80151d9a09244b140858e920072041c74925960e1c3448691014e09c4037408180ba00ac06e83650171017602e80230565017602e85590996001a02ec02b085e1a3c343874700ba0264009405d8102042402e40818102020c0028247000d020e16d808186c204ca02fc6910d36025c07184928043008402f8ef703064012037c0ad00dd01e603c8302806b00d403e407f820a61eca03405986ce016203cc6f901f5007600e800480ef09540e5405986ba001201ec33b000d00be51395752005008602f818503323baa002c03d01d600f4017800500fa) (q (ReplayFast.packedGroup 4 0x4e001800700460d443b9871b16222c1c55b8aed09921cb4092829b0846366c9e095868007005400c87730eee004c58880570a4e005c001947115da01f455b8afb0072131cbc88865263e0a940384019802a0c3400981eb05661b1c293800328e201f418085a10e4e0a6c1c198c9119a232c00b823504ee268c030867b0279005ea3884490b620fa40678000802b014c159801380460072002c5fd000a008c009827f06560ca402883f708821dcc18e40138bf217f407780090026647c39c83e30bf20b7c002807b28e217f410d80aa8027016402a832b01150016002803f02d500360068053016600cc129400d8076000400893a5002200342b980730639003600a800d002600f417780150026595c00a80132e12001c0b28017088e00d200bc0150e5e056c3068043010d0056000963d05dd00462d6800100220084b2b842f002e012c015401180320084297842f002e012c2d680052932009c01480730142005419d800d2dc600440e14029804e005cc2440278032008427c83ea80330084296852f0b5a009c0028029009a0064b8482188053005c0108027000a1cbc2d6860d01e60152013c5ad085e00840169657002e012c013860d0a92082cc479755025d009e010804d07d6484438988ba8043005c02240198962110426b8100802f) (ReplayFast.packedGroup 3 0x7640f58301013a23841c188cb0fda010403e829b29260c440658277098a0bea000c003000e028401182b300020c340ec81eb0602132436384550a32004c03e801f06b60c8c02a40138006001c011800103d61b1c0ec80a10602238446587ed061a0e0c392829b29260c4406589a304ed00060008003000e008c1a8813901421dcc5888b07156e1324396801300fa1c6c14d8afb003600e4334892900b60d3c35c952500c2237406482371645004e00180070046005c15940018006001c011813901420acc2e3800102be4aec00a801300fa005e0358068802b000c0038023061a07640f58301046a1324392838300c5))) (q (ReplayFast.packedGroup 2 0x3402780ff0e920d3cb8e805914de2bec007839107c20502007c003000e008c58384c501422adc14d871b0e5a1cec007884b1372229458f86150c522c8a007c003000e008c58384c501422adc14d81250e5a003c27d8b230a324f8439c8b1f0ca2173426d82508027000c00380230566000400880ff0142) (q (ReplayFast.packedGroup 1 0x4c3b98b07156e0494005823d2576001401287510186002414392d3005e40e2005c003000e008c15980010022002c009877315ba010403e842915da) (ReplayFast.packedGroup 0 0x6001c050802305660004008800d009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34554 : (runProg 6 (evenMask 217) (s34554,get4 s34554 0) p34554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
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
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h87 h96 h106 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34554 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7191,(R u1 Z4 1)⟩,⟨Z970,(R Z4560 u106 106),Z970,Z970⟩,⟨(R u4 Z1833 4),Z5371,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2493,Z6466,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z172 68),Z3786,Z7339,(R u68 Z172 68)⟩,⟨Z1151,(R (R (R Z4777 u14 14) u78 78) u87 87),Z1151,Z1151⟩,⟨Z2007,Z5586,Z2007,Z2007⟩,⟨(R u117 Z2737 117),Z6727,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4005 u14 14) u78 78),Z7468,(R u65 Z421 65)⟩,⟨Z1375,(R (R Z4870 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2217,Z5841,Z2217,Z2217⟩,⟨(R u57 Z2922 57),Z6913,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4250 u87 87),Z7670,(R u15 Z713 15)⟩,⟨Z1571,(R Z5193 u87 87),Z1571,Z1571⟩,⟨(R Z2398 u78 78),Z6162,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3341,Z7023,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7228,(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z4617,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5430,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2573,Z6534,Z2573,Z2573⟩⟩,⟨⟨Z228,Z3832,Z7383,Z228⟩,⟨(R u121 Z1265 121),(R (R Z4798 u14 14) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2032,Z5685,Z2032,Z2032⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6776,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4028 u14 14) u78 78),Z7506,(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R (R Z4896 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2267 u60 60),Z5982,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z2956 57),Z6934,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4329 u106 106),Z7735,(R u15 Z731 15)⟩,⟨(R u96 Z1646 96),(R Z5229 u87 87),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2417 15),Z6234,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3420,Z7050,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3708,Z7253,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,Z4685,Z1082,Z1082⟩,⟨Z1943,Z5481,Z1943,Z1943⟩,⟨Z2635,Z6610,Z2635,Z2635⟩⟩,⟨⟨(R Z329 u79 79),Z3878,Z7415,(R Z329 u79 79)⟩,⟨Z1302,(R (R Z4818 u14 14) u78 78),Z1302,Z1302⟩,⟨(R Z2082 u120 120),Z5730,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2805 u120 120),Z6852,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4134,Z7568,(R u4 Z560 4)⟩,⟨Z1485,Z5081,Z1485,Z1485⟩,⟨Z2321,Z6046,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6965,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R Z4381 u106 106),Z7779,Z882⟩,⟨Z1729,(R (R Z5275 u87 87) u106 106),Z1729,Z1729⟩,⟨(R Z2450 u79 79),Z6326,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3500,Z7098,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,Z7283,(R u4 Z154 4)⟩,⟨Z1116,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1116,Z1116⟩,⟨Z1971,Z5531,Z1971,Z1971⟩,⟨(R u124 Z2701 124),Z6666,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3981 u14 14) u78 78) u87 87),Z7442,(R u68 Z366 68)⟩,⟨(R Z1338 u122 122),(R (R Z4850 u14 14) u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2157,Z5794,Z2157,Z2157⟩,⟨(R u64 (R u56 Z2864 56) 64),Z6893,(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4206 u87 87),Z7644,(R u15 Z615 15)⟩,⟨Z1531,Z5127,Z1531,Z1531⟩,⟨Z2351,Z6102,Z2351,Z2351⟩,⟨(R u64 Z3218 64),Z6990,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z922,Z4490,Z7830,Z922⟩,⟨Z1789,Z5320,Z1789,Z1789⟩,⟨(R u64 Z2466 64),Z6394,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3564,Z7160,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,Z7196,(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z4570 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z5390,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2502,Z6478,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z176 1),Z3792,Z7349,(R u1 Z176 1)⟩,⟨Z1182,(R (R (R Z4783 u14 14) u78 78) u87 87),Z1182,Z1182⟩,⟨Z2012,Z5658,Z2012,Z2012⟩,⟨(R u117 Z2741 117),Z6740,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7474,(R u65 Z428 65)⟩,⟨(R Z1390 u123 123),(R (R Z4876 u14 14) u78 78),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2224,Z5852,Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z6918,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4269,Z7679,(R u15 Z717 15)⟩,⟨(R u96 Z1583 96),(R Z5207 u87 87),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2402,Z6182,Z2402,Z2402⟩,⟨Z3355,Z7028,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,Z7234,(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z4626,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z5447,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2583,Z6550,Z2583,Z2583⟩⟩,⟨⟨(R Z254 u14 14),Z3839,Z7388,(R Z254 u14 14)⟩,⟨(R u121 Z1274 121),(R (R (R Z4803 u14 14) u78 78) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z5692,Z2052,Z2052⟩,⟨(R u53 Z2758 53),Z6787,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z535,(R (R Z4042 u14 14) u78 78),Z7523,Z535⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5058 u87 87),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u124 Z2276 124),Z5998,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3013 57),Z6938,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4337,Z7749,(R u96 Z804 96)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5248 u87 87) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u15 Z2421 15),Z6262,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3462,Z7068,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,Z7260,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z4692,Z1090,Z1090⟩,⟨Z1949,Z5492,Z1949,Z1949⟩,⟨(R Z2660 u123 123),Z6624,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,Z7425,(R u4 Z335 4)⟩,⟨Z1311,(R (R Z4824 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u57 Z2095 57),Z5737,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6871,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u68 Z574 68),Z4162,Z7582,(R u68 Z574 68)⟩,⟨Z1497,Z5088,Z1497,Z1497⟩,⟨Z2328,Z6058,Z2328,Z2328⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6972,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z891,Z4394,Z7785,Z891⟩,⟨Z1744,(R Z5285 u87 87),Z1744,Z1744⟩,⟨Z2454,Z6338,Z2454,Z2454⟩,⟨Z3531,Z7115,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,Z7295,(R u68 Z160 68)⟩,⟨Z1123,(R (R Z4762 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1975,(R Z5542 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2722 53),Z6689,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3986 u14 14) u78 78),Z7450,(R u68 Z373 68)⟩,⟨Z1346,(R (R Z4854 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2162,Z5802,Z2162,Z2162⟩,⟨(R u64 (R u56 Z2874 56) 64),Z6901,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4214 u87 87) u106 106),Z7652,(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),Z5146,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2359,Z6122,Z2359,Z2359⟩,⟨Z3257,Z6998,Z3257,Z3257⟩⟩,⟨⟨Z938,(R Z4513 u106 106),Z7838,Z938⟩,⟨Z1808,Z5328,Z1808,Z1808⟩,⟨(R u64 Z2470 64),Z6410,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3570,Z7174,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7204,(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z4586 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z5407,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2506 u128 128),Z6486,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3805,Z7359,(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),(R (R Z4788 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2023,(R Z5665 u106 106),Z2023,Z2023⟩,⟨(R u117 Z2745 117),Z6748,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,(R (R Z4016 u14 14) u78 78),Z7479,Z440⟩,⟨Z1394,(R (R Z4882 u14 14) u78 78),Z1394,Z1394⟩,⟨(R Z2238 u123 123),Z5868,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2943 121),Z6923,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4286,Z7691,(R u15 Z721 15)⟩,⟨(R u96 Z1633 96),(R Z5215 u87 87),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u15 Z2408 15),Z6202,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3376,Z7038,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3682,Z7239,(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z4644,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z5462,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2602,Z6577,Z2602,Z2602⟩⟩,⟨⟨(R Z276 u78 78),Z3861,Z7399,(R Z276 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z4807 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2065,Z5707,Z2065,Z2065⟩,⟨(R u53 Z2762 53),Z6796,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4047 u14 14) u78 78),Z7536,(R Z544 u79 79)⟩,⟨Z1469,(R Z5071 u87 87),Z1469,Z1469⟩,⟨(R Z2290 u106 106),Z6014,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6944,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4350,Z7757,(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R Z5253 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z6294,Z2432,Z2432⟩,⟨Z3471,Z7078,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,Z7269,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z4729,Z1100,Z1100⟩,⟨Z1959,Z5501,Z1959,Z1959⟩,⟨Z2666,Z6642,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3886,Z7430,(R u4 Z345 4)⟩,⟨Z1316,(R (R Z4840 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u121 Z2126 121),(R Z5759 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2819 53),Z6884,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4182,Z7602,(R u68 Z583 68)⟩,⟨Z1505,Z5101,Z1505,Z1505⟩,⟨Z2342,Z6074,Z2342,Z2342⟩,⟨(R u64 Z3174 64),Z6976,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z905,Z4470,Z7797,Z905⟩,⟨(R Z1762 u106 106),(R Z5296 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2458,Z6358,Z2458,Z2458⟩,⟨Z3540,Z7131,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,Z7301,(R u68 Z164 68)⟩,⟨Z1127,(R (R (R Z4768 u14 14) u78 78) u87 87),Z1127,Z1127⟩,⟨Z1984,(R Z5550 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2726 53),Z6702,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z384,(R (R Z3992 u14 14) u78 78),Z7456,Z384⟩,⟨Z1352,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1352,Z1352⟩,⟨Z2195,Z5821,Z2195,Z2195⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6905,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4222 u87 87),Z7656,(R Z651 u79 79)⟩,⟨Z1553,Z5165,Z1553,Z1553⟩,⟨(R Z2374 u14 14),Z6134,(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨(R Z3263 u123 123),Z7005,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z947,Z4522,Z947,Z947⟩,⟨Z1816,Z5339,Z1816,Z1816⟩,⟨(R u64 Z2474 64),Z6426,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3579,Z7180,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7215,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z4600,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z5419,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6510,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,Z7367,(R u65 Z214 65)⟩,⟨Z1235,(R (R Z4792 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2027,Z5675,Z2027,Z2027⟩,⟨(R u117 Z2750 117),Z6758,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4024 u14 14) u78 78),Z7486,(R Z487 u78 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z4888 u14 14) u78 78),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u57 Z2952 57),Z6928,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4314,Z7720,(R u15 Z725 15)⟩,⟨(R u96 Z1638 96),(R Z5223 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2413,Z6218,Z2413,Z2413⟩,⟨Z3412,Z7043,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3688,Z7248,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4668,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R Z5472 u106 106),Z1935,Z1935⟩,⟨(R Z2610 u122 122),Z6602,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u15 Z289 15),Z3874,Z7407,(R u15 Z289 15)⟩,⟨Z1293,(R (R Z4814 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2078,Z5720,Z2078,Z2078⟩,⟨(R u117 Z2786 117),Z6823,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4126,Z7546,(R u4 Z551 4)⟩,⟨Z1473,Z5076,Z1473,Z1473⟩,⟨Z2316,Z6033,Z2316,Z2316⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6956,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4368,Z7771,(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5266 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,Z6306,Z2439,Z2439⟩,⟨Z3491,Z7085,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3727,Z7278,(R u4 Z150 4)⟩,⟨Z1107,(R (R Z4753 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1965,Z5523,Z1965,Z1965⟩,⟨(R u56 Z2679 56),Z6654,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u4 Z352 4),Z3914,Z7436,(R u4 Z352 4)⟩,⟨Z1328,(R (R Z4844 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2147,(R Z5777 u106 106),Z2147,Z2147⟩,⟨(R u117 Z2843 117),Z6889,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4193 u87 87),Z7633,(R u68 Z590 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5106,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2347,Z6082,Z2347,Z2347⟩,⟨(R (R Z3206 u122 122) u128 128),Z6982,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z914,Z4481,Z7812,Z914⟩,⟨Z1773,(R Z5306 u87 87),Z1773,Z1773⟩,⟨(R u64 Z2462 64),Z6374,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3547,Z7145,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,Z7317,(R u68 Z168 68)⟩,⟨Z1137,(R (R (R Z4773 u14 14) u78 78) u87 87),Z1137,Z1137⟩,⟨Z2001,Z5564,Z2001,Z2001⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4001 u14 14) u78 78),Z7462,(R u1 Z395 1)⟩,⟨Z1366,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1366,Z1366⟩,⟨Z2210,Z5827,Z2210,Z2210⟩,⟨(R u57 Z2917 57),Z6909,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4234 u87 87),Z7661,(R u15 Z709 15)⟩,⟨(R u15 Z1567 15),Z5182,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2388,Z6146,Z2388,Z2388⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),Z7014,(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩,⟨⟨(R Z966 u87 87),Z4546,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1825 4),Z5358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2485,Z6454,Z2485,Z2485⟩,⟨Z3585,Z7184,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,Z7192,(R u1 Z6 1)⟩,⟨(R u4 Z973 4),(R Z4564 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z5376 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2495,Z6468,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z173 68),Z3787,Z7340,(R u68 Z173 68)⟩,⟨Z1153,(R (R (R Z4778 u14 14) u78 78) u87 87),Z1153,Z1153⟩,⟨Z2008,(R Z5653 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2738 117),Z6729,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4006 u14 14) u78 78),Z7470,(R u65 Z422 65)⟩,⟨Z1378,(R (R Z4871 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2219,Z5842,Z2219,Z2219⟩,⟨(R u57 Z2926 57),Z6914,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4252 u87 87),Z7671,(R u15 Z714 15)⟩,⟨(R u15 Z1572 15),(R (R Z5198 u87 87) u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6164,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,Z7229,(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z4622,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z5443,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2576,Z6538,Z2576,Z2576⟩⟩,⟨⟨(R Z249 u14 14),Z3833,Z7384,(R Z249 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z4799 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u56 Z2033 56),Z5687,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6781,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z493,(R (R Z4029 u14 14) u78 78),Z7514,Z493⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z4897 u14 14) u78 78),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R Z2268 u60 60),Z5984,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3010 57),Z6935,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,(R Z4330 u106 106),Z7738,Z758⟩,⟨(R u96 Z1649 96),(R Z5233 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2418,Z6238,Z2418,Z2418⟩,⟨Z3422,Z7053,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,Z7254,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,Z4686,Z1084,Z1084⟩,⟨Z1945,Z5482,Z1945,Z1945⟩,⟨Z2639,Z6614,Z2639,Z2639⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3879,Z7417,(R (R Z332 u79 79) u87 87)⟩,⟨Z1305,(R (R Z4819 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨Z2806,Z6853,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),Z4145,Z7569,(R u4 Z561 4)⟩,⟨Z1487,Z5083,Z1487,Z1487⟩,⟨Z2322,Z6050,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6967,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,(R Z4382 u106 106),Z7782,Z885⟩,⟨Z1734,(R (R Z5276 u87 87) u106 106),Z1734,Z1734⟩,⟨(R Z2451 u79 79),Z6330,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3505,Z7100,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,Z7284,(R u4 Z156 4)⟩,⟨Z1118,(R (R Z4759 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1972,(R Z5532 u106 106),Z1972,Z1972⟩,⟨(R u124 Z2706 124),Z6674,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z3982 u14 14) u78 78) u87 87),Z7445,(R u68 Z367 68)⟩,⟨(R Z1339 u122 122),(R (R Z4851 u14 14) u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2158,Z5795,Z2158,Z2158⟩,⟨(R u56 Z2865 56),Z6895,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z644,(R Z4209 u87 87),Z7646,Z644⟩,⟨Z1533,Z5131,Z1533,Z1533⟩,⟨Z2353,Z6110,Z2353,Z2353⟩,⟨(R u64 Z3220 64),Z6992,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z926,Z4494,Z7833,Z926⟩,⟨Z1790,Z5321,Z1790,Z1790⟩,⟨Z2467,Z6402,Z2467,Z2467⟩,⟨Z3566,Z7164,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7198,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R Z4581 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5395,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2503 u128 128),Z6480,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3799,Z7350,(R u1 Z180 1)⟩,⟨(R u56 Z1186 56),(R (R Z4784 u14 14) u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2013,Z5662,Z2013,Z2013⟩,⟨(R u117 Z2742 117),Z6741,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4011 u14 14) u78 78) u106 106),Z7475,(R u65 Z430 65)⟩,⟨(R Z1391 u123 123),(R (R Z4877 u14 14) u78 78),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2228,Z5855,Z2228,Z2228⟩,⟨(R u121 Z2939 121),Z6920,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4273 u106 106),Z7682,(R u15 Z718 15)⟩,⟨(R u96 Z1586 96),(R Z5208 u87 87),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2403,Z6186,Z2403,Z2403⟩,⟨Z3359,Z7031,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7235,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z4630,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5448,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2584,Z6554,Z2584,Z2584⟩⟩,⟨⟨Z264,Z3840,Z7389,Z264⟩,⟨(R u121 Z1276 121),(R (R Z4804 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,Z5693,Z2058,Z2058⟩,⟨(R u53 Z2759 53),Z6789,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4044 u14 14) u78 78),Z7525,(R Z540 u79 79)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5059 u87 87),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u124 Z2278 124),Z6002,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z3014 57),Z6940,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4342,Z7751,(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5249 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2428,Z6270,Z2428,Z2428⟩,⟨Z3465,Z7071,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,Z7261,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨Z1950,Z5493,Z1950,Z1950⟩,⟨(R Z2661 u123 123),Z6630,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,Z7426,(R u4 Z339 4)⟩,⟨Z1312,(R (R Z4825 u14 14) u78 78),Z1312,Z1312⟩,⟨(R u121 Z2121 121),Z5745,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6875,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u68 Z577 68),Z4165,Z7599,(R u68 Z577 68)⟩,⟨Z1498,Z5090,Z1498,Z1498⟩,⟨Z2332,Z6062,Z2332,Z2332⟩,⟨Z3158,Z6973,Z3158,Z3158⟩⟩,⟨⟨Z895,Z4397,Z7787,Z895⟩,⟨Z1750,(R Z5286 u87 87),Z1750,Z1750⟩,⟨Z2455,Z6342,Z2455,Z2455⟩,⟨Z3534,Z7122,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,Z7297,(R u68 Z161 68)⟩,⟨Z1124,(R (R Z4763 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1976,(R Z5544 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2723 53),Z6690,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3987 u14 14) u78 78),Z7451,(R u68 Z377 68)⟩,⟨Z1347,(R (R Z4857 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6902,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4217 u87 87),Z7653,(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1541 96),(R Z5155 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2360,Z6126,Z2360,Z2360⟩,⟨(R (R Z3258 u123 123) u128 128),Z6999,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z940,(R Z4514 u106 106),Z7840,Z940⟩,⟨Z1813,(R Z5330 u106 106),Z1813,Z1813⟩,⟨(R u64 Z2471 64),Z6414,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3574,Z7176,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z7205,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z4589,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5410,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6494,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3806,Z7364,(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2024,(R Z5670 u106 106),Z2024,Z2024⟩,⟨(R u117 Z2747 117),Z6749,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4017 u14 14) u78 78),Z7480,(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),(R (R Z4883 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2239 u123 123),Z5954,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2944 121),Z6924,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4289,Z7699,(R u15 Z722 15)⟩,⟨(R u96 Z1634 96),(R Z5216 u87 87),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u15 Z2410 15),Z6206,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3378,Z7039,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,Z7242,(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),Z4650,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5463,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2607 u122 122),Z6578,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z279 u78 78),Z3866,Z7400,(R Z279 u78 78)⟩,⟨Z1282,(R (R Z4808 u14 14) u78 78),Z1282,Z1282⟩,⟨Z2067,(R Z5708 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2763 53),Z6800,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4048 u14 14) u78 78),Z7540,(R Z545 u79 79)⟩,⟨Z1470,(R Z5072 u87 87),Z1470,Z1470⟩,⟨Z2295,Z6018,Z2295,Z2295⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z6949,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4361,Z7760,(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5257 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,Z6298,Z2433,Z2433⟩,⟨Z3472,Z7079,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3724,Z7270,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z4732,Z1101,Z1101⟩,⟨Z1961,Z5502,Z1961,Z1961⟩,⟨(R u56 Z2667 56),Z6646,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u4 Z346 4),Z3889,Z7431,(R u4 Z346 4)⟩,⟨Z1319,(R (R Z4841 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u121 Z2128 121),(R Z5761 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2820 53),Z6885,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4185,Z7606,(R u68 Z586 68)⟩,⟨Z1507,Z5103,Z1507,Z1507⟩,⟨Z2344,Z6077,Z2344,Z2344⟩,⟨Z3183,Z6978,Z3183,Z3183⟩⟩,⟨⟨Z908,(R Z4473 u106 106),Z7805,Z908⟩,⟨(R Z1763 u106 106),(R Z5297 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2459,Z6362,Z2459,Z2459⟩,⟨Z3542,Z7137,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,Z7303,(R u68 Z165 68)⟩,⟨Z1128,(R (R (R Z4769 u14 14) u78 78) u87 87),Z1128,Z1128⟩,⟨Z1986,Z5557,Z1986,Z1986⟩,⟨(R u53 Z2727 53),Z6704,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z387,(R (R Z3993 u14 14) u78 78),Z7457,Z387⟩,⟨Z1358,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1358,Z1358⟩,⟨Z2196,Z5822,Z2196,Z2196⟩,⟨(R u56 Z2882 56),Z6906,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4226 u87 87),Z7657,(R u15 Z706 15)⟩,⟨Z1564,Z5170,Z1564,Z1564⟩,⟨Z2376,Z6138,Z2376,Z2376⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7006,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z952,Z4529,Z952,Z952⟩,⟨Z1817,(R Z5353 u106 106),Z1817,Z1817⟩,⟨Z2481,Z6430,Z2481,Z2481⟩,⟨Z3581,Z7181,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7220,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R Z5421 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6518,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3827,Z7368,(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),(R (R Z4793 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2028,Z5679,Z2028,Z2028⟩,⟨(R u117 Z2751 117),Z6760,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4025 u14 14) u78 78),Z7501,(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1421 96),(R (R Z4889 u14 14) u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2243,Z5970,Z2243,Z2243⟩,⟨(R u57 Z2953 57),Z6929,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4322,Z7724,(R u15 Z728 15)⟩,⟨(R u96 Z1640 96),(R (R Z5225 u87 87) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2414 15),Z6221,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3413,Z7044,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3690,Z7250,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u87 87),Z4672,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨(R Z2611 u122 122),Z6605,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u15 Z301 15),Z3875,Z7408,(R u15 Z301 15)⟩,⟨Z1294,(R (R Z4815 u14 14) u78 78),Z1294,Z1294⟩,⟨(R Z2079 u120 120),Z5723,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2787 117),Z6825,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4127,Z7554,(R u4 Z554 4)⟩,⟨Z1476,(R Z5078 u106 106),Z1476,Z1476⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6957,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,Z4373,Z7772,Z859⟩,⟨Z1706,(R Z5267 u87 87),Z1706,Z1706⟩,⟨Z2441,Z6310,Z2441,Z2441⟩,⟨Z3493,Z7087,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3729,Z7279,(R u4 Z151 4)⟩,⟨Z1113,(R (R Z4754 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1968,Z5524,Z1968,Z1968⟩,⟨(R Z2690 u60 60),Z6658,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3966,Z7438,(R u4 Z353 4)⟩,⟨Z1331,(R (R Z4847 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2149,(R Z5781 u106 106),Z2149,Z2149⟩,⟨(R u117 Z2844 117),Z6890,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4194 u87 87),Z7634,(R u68 Z592 68)⟩,⟨(R u96 Z1527 96),Z5108,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2348,Z6086,Z2348,Z2348⟩,⟨(R (R Z3207 u122 122) u128 128),Z6983,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z915,Z4482,Z7815,Z915⟩,⟨Z1782,(R Z5312 u87 87),Z1782,Z1782⟩,⟨Z2463,Z6378,Z2463,Z2463⟩,⟨Z3548,Z7146,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,Z7333,(R u68 Z169 68)⟩,⟨Z1139,(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),Z1139,Z1139⟩,⟨Z2002,Z5570,Z2002,Z2002⟩,⟨(R u53 Z2732 53),Z6717,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4002 u14 14) u78 78),Z7464,(R u1 Z398 1)⟩,⟨Z1367,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1367,Z1367⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,⟨(R u57 Z2918 57),Z6910,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4245 u87 87),Z7663,(R u15 Z710 15)⟩,⟨Z1568,Z5185,Z1568,Z1568⟩,⟨(R Z2395 u106 106),Z6150,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3331,Z7019,Z3331,Z3331⟩⟩,⟨⟨Z967,(R Z4553 u106 106),Z967,Z967⟩,⟨(R u4 Z1827 4),Z5361,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2487,Z6457,Z2487,Z2487⟩,⟨Z3586,Z7185,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z7193,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R Z4565 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z5380 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2498,Z6470,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z174 68),Z3789,Z7341,(R u68 Z174 68)⟩,⟨Z1154,(R (R (R Z4779 u14 14) u78 78) u87 87),Z1154,Z1154⟩,⟨Z2009,Z5656,Z2009,Z2009⟩,⟨(R u117 Z2739 117),Z6733,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4008 u14 14) u78 78),Z7471,(R u65 Z424 65)⟩,⟨Z1379,(R (R Z4874 u14 14) u78 78),Z1379,Z1379⟩,⟨Z2220,Z5845,Z2220,Z2220⟩,⟨(R u57 Z2927 57),Z6915,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4265,Z7674,(R u15 Z715 15)⟩,⟨(R u15 Z1573 15),(R Z5200 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6170,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3352,Z7025,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,Z7230,(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z4624,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),Z5445,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2581,Z6542,Z2581,Z2581⟩⟩,⟨⟨(R Z250 u14 14),Z3835,Z7385,(R Z250 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z4801 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u56 Z2038 56),Z5688,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6783,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4030 u14 14) u78 78),Z7516,(R u15 Z512 15)⟩,⟨(R u124 Z1435 124),(R (R Z4903 u14 14) u78 78),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2273,Z5986,Z2273,Z2273⟩,⟨(R u57 Z3011 57),Z6936,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4333,Z7742,(R (R Z784 u14 14) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5234 u87 87),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u15 Z2419 15),Z6246,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3424,Z7062,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,Z7257,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,Z4689,Z1087,Z1087⟩,⟨Z1946,Z5486,Z1946,Z1946⟩,⟨Z2645,Z6618,Z2645,Z2645⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3880,Z7420,(R (R Z333 u79 79) u87 87)⟩,⟨Z1308,(R (R Z4820 u14 14) u78 78),Z1308,Z1308⟩,⟨(R u57 Z2086 57),Z5733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6857,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z563 4),Z4154,Z7574,(R u4 Z563 4)⟩,⟨Z1495,Z5086,Z1495,Z1495⟩,⟨Z2323,Z6054,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6968,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,Z4385,Z7783,Z887⟩,⟨Z1735,(R Z5277 u87 87),Z1735,Z1735⟩,⟨(R Z2452 u79 79),Z6334,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3528,Z7107,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,Z7287,(R u4 Z157 4)⟩,⟨Z1119,(R (R Z4760 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨(R u124 Z2707 124),Z6678,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3984 u14 14) u78 78) u87 87),Z7447,(R u68 Z371 68)⟩,⟨(R Z1340 u122 122),(R (R Z4852 u14 14) u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2160,Z5800,Z2160,Z2160⟩,⟨(R u56 Z2866 56),Z6898,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z645,(R Z4210 u87 87),Z7649,Z645⟩,⟨Z1535,Z5136,Z1535,Z1535⟩,⟨Z2354,Z6114,Z2354,Z2354⟩,⟨(R u64 Z3221 64),Z6995,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z928,Z4505,Z7834,Z928⟩,⟨Z1796,Z5325,Z1796,Z1796⟩,⟨(R u64 Z2468 64),Z6403,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3568,Z7167,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7199,(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R Z4584 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z5401,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2504 u128 128),Z6482,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u1 Z181 1),Z3801,Z7353,(R u1 Z181 1)⟩,⟨(R u56 Z1195 56),(R (R Z4785 u14 14) u78 78),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2018,(R Z5663 u106 106),Z2018,Z2018⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7476,(R u65 Z431 65)⟩,⟨(R Z1392 u123 123),(R (R Z4878 u14 14) u78 78),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2233,Z5856,Z2233,Z2233⟩,⟨(R u121 Z2940 121),Z6921,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4277,Z7683,(R u15 Z719 15)⟩,⟨Z1592,(R Z5210 u87 87),Z1592,Z1592⟩,⟨(R u15 Z2405 15),Z6190,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3373,Z7034,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,Z7236,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z4641,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z5453,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2585,Z6562,Z2585,Z2585⟩⟩,⟨⟨Z270,Z3841,Z7392,Z270⟩,⟨(R u121 Z1277 121),(R (R Z4805 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2060,Z5697,Z2060,Z2060⟩,⟨(R u53 Z2760 53),Z6790,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4045 u14 14) u78 78),Z7529,(R Z541 u79 79)⟩,⟨Z1447,(R Z5061 u87 87),Z1447,Z1447⟩,⟨(R u124 Z2285 124),Z6006,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 Z3015 57),Z6942,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4345,Z7754,(R u1 Z814 1)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5251 u87 87),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2429,Z6278,Z2429,Z2429⟩,⟨Z3467,Z7072,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z7262,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨Z1952,Z5494,Z1952,Z1952⟩,⟨(R Z2663 u123 123),Z6634,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,Z7427,(R u4 Z340 4)⟩,⟨Z1313,(R (R Z4838 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z5752,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2817 53),Z6878,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4166,Z7600,(R u68 Z580 68)⟩,⟨Z1499,(R Z5092 u106 106),Z1499,Z1499⟩,⟨Z2334,Z6065,Z2334,Z2334⟩,⟨(R u64 Z3170 64),Z6974,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z901,Z4413,Z7788,Z901⟩,⟨(R Z1760 u106 106),(R Z5290 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2456,Z6350,Z2456,Z2456⟩,⟨Z3538,Z7124,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3746,Z7298,(R u68 Z162 68)⟩,⟨Z1125,(R (R Z4766 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1977,(R Z5545 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2724 53),Z6692,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z3988 u14 14) u78 78),Z7453,(R u68 Z378 68)⟩,⟨Z1349,(R (R Z4858 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2191,Z5809,Z2191,Z2191⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6903,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4218 u87 87),Z7654,(R (R Z649 u78 78) u79 79)⟩,⟨Z1544,(R Z5156 u106 106),Z1544,Z1544⟩,⟨Z2362,Z6130,Z2362,Z2362⟩,⟨(R (R Z3259 u123 123) u128 128),Z7003,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z941,Z4517,Z7843,Z941⟩,⟨Z1814,Z5333,Z1814,Z1814⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,⟨Z3575,Z7178,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3639,Z7211,(R u1 Z17 1)⟩,⟨(R u4 Z990 4),Z4594,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5411,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6498,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3808,Z7365,(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R (R Z4790 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2025,(R Z5671 u106 106),Z2025,Z2025⟩,⟨(R u117 Z2748 117),Z6752,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4020 u14 14) u78 78),Z7483,(R Z462 u14 14)⟩,⟨(R Z1418 u60 60),(R (R Z4884 u14 14) u78 78),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2240 u123 123),Z5958,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6926,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u15 Z723 15),Z4305,Z7702,(R u15 Z723 15)⟩,⟨(R u96 Z1635 96),(R Z5220 u87 87),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u15 Z2411 15),Z6210,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3380,Z7041,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,Z7244,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z4652,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z5466 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2608 u122 122),Z6582,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z280 u78 78),Z3868,Z7401,(R Z280 u78 78)⟩,⟨Z1288,(R (R Z4811 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2071,(R Z5715 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2784 117),Z6803,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z546,(R Z4122 u87 87),Z7541,Z546⟩,⟨Z1471,Z5073,Z1471,Z1471⟩,⟨Z2299,Z6022,Z2299,Z2299⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6953,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4362,Z7763,(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5260 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,Z6302,Z2435,Z2435⟩,⟨Z3473,Z7080,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3725,Z7274,(R u4 Z148 4)⟩,⟨Z1103,(R (R (R Z4751 u14 14) u78 78) u87 87),Z1103,Z1103⟩,⟨Z1963,Z5508,Z1963,Z1963⟩,⟨Z2669,Z6648,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z347 4),Z3891,Z7432,(R u4 Z347 4)⟩,⟨Z1325,(R (R Z4842 u14 14) u78 78),Z1325,Z1325⟩,⟨(R Z2131 u106 106),(R Z5766 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2821 53),Z6886,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4189 u87 87),Z7621,(R u68 Z587 68)⟩,⟨Z1509,Z5104,Z1509,Z1509⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨Z3204,Z6979,Z3204,Z3204⟩⟩,⟨⟨Z911,(R Z4474 u106 106),Z7806,Z911⟩,⟨(R Z1764 u106 106),(R Z5302 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 Z2460 64),Z6370,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3543,Z7141,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,Z7304,(R u68 Z166 68)⟩,⟨Z1134,(R (R (R Z4770 u14 14) u78 78) u87 87),Z1134,Z1134⟩,⟨Z1995,Z5559,Z1995,Z1995⟩,⟨(R u53 Z2728 53),Z6713,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3994 u14 14) u78 78),Z7458,(R u1 Z389 1)⟩,⟨Z1363,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1363,Z1363⟩,⟨Z2198,Z5823,Z2198,Z2198⟩,⟨(R u57 Z2914 57),Z6907,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4229 u87 87),Z7658,(R u15 Z707 15)⟩,⟨(R u15 Z1565 15),Z5176,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2377,Z6140,Z2377,Z2377⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7007,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z958,Z4530,Z958,Z958⟩,⟨Z1818,Z5355,Z1818,Z1818⟩,⟨Z2482,Z6442,Z2482,Z2482⟩,⟨Z3582,Z7182,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7221,(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z4613,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z5424,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6522,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3829,Z7375,(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R (R Z4794 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2029,Z5680,Z2029,Z2029⟩,⟨(R u117 Z2752 117),Z6761,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4026 u14 14) u78 78),Z7502,(R Z490 u106 106)⟩,⟨(R u124 Z1424 124),(R (R Z4892 u14 14) u78 78),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2264,Z5974,Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6930,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4325,Z7727,(R u15 Z729 15)⟩,⟨(R u96 Z1643 96),(R Z5227 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2415,Z6222,Z2415,Z2415⟩,⟨Z3417,Z7047,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,Z7251,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z4674,Z1076,Z1076⟩,⟨Z1939,Z5479,Z1939,Z1939⟩,⟨Z2623,Z6606,Z2623,Z2623⟩⟩,⟨⟨Z304,Z3876,Z7409,Z304⟩,⟨Z1299,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1299,Z1299⟩,⟨(R Z2080 u120 120),Z5724,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2788 117),Z6836,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4130,Z7562,(R u4 Z555 4)⟩,⟨Z1479,Z5079,Z1479,Z1479⟩,⟨Z2319,Z6038,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6961,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,Z4377,Z7774,Z864⟩,⟨Z1712,(R (R Z5269 u87 87) u106 106),Z1712,Z1712⟩,⟨Z2444,Z6318,Z2444,Z2444⟩,⟨Z3495,Z7088,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3730,Z7280,(R u4 Z152 4)⟩,⟨Z1114,(R (R Z4756 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1969,Z5525,Z1969,Z1969⟩,⟨(R u124 Z2694 124),Z6660,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3977 u14 14) u78 78),Z7440,(R u68 Z361 68)⟩,⟨(R Z1336 u122 122),(R (R Z4848 u14 14) u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2151,(R Z5782 u106 106),Z2151,Z2151⟩,⟨(R u117 Z2846 117),Z6891,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z595,(R Z4197 u87 87),Z7640,Z595⟩,⟨(R u96 Z1528 96),Z5113,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2349,Z6090,Z2349,Z2349⟩,⟨(R Z3208 u128 128),Z6986,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z916,Z4486,Z7819,Z916⟩,⟨Z1787,Z5315,Z1787,Z1787⟩,⟨(R u64 Z2464 64),Z6382,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3550,Z7149,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3783,Z7334,(R u68 Z170 68)⟩,⟨Z1146,(R (R (R Z4775 u14 14) u78 78) u87 87),Z1146,Z1146⟩,⟨Z2003,Z5571,Z2003,Z2003⟩,⟨(R u53 Z2735 53),Z6719,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4003 u14 14) u78 78),Z7465,(R u65 Z415 65)⟩,⟨Z1370,(R (R Z4868 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2215,Z5831,Z2215,Z2215⟩,⟨(R u57 Z2920 57),Z6911,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4246 u87 87),Z7665,(R u15 Z711 15)⟩,⟨(R u15 Z1569 15),Z5186,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6154,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3337,Z7020,Z3337,Z3337⟩⟩,⟨⟨(R Z968 u87 87),(R Z4554 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1828 4),Z5362,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2489,Z6458,Z2489,Z2489⟩,⟨Z3589,Z7186,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7194,(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z4566 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5381 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2501 u128 128),Z6474,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z175,Z3791,Z7347,Z175⟩,⟨Z1155,(R (R (R Z4782 u14 14) u78 78) u87 87),Z1155,Z1155⟩,⟨Z2010,Z5657,Z2010,Z2010⟩,⟨(R u117 Z2740 117),Z6738,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7472,(R u65 Z427 65)⟩,⟨(R Z1389 u123 123),(R (R Z4875 u14 14) u78 78),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2222,Z5846,Z2222,Z2222⟩,⟨(R u57 Z2928 57),Z6917,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4266,Z7675,(R u15 Z716 15)⟩,⟨(R u96 Z1580 96),(R Z5206 u87 87),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2401,Z6174,Z2401,Z2401⟩,⟨Z3353,Z7027,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,Z7232,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z4625,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z5446,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2582,Z6546,Z2582,Z2582⟩⟩,⟨⟨Z251,Z3837,Z7386,Z251⟩,⟨(R u121 Z1271 121),(R (R Z4802 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u56 Z2044 56),Z5691,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6784,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z517,(R (R Z4032 u14 14) u78 78),Z7518,Z517⟩,⟨(R u124 Z1436 124),(R Z5057 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2274 124),Z5990,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3012 57),Z6937,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4334,Z7746,(R u96 Z803 96)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5247 u87 87),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u15 Z2420 15),Z6258,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3430,Z7065,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,Z7259,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z4690,Z1088,Z1088⟩,⟨Z1948,Z5487,Z1948,Z1948⟩,⟨Z2649,Z6622,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3881,Z7421,Z334⟩,⟨Z1310,(R (R Z4821 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6863,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z564 4),Z4159,Z7575,(R u4 Z564 4)⟩,⟨Z1496,Z5087,Z1496,Z1496⟩,⟨Z2325,Z6056,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6969,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,Z4386,Z7784,Z888⟩,⟨Z1736,(R Z5283 u87 87),Z1736,Z1736⟩,⟨(R Z2453 u79 79),Z6336,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3530,Z7108,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,Z7290,(R u4 Z158 4)⟩,⟨Z1120,(R (R Z4761 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1974,Z5540,Z1974,Z1974⟩,⟨(R Z2715 u120 120),Z6682,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3985 u14 14) u78 78),Z7449,(R u68 Z372 68)⟩,⟨Z1341,(R (R Z4853 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2161,Z5801,Z2161,Z2161⟩,⟨(R u64 (R u56 Z2867 56) 64),Z6899,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4213 u87 87) u106 106),Z7650,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1537 96),Z5141,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2356,Z6118,Z2356,Z2356⟩,⟨Z3237,Z6997,Z3237,Z3237⟩⟩,⟨⟨Z935,Z4506,Z7837,Z935⟩,⟨Z1802,Z5326,Z1802,Z1802⟩,⟨Z2469,Z6406,Z2469,Z2469⟩,⟨Z3569,Z7173,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7200,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4585 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5402,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2505 u128 128),Z6484,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3803,Z7356,(R u65 Z202 65)⟩,⟨(R u56 Z1198 56),(R (R Z4787 u14 14) u78 78),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2021,(R Z5664 u106 106),Z2021,Z2021⟩,⟨(R u117 Z2744 117),Z6745,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z436,(R (R Z4013 u14 14) u78 78),Z7477,Z436⟩,⟨(R Z1393 u123 123),(R (R Z4881 u14 14) u78 78),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2236 u123 123),Z5862,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2942 121),Z6922,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4281,Z7685,(R u15 Z720 15)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5212 u87 87) u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2406,Z6198,Z2406,Z2406⟩,⟨Z3375,Z7037,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7238,(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z4642,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),Z5457,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2599,Z6570,Z2599,Z2599⟩⟩,⟨⟨(R Z275 u78 78),Z3854,Z7395,(R Z275 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4806 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z5701,Z2061,Z2061⟩,⟨(R u53 Z2761 53),Z6791,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z543,(R (R Z4046 u14 14) u78 78),Z7535,Z543⟩,⟨Z1450,(R (R Z5063 u87 87) u106 106),Z1450,Z1450⟩,⟨(R u124 Z2287 124),Z6010,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3098 124),Z6943,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4346,Z7756,(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5252 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6284,Z2430,Z2430⟩,⟨Z3470,Z7076,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,Z7263,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,Z4708,Z1099,Z1099⟩,⟨Z1957,Z5498,Z1957,Z1957⟩,⟨(R Z2665 u123 123),Z6638,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,Z7428,(R u4 Z341 4)⟩,⟨Z1314,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1314,Z1314⟩,⟨(R u121 Z2125 121),(R Z5753 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2818 53),Z6881,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4170,Z7601,(R u68 Z581 68)⟩,⟨Z1500,Z5095,Z1500,Z1500⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨(R u64 Z3171 64),Z6975,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z903,Z4414,Z7791,Z903⟩,⟨Z1761,(R Z5291 u87 87),Z1761,Z1761⟩,⟨(R u64 Z2457 64),Z6354,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3539,Z7126,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,Z7299,(R u68 Z163 68)⟩,⟨Z1126,(R (R Z4767 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1982,(R Z5549 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2725 53),Z6694,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3990 u14 14) u78 78),Z7455,(R u68 Z379 68)⟩,⟨Z1350,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1350,Z1350⟩,⟨Z2194,Z5817,Z2194,Z2194⟩,⟨(R u56 Z2878 56),Z6904,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4221 u87 87),Z7655,(R Z650 u78 78)⟩,⟨(R Z1551 u78 78),Z5163,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2365,Z6133,Z2365,Z2365⟩,⟨(R (R Z3260 u123 123) u128 128),Z7004,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z942,Z4521,Z7846,Z942⟩,⟨Z1815,Z5338,Z1815,Z1815⟩,⟨(R u64 Z2473 64),Z6422,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3577,Z7179,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7212,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4597,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5417,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6502,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3809,Z7366,(R u65 Z213 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z4791 u14 14) u78 78),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2026,Z5674,Z2026,Z2026⟩,⟨(R u117 Z2749 117),Z6755,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4022 u14 14) u78 78),Z7484,(R Z466 u14 14)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z4887 u14 14) u78 78),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2241 u123 123),Z5962,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2951 57),Z6927,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4309,Z7706,(R u15 Z724 15)⟩,⟨(R u96 Z1637 96),(R Z5221 u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2412,Z6214,Z2412,Z2412⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3686,Z7245,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4666,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5467 u106 106),Z1924,Z1924⟩,⟨Z2609,Z6594,Z2609,Z2609⟩⟩,⟨⟨Z281,Z3873,Z7405,Z281⟩,⟨Z1291,(R (R Z4812 u14 14) u78 78),Z1291,Z1291⟩,⟨(R Z2077 u120 120),Z5719,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2785 117),Z6821,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4125,Z7542,(R u4 Z548 4)⟩,⟨Z1472,Z5074,Z1472,Z1472⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6955,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4365,Z7770,(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5263 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,Z6304,Z2438,Z2438⟩,⟨Z3489,Z7083,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3726,Z7276,(R u4 Z149 4)⟩,⟨Z1105,(R (R Z4752 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1964,Z5521,Z1964,Z1964⟩,⟨(R u56 Z2678 56),Z6653,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3906 u87 87),Z7434,(R u4 Z351 4)⟩,⟨Z1326,(R (R Z4843 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2140,(R Z5772 u106 106),Z2140,Z2140⟩,⟨(R u53 Z2822 53),Z6888,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4190 u87 87),Z7630,(R u68 Z589 68)⟩,⟨Z1518,(R Z5105 u106 106),Z1518,Z1518⟩,⟨Z2346,Z6079,Z2346,Z2346⟩,⟨(R (R Z3205 u122 122) u128 128),Z6980,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z913,Z4478,Z7809,Z913⟩,⟨Z1765,(R Z5305 u87 87),Z1765,Z1765⟩,⟨Z2461,Z6371,Z2461,Z2461⟩,⟨Z3546,Z7142,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,Z7305,(R u68 Z167 68)⟩,⟨Z1135,(R (R (R Z4772 u14 14) u78 78) u87 87),Z1135,Z1135⟩,⟨Z1998,Z5560,Z1998,Z1998⟩,⟨(R u53 Z2729 53),Z6715,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3996 u14 14) u78 78),Z7461,(R u1 Z392 1)⟩,⟨Z1364,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1364,Z1364⟩,⟨Z2207,Z5826,Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z6908,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4230 u87 87),Z7660,(R u15 Z708 15)⟩,⟨Z1566,Z5177,Z1566,Z1566⟩,⟨Z2382,Z6145,Z2382,Z2382⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7010,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R Z964 u87 87),Z4545,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1822 4),Z5356,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2484,Z6450,Z2484,Z2484⟩,⟨Z3583,Z7183,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7223,(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z4614,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5429,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2560,Z6526,Z2560,Z2560⟩⟩,⟨⟨Z225,Z3830,Z7380,Z225⟩,⟨(R u57 Z1248 57),(R (R Z4797 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z5681,Z2030,Z2030⟩,⟨Z2753,Z6764,Z2753,Z2753⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4027 u14 14) u78 78),Z7504,(R (R Z491 u78 78) u106 106)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R (R Z4893 u14 14) u78 78),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R Z2266 u60 60),Z5978,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z2955 57),Z6933,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4326,Z7728,(R u15 Z730 15)⟩,⟨(R u96 Z1644 96),(R Z5228 u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2416 15),Z6226,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3418,Z7049,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3707,Z7252,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,Z4676,Z1081,Z1081⟩,⟨Z1942,Z5480,Z1942,Z1942⟩,⟨Z2634,Z6607,Z2634,Z2634⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3877,Z7414,(R (R Z328 u79 79) u87 87)⟩,⟨Z1300,(R (R Z4817 u14 14) u78 78),Z1300,Z1300⟩,⟨(R Z2081 u120 120),Z5725,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2789 117),Z6842,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4133,Z7564,(R u4 Z557 4)⟩,⟨Z1481,Z5080,Z1481,Z1481⟩,⟨Z2320,Z6042,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6962,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z879,Z4378,Z7776,Z879⟩,⟨Z1723,(R (R Z5270 u87 87) u106 106),Z1723,Z1723⟩,⟨(R Z2449 u79 79),Z6322,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3498,Z7089,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,Z7281,(R u4 Z153 4)⟩,⟨Z1115,(R (R Z4757 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1970,Z5526,Z1970,Z1970⟩,⟨(R u124 Z2700 124),Z6662,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3978 u14 14) u78 78),Z7441,(R u68 Z365 68)⟩,⟨(R Z1337 u122 122),(R (R (R Z4849 u14 14) u78 78) u106 106),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2154,Z5789,Z2154,Z2154⟩,⟨(R (R Z2857 u87 87) u120 120),Z6892,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨Z599,(R Z4198 u87 87),Z7643,Z599⟩,⟨(R u96 Z1530 96),Z5114,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2350,Z6094,Z2350,Z2350⟩,⟨Z3211,Z6989,Z3211,Z3211⟩⟩,⟨⟨Z917,Z4489,Z7821,Z917⟩,⟨Z1788,(R Z5317 u106 106),Z1788,Z1788⟩,⟨Z2465,Z6386,Z2465,Z2465⟩,⟨Z3563,Z7152,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,Z7337,(R u68 Z171 68)⟩,⟨Z1150,(R (R (R Z4776 u14 14) u78 78) u87 87),Z1150,Z1150⟩,⟨Z2004,Z5576,Z2004,Z2004⟩,⟨(R u53 Z2736 53),Z6725,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4004 u14 14) u78 78),Z7466,(R u65 Z418 65)⟩,⟨Z1373,(R (R Z4869 u14 14) u78 78),Z1373,Z1373⟩,⟨Z2216,Z5837,Z2216,Z2216⟩,⟨(R u57 Z2921 57),Z6912,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4249 u87 87),Z7667,(R u15 Z712 15)⟩,⟨(R u15 Z1570 15),Z5192,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6158,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3339,Z7022,Z3339,Z3339⟩⟩,⟨⟨(R Z969 u87 87),(R Z4557 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1831 4),Z5368,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2491,Z6462,Z2491,Z2491⟩,⟨Z3591,Z7190,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34554 ok34554)
