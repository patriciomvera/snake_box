import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s23285 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 113261375242286) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 1080981566367072342) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 6493974574551758274586) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1859795)) (node (node (lf 11476787339) (lf 125358956118106) (lf 11476787339) (lf 11476787339)) (node (lf 1107986675349635222) (lf 1022439171136667668) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139103322218701) (lf 8191291221909447508030) (lf 139103322218701) (lf 139103322218701)) (lf 3227913)) (node (node (lf 10182981044251920580612) (lf 918829989548884014) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7896134315035445444742) (lf 1022439172344627238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 827491) (lf 3318163)) (node (node (lf 2617548835) (lf 7896134317226884448332) (lf 2617548835) (lf 2617548835)) (node (lf 52232238784583) (lf 6789122472035066576908) (lf 52232238784583) (lf 52232238784583)) (lf 7584194637) (lf 2064391))) (node (node (node (lf 1335443) (lf 2064564) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 1144039658134372452) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631447) (lf 6789140497428692369440) (lf 122609976631447) (lf 122609976631447)) (lf 8523800663)) (node (node (lf 9961593089371192508422) (lf 131956831289446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8523341871) (lf 1022408385213284378) (lf 8523341871) (lf 8523341871)) (lf 69825364451407) (lf 3178789)) (node (node (lf 2214797335) (lf 927853685504589900) (lf 2214797335) (lf 2214797335)) (node (lf 13490512069) (lf 1022424880303865918) (lf 13490512069) (lf 13490512069)) (lf 9003074083391570215076) (lf 3457387)) (node (node (lf 8412526040113556504708) (lf 1144026463994839116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8191291231262545068174) (lf 8559982882616152113166) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584210991) (lf 125356405981191))) (node (node (node (lf 1171591) (lf 117661435084876) (lf 1171591) (lf 1171591)) (node (lf 1080961229026328744) (lf 1022435872064864268) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103972048106303450790821912) (lf 7969849211738563002400) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1007707)) (node (node (lf 5435957261) (lf 119858848432218) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 1022418281220735008) (lf 4765294659) (lf 4765294659)) (lf 1144037465621446862) (lf 3195205)) (node (node (lf 12416458905) (lf 138552827871318) (lf 12416458905) (lf 12416458905)) (node (lf 13758980291) (lf 1130522267685158992) (lf 13758980291) (lf 13758980291)) (lf 62129454243913) (lf 3359103)) (node (node (lf 3288670245) (lf 8855464089352839921742) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 6493947549655459119124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9372026984762097385646) (lf 1080981567373705302))) (node (node (node (lf 1646725) (lf 14362001492) (lf 1646725) (lf 1646725)) (node (lf 134702591025301) (lf 124809334865934) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350227) (lf 7969822198936891752496) (lf 122610379350227) (lf 122610379350227)) (lf 17114718431)) (node (node (lf 1543675923) (lf 1008926174841929818) (lf 1543675923) (lf 1543675923)) (node (lf 918844288368394372) (lf 1022425978070679588) (lf 918844288368394372) (lf 918844288368394372)) (lf 15101321433) (lf 3342673)) (node (node (lf 221197) (lf 131953475911792) (lf 221197) (lf 221197)) (node (lf 112713566560397) (lf 6789068428839538032652) (lf 112713566560397) (lf 112713566560397)) (lf 109412288176133264657432618) (lf 1089620)) (node (node (lf 1400875) (lf 1080990361923141716) (lf 1400875) (lf 1400875)) (node (lf 8855378520966094717072) (lf 7969849205141493235732) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8892402629997261095088) (lf 138553901228134)))) (node (node (node (node (lf 286739) (lf 16912859182) (lf 286739) (lf 286739)) (node (lf 1062946280693907596) (lf 9371954915616207143002) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 8191075029336124031002) (lf 52232775720983) (lf 52232775720983)) (lf 2007157)) (node (node (lf 7453250302387237781643) (lf 139652607492186) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405189058262794264) (lf 1022413882503069718) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1135030266232520908) (lf 8191327254005001420868) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3244301)) (node (node (lf 98966046916740) (lf 1135020367472607278) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466157489704943750) (lf 1022424879364341808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859779) (lf 3473761)) (node (node (lf 8338730055520019054755) (lf 112158239785036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100949364644900102929465414) (lf 990879888347234316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175177933) (lf 12081004677))) (node (node (node (lf 106501) (lf 1523796) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 1022395190134030348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 7674638256163890004000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089207)) (node (node (lf 783705509597364358) (lf 16913399920) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 17114325167) (lf 1022425977399590938) (lf 17114325167) (lf 17114325167)) (lf 123710025195727) (lf 3326245)) (node (node (lf 3825410069) (lf 1080976072835465292) (lf 3825410069) (lf 3825410069)) (node (lf 14027399365) (lf 1022435875822960708) (lf 14027399365) (lf 14027399365)) (lf 108203214782563847118798886) (lf 3457393)) (node (node (lf 10847144904496058220550) (lf 8265105228598277226574) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 7969714093854136991758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523735119) (lf 131953878671472))) (node (node (node (lf 204817) (lf 13691191372) (lf 204817) (lf 204817)) (node (lf 1482931) (lf 1022398488803180558) (lf 1482931) (lf 1482931)) (node (lf 123159866687688) (lf 7674737335355692335136) (lf 123159866687688) (lf 123159866687688)) (lf 2056379)) (node (node (lf 9731956877) (lf 12081004664) (lf 9731956877) (lf 9731956877)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (lf 53332690018337) (lf 3162439)) (node (node (lf 120409073868947) (lf 1144034164200161370) (lf 120409073868947) (lf 120409073868947)) (node (lf 14698537163) (lf 1044959922079203408) (lf 14698537163) (lf 14698537163)) (lf 108807751488355205353373736) (lf 3473791)) (node (node (lf 7046832169) (lf 1144027563506466894) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573321) (lf 8191048004439824875540) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488510992432) (lf 1035947770123173978))) (node (node (node (lf 1384601) (lf 16107044948) (lf 1384601) (lf 1384601)) (node (lf 1098977826827436180) (lf 1022401787740766228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733373595) (lf 990899681972748336) (lf 121510733373595) (lf 121510733373595)) (lf 17114833137)) (node (node (lf 10134659219) (lf 1080989266438127716) (lf 10134659219) (lf 10134659219)) (node (lf 1026932878649892996) (lf 124809335046180) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15101321377) (lf 3490133)) (node (node (lf 172045) (lf 1026933977221201998) (lf 172045) (lf 172045)) (node (lf 121510062301325) (lf 990873291277369356) (lf 121510062301325) (lf 121510062301325)) (lf 1941675) (lf 14362402902)) (node (node (lf 11611234443) (lf 8265123247394833252438) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 990910675210141716) (lf 1728595) (lf 1728595)) (lf 2023669) (lf 13691617356)))) (node (node (node (node (lf 1204357) (lf 13825900622) (lf 1204357) (lf 1204357)) (node (lf 34637904994343) (lf 8855464099248444571744) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038939215151126) (lf 990899680496353306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980549861)) (node (node (lf 112711552835723) (lf 15033368672) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015911276699) (lf 1022431474689376278) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 8191327255104513048646) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 10256777027746147745798) (lf 1135026964542472238) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5973286983) (lf 1130522265537675312) (lf 5973286983) (lf 5973286983)) (lf 107598678076773038304280644) (lf 3424613)) (node (node (lf 10773348921001831055364) (lf 8486529206778466173004) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858267791) (lf 990899679556829196) (lf 114912858267791) (lf 114912858267791)) (lf 15906676909) (lf 123156846141536))) (node (node (node (lf 1155205) (lf 15302344804) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 1022405085738827788) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8560081971703559094304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440295513)) (node (node (lf 927837190347636870) (lf 17047715966) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 516129) (lf 138003474497562) (lf 516129) (lf 516129)) (lf 122610245099727) (lf 3260711)) (node (node (lf 5973155865) (lf 1080977172347093070) (lf 5973155865) (lf 5973155865)) (node (lf 15638077641) (lf 1130525565414785092) (lf 15638077641) (lf 15638077641)) (lf 9076870068535266394278) (lf 3375481)) (node (node (lf 15503515811) (lf 1135024767666667598) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192783) (lf 990906276760911886) (lf 62128917192783) (lf 62128917192783)) (lf 16175194319) (lf 138552156397644))) (node (node (node (lf 79791760605869320014184452) (lf 117661569302606) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1532083) (lf 1022407284896333838) (lf 1532083) (lf 1532083)) (node (lf 1008925627905540248) (lf 8191291205416773091360) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2089087)) (node (node (lf 10805715085) (lf 117659287601236) (lf 10805715085) (lf 10805715085)) (node (lf 55531042021443) (lf 124809335013408) (lf 55531042021443) (lf 55531042021443)) (lf 1585320401457315872) (lf 3293511)) (node (node (lf 119859250946194) (lf 123157382889568) (lf 119859250946194) (lf 119859250946194)) (node (lf 8043708269824413548682) (lf 1130531064315183192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8855486620552901755048) (lf 11678031918)) (node (node (lf 12416524455) (lf 117655797940308) (lf 12416524455) (lf 12416524455)) (node (lf 132505178579145) (lf 7010483405318030360596) (lf 132505178579145) (lf 132505178579145)) (lf 16175194321) (lf 1144034161180262490))) (node (node (node (lf 1138699) (lf 119861129461846) (lf 1138699) (lf 1138699)) (node (lf 12819308695) (lf 1022413882368851988) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956933029675210) (lf 999920075367235632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17047716080)) (node (node (lf 10403111059) (lf 138554572636272) (lf 10403111059) (lf 10403111059)) (node (lf 98531217785703672605851654) (lf 1130500274633703462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15101305041) (lf 3277145)) (node (node (lf 794657) (lf 117660227403862) (lf 794657) (lf 794657)) (node (lf 130306960629901) (lf 990874390789013516) (lf 130306960629901) (lf 130306960629901)) (lf 1859787) (lf 15301927012)) (node (node (lf 12550758563) (lf 8412724221582542372950) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 7305604289999667413014) (lf 14698602707) (lf 14698602707)) (lf 2007219) (lf 14631141466)))) (node (node (node (node (lf 1597575) (lf 15033860192) (lf 1597575) (lf 1597575)) (node (lf 97318524510351) (lf 1035953266674679908) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804653084887) (lf 8560226083593100328986) (lf 135804653084887) (lf 135804653084887)) (lf 8523817079)) (node (node (lf 918828891447050372) (lf 131956697071716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004372998078618) (lf 1022439171270885398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 8191327260602071187536) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 14429642899) (lf 9371981913024715604014) (lf 14429642899) (lf 14429642899)) (node (lf 7047028805) (lf 1022424879901212728) (lf 7047028805) (lf 7047028805)) (lf 128108474179749) (lf 3424615)) (node (node (lf 125906229502117) (lf 8855473095452583051340) (lf 125906229502117) (lf 125906229502117)) (node (lf 122609439694991) (lf 8560262104693537964044) (lf 122609439694991) (lf 122609439694991)) (lf 1957999) (lf 16912842885))) (node (node (node (lf 122887) (lf 2064570) (lf 122887) (lf 122887)) (node (lf 132503030849709) (lf 1022418279878557708) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 990893083829141536) (lf 66526963769431) (lf 66526963769431)) (lf 13872496543863466164280)) (node (node (lf 3288473615) (lf 1008901985586118702) (lf 3288473615) (lf 3288473615)) (node (lf 401441) (lf 1022408385615937568) (lf 401441) (lf 401441)) (lf 9371954918371161194702) (lf 3277113)) (node (node (lf 14563877015) (lf 139650057355348) (lf 14563877015) (lf 14563877015)) (node (lf 5302231115) (lf 124809335324742) (lf 5302231115) (lf 5302231115)) (lf 62129454243941) (lf 3473785)) (node (node (lf 2751782949) (lf 1135026966689955918) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461298487368) (lf 8560289127390813863950) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16040911023) (lf 1008923973335646294))) (node (node (node (lf 1646727) (lf 131955220676686) (lf 1646727) (lf 1646727)) (node (lf 12550824083) (lf 1022424877082640398) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 8560262115688654241824) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 14093884496544365527102)) (node (node (lf 14027071633) (lf 1008923975818674262) (lf 14027071633) (lf 14027071633)) (node (lf 97926681115941660810297348) (lf 1022408385884373028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 123710025212113) (lf 3440975)) (node (node (lf 2214813709) (lf 125356406145124) (lf 2214813709) (lf 2214813709)) (node (lf 12249124497688531386380) (lf 7969633027961332547596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 909421) (lf 1523847)) (node (node (lf 15637749925) (lf 1144037459110920276) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353737) (lf 8191075026037589147668) (lf 132506252353737) (lf 132506252353737)) (lf 16175145169) (lf 1144037459715145824))) (node (node (node (lf 10403029131) (lf 14362280022) (lf 10403029131) (lf 10403029131)) (node (lf 16577454247) (lf 1022431474555158548) (lf 16577454247) (lf 16577454247)) (node (lf 9224371956382669815962) (lf 8191291218610912624696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3416479)) (node (node (lf 14161240211) (lf 1026919682764734510) (lf 14161240211) (lf 14161240211)) (node (lf 118211393151171) (lf 1022431475763118118) (lf 118211393151171) (lf 118211393151171)) (lf 123709622460577) (lf 3440987)) (node (node (lf 15033704592) (lf 1035951072080609376) (lf 15033704592) (lf 15033704592)) (node (lf 8707854109071898132620) (lf 990876589812301836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1663147) (lf 1089656)) (node (node (lf 95119232770189) (lf 1026938370838528086) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 7969714098252183502870) (lf 14698569875) (lf 14698569875)) (lf 2023603) (lf 1409144))))) (node (node (node (node (node (lf 548869) (lf 11677630510) (lf 548869) (lf 548869)) (node (lf 792728653582860428) (lf 138552827379798) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308434414017740820) (lf 7674566195271317061658) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1859763)) (node (node (lf 13624270987) (lf 131956025983066) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287171734) (lf 1044959918052671508) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1135030266232520908) (lf 990910678028714046) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3260681)) (node (node (lf 810731505810817156) (lf 1135019267960963118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486430125394151096454) (lf 1044959919260631078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 843875) (lf 3375457)) (node (node (lf 11208532131) (lf 1008918473160163404) (lf 11208532131) (lf 11208532131)) (node (lf 44535523106831) (lf 7010483400919983849484) (lf 44535523106831) (lf 44535523106831)) (lf 7315693645) (lf 2064519))) (node (node (node (lf 1597587) (lf 17047126142) (lf 1597587) (lf 1597587)) (node (lf 105015105904807) (lf 1135039062928654438) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804653068487) (lf 7969741125347505913888) (lf 135804653068487) (lf 135804653068487)) (lf 7986798679)) (node (node (lf 9961593105863934074886) (lf 15436021862) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12819325103) (lf 1022413882771505178) (lf 12819325103) (lf 12819325103)) (lf 69825364418639) (lf 3195173)) (node (node (lf 3825410071) (lf 981896881033134156) (lf 3825410071) (lf 3825410071)) (node (lf 14027399367) (lf 1022431477373730878) (lf 14027399367) (lf 14027399367)) (lf 1892455) (lf 3285391)) (node (node (lf 1368103) (lf 963883575726997582) (lf 1368103) (lf 1368103)) (node (lf 8781587041621250719886) (lf 6789122473134578204686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523735143) (lf 16912908421))) (node (node (node (lf 1237127) (lf 123158993305676) (lf 1237127) (lf 1237127)) (node (lf 1080961229026328720) (lf 124809334849548) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103972048137830297584074776) (lf 990896382364074016) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072827)) (node (node (lf 3288604689) (lf 123157383315552) (lf 3288604689) (lf 3288604689)) (node (lf 13356277955) (lf 828750300621242400) (lf 13356277955) (lf 13356277955)) (lf 1144036915530088654) (lf 3227973)) (node (node (lf 14563942553) (lf 1008926175378800730) (lf 14563942553) (lf 14563942553)) (node (lf 14698520779) (lf 124809335406672) (lf 14698520779) (lf 14698520779)) (lf 66528037642341) (lf 3383707)) (node (node (lf 3825541157) (lf 1026933972792016974) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461164236816) (lf 7674539170375017906196) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1974385) (lf 117655797940229))) (node (node (node (lf 1253521) (lf 14630469716) (lf 1253521) (lf 1253521)) (node (lf 1098979476296319140) (lf 1022439170734014478) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350219) (lf 990893084902883376) (lf 122610379350219) (lf 122610379350219)) (lf 17114718399)) (node (node (lf 1812127763) (lf 1080983768879988826) (lf 1812127763) (lf 1812127763)) (node (lf 8412634141899923931268) (lf 1022431475628900388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123710025179297) (lf 3391829)) (node (node (lf 2214764557) (lf 139650057355384) (lf 2214764557) (lf 2214764557)) (node (lf 121509793849485) (lf 7010429357724455305228) (lf 121509793849485) (lf 121509793849485)) (lf 1958125) (lf 1106004)) (node (node (lf 11745468587) (lf 126451891093588) (lf 11745468587) (lf 11745468587)) (node (lf 8855446076609906966672) (lf 990899680093700116) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974965) (lf 11678351406)))) (node (node (node (node (lf 548883) (lf 139649654702126) (lf 548883) (lf 548883)) (node (lf 1062944631225090188) (lf 9371972930014716657754) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 8560009910810986151962) (lf 48934106488855) (lf 48934106488855)) (lf 8121131109)) (node (node (lf 1155085) (lf 125359358771296) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 1022424877619511318) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 999920076709412932) (lf 138553297944780) (lf 138553297944780)) (lf 3162383)) (node (node (lf 98966248267908) (lf 95665565368366) (lf 98966248267908) (lf 98966248267908)) (node (lf 1646665) (lf 1022425978875985968) (lf 1646665) (lf 1646665)) (lf 1859747) (lf 3490145)) (node (node (lf 1351717) (lf 1144026463994544204) (lf 1351717) (lf 1351717)) (node (lf 122609573945547) (lf 8191075021639542636556) (lf 122609573945547) (lf 122609573945547)) (lf 16175177901) (lf 119858311241818))) (node (node (node (lf 172037) (lf 14362820694) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 1022398488668962828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 7969786161343779700768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975)) (node (node (lf 927820697673220230) (lf 139654083887216) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 139650796044462) (lf 1022431474957811738) (lf 139650796044462) (lf 139650796044462)) (lf 123710025162959) (lf 3162407)) (node (node (lf 5972893717) (lf 1144026467618766924) (lf 5972893717) (lf 5972893717)) (node (lf 14564270277) (lf 1130522266879852612) (lf 14564270277) (lf 14564270277)) (lf 135805324288199) (lf 3482023)) (node (node (lf 10847144907794660253702) (lf 8412679181188222074958) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 8191075022739054264334) (lf 1712209) (lf 1712209)) (lf 8523735087) (lf 12483338360))) (node (node (node (lf 335889) (lf 16913104972) (lf 335889) (lf 335889)) (node (lf 12550840499) (lf 1022399588314824718) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905540248) (lf 8191246169420499304480) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16980549853)) (node (node (lf 10805715087) (lf 139650057732222) (lf 10805715087) (lf 10805715087)) (node (lf 14161633475) (lf 1022431475360464928) (lf 14161633475) (lf 14161633475)) (lf 53332689952801) (lf 3211591)) (node (node (lf 120409073868939) (lf 1026943872423198816) (lf 120409073868939) (lf 120409073868939)) (node (lf 13893197963) (lf 124809335472216) (lf 13893197963) (lf 13893197963)) (lf 132506789404901) (lf 3506559)) (node (node (lf 7046897705) (lf 1008923970718318676) (lf 7046897705) (lf 7046897705)) (node (lf 132505178595529) (lf 8559982885914686996500) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510795824) (lf 1080983766396960858))) (node (node (node (lf 1646745) (lf 983124) (lf 1646745) (lf 1646745)) (node (lf 12819308723) (lf 1022405086275698708) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066907) (lf 990900781484392496) (lf 122610245066907) (lf 122610245066907)) (lf 17114833121)) (node (node (lf 10403094675) (lf 1144039661221429348) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 1022439172210409508) (lf 1630279) (lf 1630279)) (lf 123709890961617) (lf 3424599)) (node (node (lf 1318945) (lf 113262180892750) (lf 1318945) (lf 1318945)) (node (lf 130306155323533) (lf 8191020978444014092300) (lf 130306155323533) (lf 130306155323533)) (lf 1958115) (lf 14630838362)) (node (node (lf 11745452195) (lf 981902374564741206) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 8191327227616722354196) (lf 5839167571) (lf 5839167571)) (lf 2056437) (lf 13825835086)))) (node (node (node (node (lf 1597573) (lf 1474644) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 8855473106447699329120) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110882003) (lf 8560181047596826542106) (lf 122610110882003) (lf 122610110882003)) (lf 16980549813)) (node (node (lf 112711552868493) (lf 16913268832) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015911211163) (lf 1130517865746268182) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 999920076843630662) (lf 53332690034767) (lf 53332690034767)) (lf 3227925)) (node (node (lf 1252047977019793414) (lf 1135030263077404718) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 7047028807) (lf 124809335144496) (lf 7047028807) (lf 7047028807)) (lf 107598678076773038304280612) (lf 3457381)) (node (node (lf 1315106069458231300) (lf 8855464088253328293964) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 131406606508239) (lf 990900779068473356) (lf 131406606508239) (lf 131406606508239)) (lf 16980484301) (lf 125355869380708))) (node (node (node (lf 1220741) (lf 15436562534) (lf 1220741) (lf 1220741)) (node (lf 7583703087) (lf 1022407284762116108) (lf 7583703087) (lf 7583703087)) (node (lf 1777753) (lf 7010591498306157215776) (lf 1777753) (lf 1777753)) (lf 66528306077785)) (node (node (lf 1187857) (lf 98967724851246) (lf 1187857) (lf 1187857)) (node (lf 4228325409) (lf 1022439171539320858) (lf 4228325409) (lf 4228325409)) (lf 140202699612375) (lf 3309863)) (node (node (lf 10268893333) (lf 117659824472148) (lf 10268893333) (lf 10268893333)) (node (lf 15638143177) (lf 1044959921273897028) (lf 15638143177) (lf 15638143177)) (lf 9076843046387410583718) (lf 3408249)) (node (node (lf 15503581351) (lf 9371909873022863589454) (lf 15503581351) (lf 15503581351)) (node (lf 53331750395977) (lf 8560226076996030562318) (lf 53331750395977) (lf 53331750395977)) (lf 16175194287) (lf 963883579015348302))) (node (node (node (lf 1187975) (lf 119860592590926) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 1022408384407977998) (lf 1466531) (lf 1466531)) (node (lf 123159866572952) (lf 8560226086891635212320) (lf 123159866572952) (lf 123159866572952)) (lf 14093884496544902529118)) (node (node (lf 11879456909) (lf 11543707732) (lf 11879456909) (lf 11879456909)) (node (lf 55531042086981) (lf 138003474546720) (lf 55531042086981) (lf 55531042086981)) (lf 1585320401457250336) (lf 3342663)) (node (node (lf 119859250946186) (lf 1144037462735044704) (lf 119859250946186) (lf 119859250946186)) (node (lf 1679437) (lf 124809469722718) (lf 1679437) (lf 1679437)) (lf 1049465172316979368) (lf 11678048302)) (node (node (lf 15637749927) (lf 1026943867054456916) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353741) (lf 7674566191972782178324) (lf 132506252353741) (lf 132506252353741)) (lf 16175194289) (lf 1026943867054456839))) (node (node (node (lf 1006739467) (lf 123159664394326) (lf 1006739467) (lf 1006739467)) (node (lf 16577454265) (lf 1022418280415428628) (lf 16577454265) (lf 16577454265)) (node (lf 9224371956933029675162) (lf 7969849224932702535736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17047716064)) (node (node (lf 12013723795) (lf 16912842872) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821732469624815622) (lf 1022418281623388198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 123709890896033) (lf 3342681)) (node (node (lf 10805772432) (lf 1008926175781453914) (lf 10805772432) (lf 10805772432)) (node (lf 8707854109071898132676) (lf 5903651734897633214476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859755) (lf 15436128358)) (node (node (lf 12550758539) (lf 9371954913417183887446) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 6493974572352735019030) (lf 14430134467) (lf 14430134467)) (lf 2056439) (lf 15033794656)))) (node (node (node (node (lf 1204363) (lf 15302295652) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 1135033565236215908) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881943) (lf 990910675612794906) (lf 122610110881943) (lf 122610110881943)) (lf 8121147495)) (node (node (lf 918828891648401540) (lf 15301804132) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1126002723126591642) (lf 1044959918186889238) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701903) (lf 999920077514719312) (lf 69825498701903) (lf 69825498701903)) (lf 3227927)) (node (node (lf 963853893275631750) (lf 138550143025198) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973352521) (lf 1022435875017654328) (lf 5973352521) (lf 5973352521)) (lf 9003074085041039229124) (lf 3457383)) (node (node (lf 6641602578041397330052) (lf 1035940072535146572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 122609439662223) (lf 999920072951316492) (lf 122609439662223) (lf 122609439662223)) (lf 7584211047) (lf 95665565057029))) (node (node (node (lf 188423) (lf 17047175294) (lf 188423) (lf 188423)) (node (lf 132503030833321) (lf 1022424876948422668) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769429) (lf 8191183119025716002848) (lf 66526963769429) (lf 66526963769429)) (lf 13872496543863466033208)) (node (node (lf 5435957263) (lf 95669055324206) (lf 5435957263) (lf 5435957263)) (node (lf 3825606689) (lf 1130494776672829472) (lf 3825606689) (lf 3825606689)) (lf 1008928926708973774) (lf 3350935)) (node (node (lf 10805780629) (lf 981902378591273046) (lf 10805780629) (lf 10805780629)) (node (lf 6107537483) (lf 1022439174492110918) (lf 6107537483) (lf 6107537483)) (lf 66527500755045) (lf 3187075)) (node (node (lf 3288670247) (lf 9371927887421373104206) (lf 3288670247) (lf 3288670247)) (node (lf 101553310987325458780586000) (lf 5903633724897170210836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114718415) (lf 1026938371845161046))) (node (node (node (lf 1187973) (lf 13825409102) (lf 1187973) (lf 1187973)) (node (lf 101716973740197) (lf 1022425976594284558) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844702937114) (lf 999920074293493792) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 115457101795695841518534718)) (node (node (lf 14027202705) (lf 1080981569856733270) (lf 14027202705) (lf 14027202705)) (node (lf 97926681115943860034904068) (lf 1022413883442593828) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15101321437) (lf 3178833)) (node (node (lf 270363) (lf 1144039661758300260) (lf 270363) (lf 270363)) (node (lf 12249124496039062568972) (lf 5682263784414951669772) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 893003) (lf 13691314252)) (node (node (lf 12416589993) (lf 1035953265466703956) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353681) (lf 8560009907512451268628) (lf 132506252353681) (lf 132506252353681)) (lf 16175145137) (lf 1035953267547095140))) (node (node (node (lf 11476770955) (lf 16913186902) (lf 11476770955) (lf 11476770955)) (node (lf 855785096216887446) (lf 1130517865612050452) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709890977997) (lf 8191327247407931654200) (lf 123709890977997) (lf 123709890977997)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1144013273076580398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127007486173379) (lf 1022435873809694758) (lf 127007486173379) (lf 127007486173379)) (lf 15101272225) (lf 3473755)) (node (node (lf 123156108083344) (lf 1080987068354396256) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854107422429315212) (lf 8191048000041778364428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224444023323630321834) (lf 1106040)) (node (node (lf 97318390243469) (lf 8855473100950141190230) (lf 97318390243469) (lf 97318390243469)) (node (lf 981902380672499858) (lf 8191075027137100775446) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056419) (lf 2064556))))) (node (node (node (node (node (lf 155659) (lf 123156980039726) (lf 155659) (lf 155659)) (node (lf 1062946280693907620) (lf 1144031961552978006) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 7969714100451206758426) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 11476885643) (lf 14630715482) (lf 11476885643) (lf 11476885643)) (node (lf 1107989973884518550) (lf 1022405086409916438) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123160135155916) (lf 8191327250706466537534) (lf 123160135155916) (lf 123160135155916)) (lf 3293449)) (node (node (lf 83572884127876) (lf 7896134300734210031662) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486466154191170060422) (lf 1022418282294476848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1876195) (lf 3408225)) (node (node (lf 11476967587) (lf 1026932871938080844) (lf 11476967587) (lf 11476967587)) (node (lf 52232238784527) (lf 7674566187574735667212) (lf 52232238784527) (lf 52232238784527)) (lf 16175177957) (lf 17046741118))) (node (node (node (lf 1597603) (lf 13691732044) (lf 1597603) (lf 1597603)) (node (lf 105015105904783) (lf 138553901121638) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976533143) (lf 6789194540624220913696) (lf 122609976533143) (lf 122609976533143)) (lf 17114783975)) (node (node (lf 113811198713999) (lf 16913317990) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325179) (lf 1022418280818081818) (lf 17114325179) (lf 17114325179)) (lf 12913153249393756520526) (lf 3227941)) (node (node (lf 5972893719) (lf 1008918478797406284) (lf 5972893719) (lf 5972893719)) (node (lf 14564270279) (lf 1022425980218163268) (lf 14564270279) (lf 14564270279)) (lf 57731273252903) (lf 3408241)) (node (node (lf 10846892702916925472774) (lf 113257751412814) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8781650092566125297806) (lf 7305631307199385174030) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449927759) (lf 139650057412734))) (node (node (node (lf 1368199) (lf 125358016593996) (lf 1368199) (lf 1368199)) (node (lf 1080961229026295952) (lf 1022439170599796748) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622509769) (lf 8191210140623480274976) (lf 123709622509769) (lf 123709622509769)) (lf 2089211)) (node (node (lf 5436088337) (lf 125356406571108) (lf 5436088337) (lf 5436088337)) (node (lf 14161584323) (lf 1022421579755667488) (lf 14161584323) (lf 14161584323)) (lf 1843297) (lf 3293509)) (node (node (lf 14564139161) (lf 1026940573888315482) (lf 14564139161) (lf 14564139161)) (node (lf 13758980235) (lf 1022439175163199568) (lf 13758980235) (lf 13758980235)) (lf 62129454227529) (lf 3408255)) (node (node (lf 7046766629) (lf 8855473096552094679118) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573325) (lf 7969687075554907602964) (lf 123709085573325) (lf 123709085573325)) (lf 62129454063665) (lf 117656804851798))) (node (node (node (lf 1384593) (lf 15033172052) (lf 1384593) (lf 1384593)) (node (lf 1098979476296319124) (lf 1044959917650018318) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610379350171) (lf 8191183127821809025072) (lf 122610379350171) (lf 122610379350171)) (lf 17114587327)) (node (node (lf 3422740499) (lf 138553498894432) (lf 3422740499) (lf 3422740499)) (node (lf 1026930679425286276) (lf 1022435873675477028) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15101321425) (lf 3424597)) (node (node (lf 270357) (lf 1008918479200059468) (lf 270357) (lf 270357)) (node (lf 121510062301381) (lf 7674512144379207122956) (lf 121510062301381) (lf 121510062301381)) (lf 1941731) (lf 14362001413)) (node (node (lf 11611234467) (lf 131949449314388) (lf 11611234467) (lf 11611234467)) (node (lf 8855446076609906933904) (lf 990906277163565076) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974931) (lf 1474732)))) (node (node (node (node (lf 548899) (lf 1523892) (lf 548899) (lf 548899)) (node (lf 1062946280693858444) (lf 1144034160576233562) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 6789194537325686030362) (lf 52232641372183) (lf 52232641372183)) (lf 8121131093)) (node (node (lf 5167521805) (lf 126458870415456) (lf 5167521805) (lf 5167521805)) (node (lf 12416622745) (lf 1130511268676403222) (lf 12416622745) (lf 12416622745)) (node (lf 138553499295948) (lf 990906280519008326) (lf 138553499295948) (lf 138553499295948)) (lf 3244303)) (node (node (lf 1237015) (lf 963865985822670894) (lf 1237015) (lf 1237015)) (node (lf 4899528773) (lf 1022431476434206768) (lf 4899528773) (lf 4899528773)) (lf 1876069) (lf 3514795)) (node (node (lf 1315073083908046852) (lf 8486466156383682871372) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912858300559) (lf 7969741114352389636108) (lf 114912858300559) (lf 114912858300559)) (lf 16980484325) (lf 119858311258202))) (node (node (node (lf 303109) (lf 14631256154) (lf 303109) (lf 303109)) (node (lf 8781505959783715651726) (lf 1022399588180606988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 990888685782564896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023655)) (node (node (lf 7600842263877932630150) (lf 2064504) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516153) (lf 1022435873004388378) (lf 516153) (lf 516153)) (lf 140202833862871) (lf 3211559)) (node (node (lf 3825475609) (lf 1008919578309034062) (lf 3825475609) (lf 3825475609)) (node (lf 15638012101) (lf 124809335308356) (lf 15638012101) (lf 15638012101)) (lf 128108608413863) (lf 3424627)) (node (node (lf 10847144907794593103878) (lf 8486466157483194499150) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750412365) (lf 7969786151448175050766) (lf 53331750412365) (lf 53331750412365)) (lf 16175194343) (lf 16912957573))) (node (node (node (lf 598033) (lf 139651667968076) (lf 598033) (lf 598033)) (node (lf 12148170915) (lf 1022401787338113038) (lf 12148170915) (lf 12148170915)) (node (lf 123159866687640) (lf 7969930276531855818784) (lf 123159866687640) (lf 123159866687640)) (lf 16980484317)) (node (node (lf 11879456911) (lf 119859251085402) (lf 11879456911) (lf 11879456911)) (node (lf 8338874188302428700867) (lf 1130517866417356832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332287299617) (lf 3227975)) (node (node (lf 102264984453258) (lf 1035951071677956192) (lf 102264984453258) (lf 102264984453258)) (node (lf 14698504387) (lf 1022439175700070488) (lf 14698504387) (lf 14698504387)) (lf 1080992019110461640) (lf 1409157)) (node (node (lf 11342766245) (lf 1026938369496236116) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353743) (lf 6493974571253223391252) (lf 132506252353743) (lf 132506252353743)) (lf 16175194345) (lf 119855828107354))) (node (node (node (lf 1646761) (lf 2064468) (lf 1646761) (lf 1646761)) (node (lf 12416606359) (lf 1022407285298987028) (lf 12416606359) (lf 12416606359)) (node (lf 122610245001371) (lf 990906279042613296) (lf 122610245001371) (lf 122610245001371)) (lf 17114734817)) (node (node (lf 12013707411) (lf 1080990365949755494) (lf 12013707411) (lf 12013707411)) (node (lf 56630687948871) (lf 1044959919126413348) (lf 56630687948871) (lf 56630687948871)) (lf 15101305049) (lf 3473751)) (node (node (lf 6509830169) (lf 117660227125332) (lf 6509830169) (lf 6509830169)) (node (lf 121509793800333) (lf 8559955859918876213260) (lf 121509793800333) (lf 121509793800333)) (lf 1958091) (lf 15033475168)) (node (node (lf 12550791339) (lf 1135026967226826838) (lf 12550791339) (lf 12550791339)) (node (lf 6107603027) (lf 8560262109091584475156) (lf 6107603027) (lf 6107603027)) (lf 2007267) (lf 1409108)))) (node (node (node (node (lf 1138823) (lf 14362771542) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 1035951067651424352) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748119) (lf 990906277566218266) (lf 119311441748119) (lf 119311441748119)) (lf 16443547829)) (node (node (lf 774698310208405636) (lf 139653010145376) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816351084699) (lf 1022435872735952918) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 8560289158177139441734) (lf 69825498701915) (lf 69825498701915)) (lf 3326229)) (node (node (lf 118207768879251) (lf 1026916380605972526) (lf 118207768879251) (lf 118207768879251)) (node (lf 5436416069) (lf 1022439173015715888) (lf 5436416069) (lf 5436416069)) (lf 107598678076771388835266596) (lf 3506533)) (node (node (lf 99517413499043) (lf 1026932873280389196) (lf 99517413499043) (lf 99517413499043)) (node (lf 122609573945487) (lf 990906276626694156) (lf 122609573945487) (lf 122609573945487)) (lf 16980484269) (lf 131952939147376))) (node (node (node (lf 1351813) (lf 16107651184) (lf 1351813) (lf 1351813)) (node (lf 11216124826914795094032) (lf 1022408384273760268) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 7674674284960909033504) (lf 53332287348821) (lf 53332287348821)) (lf 66527500640313)) (node (node (lf 1140973581) (lf 963865989312331822) (lf 1140973581) (lf 1140973581)) (node (lf 466993) (lf 1044959918455324698) (lf 466993) (lf 466993)) (lf 140202699612367) (lf 3326247)) (node (node (lf 10805780631) (lf 125356405981268) (lf 10805780631) (lf 10805780631)) (node (lf 8560262142083443769540) (lf 1022431477910601798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9076870067985174806694) (lf 3424633)) (node (node (lf 8486285992611741450374) (lf 8265123242996786741326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192781) (lf 8191327224318187470862) (lf 62128917192781) (lf 62128917192781)) (lf 17114718439) (lf 1144027564110495822))) (node (node (node (lf 1253511) (lf 123159127523406) (lf 1253511) (lf 1253511)) (node (lf 1466515) (lf 1022413881966198798) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 990910676015448096) (lf 1794139) (lf 1794139)) (lf 14093884496544902529086)) (node (node (lf 14026940557) (lf 16912842836) (lf 14026940557) (lf 14026940557)) (node (lf 97926090784102505085681668) (lf 1022439171941974048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1585320401054597152) (lf 3457357)) (node (node (lf 981886983751221386) (lf 1035953270701211748) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 44535388872717) (lf 127558584336488) (lf 44535388872717) (lf 44535388872717)) (lf 1080992019110232232) (lf 1474695)) (node (node (lf 11879653541) (lf 1035951066443415636) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556881) (lf 7969714097152671875092) (lf 123709085556881) (lf 123709085556881)) (lf 132507057856721) (lf 1035951066443415559))) (node (node (node (lf 1812045835) (lf 125358687682646) (lf 1812045835) (lf 1812045835)) (node (lf 12416508055) (lf 1022424877485293588) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956933029609626) (lf 8191237175415384080440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17047617760)) (node (node (lf 14161207443) (lf 139649520484472) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768226848774) (lf 1022424878693253158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15101304993) (lf 3359067)) (node (node (lf 123156108083344) (lf 1026940574290968666) (lf 123156108083344) (lf 123156108083344)) (node (lf 8117504253868195217548) (lf 7674539165976971395084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056395) (lf 15436144742)) (node (node (lf 97318390292645) (lf 8486529212276024311894) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 6789122477532624715798) (lf 14430134419) (lf 14430134419)) (lf 2023651) (lf 15302230116)))) (node (node (node (node (lf 1335435) (lf 16107602032) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 1135039062794436708) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 8560262112390119358490) (lf 119311441649815) (lf 119311441649815)) (lf 8121147479)) (node (node (lf 1171471) (lf 16913301604) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 1022405086678351898) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 8560289163674697580624) (lf 52232909938767) (lf 52232909938767)) (lf 3277079)) (node (node (lf 1253401) (lf 123157786034272) (lf 1253401) (lf 1253401)) (node (lf 7047094345) (lf 124809335210040) (lf 7047094345) (lf 7047094345)) (lf 9003074085041039229092) (lf 3309929)) (node (node (lf 8412490009117514285188) (lf 1135033563625603148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131406606491791) (lf 7305577264003856629774) (lf 131406606491791) (lf 131406606491791)) (lf 8523751535) (lf 95665565057031))) (node (node (node (lf 319495) (lf 113263388508236) (lf 319495) (lf 319495)) (node (lf 132503030833297) (lf 1022425976460066828) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769369) (lf 8560118000500578123808) (lf 66526963769369) (lf 66526963769369)) (lf 13872496542763149099064)) (node (node (lf 2214731789) (lf 138550143451182) (lf 2214731789) (lf 2214731789)) (node (lf 1441185969377509408) (lf 1022413883174158368) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 1144037465621479638) (lf 3408193)) (node (node (lf 12416393365) (lf 1035945574119817302) (lf 12416393365) (lf 12416393365)) (node (lf 6107553867) (lf 1044959921408114758) (lf 6107553867) (lf 6107553867)) (lf 57731273498665) (lf 3219847)) (node (node (lf 3825541159) (lf 9371954909019137376334) (lf 3825541159) (lf 3825541159)) (node (lf 101553901283135817486237712) (lf 7305586274501646270484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114718383) (lf 1035945570965700694))) (node (node (node (lf 1253509) (lf 16913121358) (lf 1253509) (lf 1253509)) (node (lf 101716973625493) (lf 1022431474152505358) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 990888686185218086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17114783967)) (node (node (lf 7674638256168252850316) (lf 117659287879766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 125907840311491) (lf 1022418281489170468) (lf 125907840311491) (lf 125907840311491)) (lf 123710025212065) (lf 3244369)) (node (node (lf 1812111373) (lf 1080990366486626406) (lf 1812111373) (lf 1812111373)) (node (lf 121510062301387) (lf 5903624713299868942348) (lf 121510062301387) (lf 121510062301387)) (lf 909387) (lf 13825515598)) (node (node (lf 15637815465) (lf 1080989262411497556) (lf 15637815465) (lf 15637815465)) (node (lf 8855446076609906966728) (lf 6789194534027151147028) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132506789224625) (lf 1035953267681312868))) (node (node (node (lf 13624254603) (lf 139652339056726) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974287270054) (lf 1022435872601735188) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 139103322218715) (lf 7969930293024530235454) (lf 139103322218715) (lf 139103322218715)) (lf 3178761)) (node (node (lf 1220629) (lf 1008908582790103086) (lf 1220629) (lf 1220629)) (node (lf 127008023044291) (lf 1130522264866586662) (lf 127008023044291) (lf 127008023044291)) (lf 15101206689) (lf 3490139)) (node (node (lf 123156108083344) (lf 138553499009120) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854109071898083468) (lf 8559982881516640485388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941613) (lf 2064389)) (node (node (lf 130304007577765) (lf 1035945570093285462) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 7969822184643240591382) (lf 48933972254741) (lf 48933972254741)) (lf 2056403) (lf 17047060606))))) (node (node (node (node (node (lf 286731) (lf 131953073193006) (lf 286731) (lf 286731)) (node (lf 8707655931444491223180) (lf 1144052858179534934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 990879889286758426) (lf 52232775721031) (lf 52232775721031)) (lf 9224480056518695862450)) (node (node (lf 13624369291) (lf 16913219674) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 1022408384944848918) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 990906280384790596) (lf 138553499295962) (lf 138553499295962)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 927837188803641390) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466157489772093574) (lf 1022421580829409328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1892579) (lf 3440993)) (node (node (lf 11476983971) (lf 1035940071327039564) (lf 11476983971) (lf 11476983971)) (node (lf 52232104501263) (lf 7969714092754625363980) (lf 52232104501263) (lf 52232104501263)) (lf 16980517101) (lf 17046757502))) (node (node (node (lf 7158066364012550996100) (lf 13825949774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 138554572210288) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571270) (lf 7010555469509138186272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783959)) (node (node (lf 113811198697611) (lf 16107110512) (lf 113811198697611) (lf 113811198697611)) (node (lf 140200551866543) (lf 1022424877887946778) (lf 140200551866543) (lf 140200551866543)) (lf 123710025195735) (lf 3309861)) (node (node (lf 2214797333) (lf 1026932877306921036) (lf 2214797333) (lf 2214797333)) (node (lf 15638012103) (lf 1022431477776384068) (lf 15638012103) (lf 15638012103)) (lf 108203214782563847118798918) (lf 3441009)) (node (node (lf 88859811084653856798556166) (lf 8043744299713359953998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 7674566188674247294990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449927727) (lf 125356808904804))) (node (node (node (lf 1630343) (lf 131955086458956) (lf 1630343) (lf 1630343)) (node (lf 1080961228892078224) (lf 1044959917515800588) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709622509721) (lf 8560172043696106668064) (lf 123709622509721) (lf 123709622509721)) (lf 2056411)) (node (node (lf 5436219409) (lf 131953476337776) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 1022424878290599968) (lf 13624729795) (lf 13624729795)) (lf 53332690018385) (lf 3342661)) (node (node (lf 1269787) (lf 1080983769416859738) (lf 1269787) (lf 1269787)) (node (lf 13893198019) (lf 1130525566220091472) (lf 13893198019) (lf 13893198019)) (lf 108807751488355205487591464) (lf 3441023)) (node (node (lf 3825606697) (lf 138552290508878) (lf 3825606697) (lf 3825606697)) (node (lf 132505178595533) (lf 990876590349172756) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488510992464) (lf 138552827486294))) (node (node (node (lf 1646737) (lf 15301640276) (lf 1646737) (lf 1646737)) (node (lf 9002839869819446395028) (lf 1022399588717477908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439131) (lf 990896383437815856) (lf 121510733439131) (lf 121510733439131)) (lf 9408965512754617893054)) (node (node (lf 5570224147) (lf 1144037462198173792) (lf 5570224147) (lf 5570224147)) (node (lf 1026932878448541828) (lf 1130522264732368932) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 123710025113761) (lf 3473749)) (node (node (lf 270349) (lf 1008919578711687246) (lf 270349) (lf 270349)) (node (lf 114912724033677) (lf 7969660049559096819724) (lf 114912724033677) (lf 114912724033677)) (lf 1941707) (lf 14362386518)) (node (node (lf 12550774955) (lf 139654889193556) (lf 12550774955) (lf 12550774955)) (node (lf 8855446076609772716176) (lf 8191291198819703324692) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 111830139851395718072385586) (lf 1523884)))) (node (node (node (node (lf 1138821) (lf 13691682892) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 8486529217773582450784) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 7969849208440028119066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852564565)) (node (node (lf 9887797105876965343236) (lf 131956428636256) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716906541208) (lf 1022425977131155478) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 8560226107782356140102) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 1252013892092182534) (lf 1135024765519183918) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 5436416071) (lf 1022435874480783408) (lf 5436416071) (lf 5436416071)) (lf 57731139018789) (lf 3391845)) (node (node (lf 10773348921001831055364) (lf 1135024767532449868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 122609573945543) (lf 7969786150348663422988) (lf 122609573945543) (lf 122609573945543)) (lf 15906676941) (lf 123156846125152))) (node (node (node (lf 565253) (lf 15033909344) (lf 565253) (lf 565253)) (node (lf 8781505959233624260750) (lf 1022401787203895308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 8191147090228696973344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023639)) (node (node (lf 927837190414786694) (lf 17046683768) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 516145) (lf 124809334964250) (lf 516145) (lf 516145)) (lf 140202833862863) (lf 3227943)) (node (node (lf 5972959257) (lf 1026933976818548814) (lf 5972959257) (lf 5972959257)) (node (lf 14564335817) (lf 1022439174357893188) (lf 14564335817) (lf 14564335817)) (lf 9076870068535266394310) (lf 3252619)) (node (node (lf 11745419427) (lf 963883578008715342) (lf 11745419427) (lf 11745419427)) (node (lf 62127843434573) (lf 990900779202691086) (lf 62127843434573) (lf 62127843434573)) (lf 17114734831) (lf 963882479503720524))) (node (node (node (lf 335897) (lf 13825114190) (lf 335897) (lf 335897)) (node (lf 12148170899) (lf 1022405085873045518) (lf 12148170899) (lf 12148170899)) (node (lf 119311374549144) (lf 990906277968871456) (lf 119311374549144) (lf 119311374549144)) (lf 1139548161054703836)) (node (node (lf 14026940559) (lf 123157785968736) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 1022435873407041568) (lf 1613893) (lf 1613893)) (lf 1585320401457315920) (lf 3260743)) (node (node (lf 119857170497674) (lf 1080987067951743072) (lf 119857170497674) (lf 119857170497674)) (node (lf 14698504331) (lf 1044959922616074328) (lf 14698504331) (lf 14698504331)) (lf 1080992019110461608) (lf 1409159)) (node (node (lf 11879653543) (lf 1035945568885194836) (lf 11879653543) (lf 11879653543)) (node (lf 132505178595473) (lf 6789122476433113088020) (lf 132505178595473) (lf 132505178595473)) (lf 132507192074449) (lf 138553095921754))) (node (node (node (lf 7379454317793767374980) (lf 17046683732) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819308711) (lf 1022408384810631188) (lf 12819308711) (lf 12819308711)) (node (lf 120410684874907) (lf 990910677089189936) (lf 120410684874907) (lf 120410684874907)) (lf 16980517089)) (node (node (lf 14161191059) (lf 1144040760733057126) (lf 14161191059) (lf 14161191059)) (node (lf 98530627489893313900199942) (lf 1022413883576811558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 123709890961569) (lf 3178841)) (node (node (lf 6509830161) (lf 1008923976758198358) (lf 6509830161) (lf 6509830161)) (node (lf 130305886822541) (lf 7969669056758351577100) (lf 130305886822541) (lf 130305886822541)) (lf 1958059) (lf 15033491552)) (node (node (lf 11745452171) (lf 9371927891819419615318) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 999920073488187412) (lf 6107619411) (lf 6107619411)) (lf 2007251) (lf 14362706006)))) (node (node (node (node (lf 1204359) (lf 14631207002) (lf 1204359) (lf 1204359)) (node (lf 105015240155307) (lf 1135033564967780448) (lf 105015240155307) (lf 105015240155307)) (node (lf 122610110881991) (lf 8191291202118238208026) (lf 122610110881991) (lf 122610110881991)) (lf 2023543)) (node (node (lf 918813498284261508) (lf 126459138850916) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1126004372998078634) (lf 124809334931478) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690001999) (lf 990910679236673616) (lf 53332690001999) (lf 53332690001999)) (lf 3162391)) (node (node (lf 14429659287) (lf 1135033561612337198) (lf 14429659287) (lf 14429659287)) (node (lf 5973286981) (lf 1044959919931719728) (lf 5973286981) (lf 5973286981)) (lf 134705812644037) (lf 3359079)) (node (node (lf 99517413531813) (lf 9371972922318135263308) (lf 99517413531813) (lf 99517413531813)) (node (lf 122609439695047) (lf 990910674673270796) (lf 122609439695047) (lf 122609439695047)) (lf 15906480301) (lf 11543814264))) (node (node (node (lf 1613957) (lf 1523832) (lf 1613957) (lf 1613957)) (node (lf 97318524526761) (lf 1022413881831981068) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426882133) (lf 7969822190140798730272) (lf 66526426882133) (lf 66526426882133)) (lf 13872496543863466164312)) (node (node (lf 2214731791) (lf 981880387821846574) (lf 2214731791) (lf 2214731791)) (node (lf 466977) (lf 1022407286104293408) (lf 466977) (lf 466977)) (lf 140202699579599) (lf 3309873)) (node (node (lf 12416393367) (lf 12080578644) (lf 12416393367) (lf 12416393367)) (node (lf 1663051) (lf 1022435875957178438) (lf 1663051) (lf 1663051)) (lf 1908841) (lf 3449251)) (node (node (lf 1384489) (lf 981897976518230094) (lf 1384489) (lf 1384489)) (node (lf 53331750395921) (lf 999920073085534222) (lf 53331750395921) (lf 53331750395921)) (lf 16040911055) (lf 117656804573268))) (node (node (node (lf 1384583) (lf 125358150811726) (lf 1384583) (lf 1384583)) (node (lf 12550824099) (lf 1022418280012775438) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 8191327234213792120864) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 14093884496544902398014)) (node (node (lf 11879587985) (lf 139649520484436) (lf 11879587985) (lf 11879587985)) (node (lf 97926681079912863791333380) (lf 1044959918857977888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123710025212121) (lf 3490125)) (node (node (lf 2214813717) (lf 1080989266974998628) (lf 2214813717) (lf 2214813717)) (node (lf 12249124497688531386436) (lf 1044959923018727518) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1080992018976014504) (lf 1523845)) (node (node (lf 12416524453) (lf 138553498271828) (lf 12416524453) (lf 12416524453)) (node (lf 132505178579089) (lf 990879888884105236) (lf 132505178579089) (lf 132505178579089)) (lf 16175177937) (lf 1080987063388209159))) (node (node (node (lf 9597722763) (lf 131955757547606) (lf 9597722763) (lf 9597722763)) (node (lf 16577405079) (lf 1022425976996937748) (lf 16577405079) (lf 16577405079)) (node (lf 9224362949183415074970) (lf 7969930289725995352120) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16913400032)) (node (node (lf 12013756563) (lf 139654889570430) (lf 12013756563) (lf 12013756563)) (node (lf 118211393167559) (lf 1022425978204897318) (lf 118211393167559) (lf 118211393167559)) (lf 15101272273) (lf 3391835)) (node (node (lf 15033704600) (lf 1026943872825852000) (lf 15033704600) (lf 15033704600)) (node (lf 8707800064226900869260) (lf 7969687071156861091852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056363) (lf 16107233392)) (node (node (lf 97318390292621) (lf 8855464093750886432854) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 7305631311597431685142) (lf 14698569923) (lf 14698569923)) (lf 2023635) (lf 16107536496)))) (node (node (node (node (lf 1597579) (lf 1474680) (lf 1597579) (lf 1597579)) (node (lf 105015240155279) (lf 138553766903908) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631495) (lf 999920073890840602) (lf 122609976631495) (lf 122609976631495)) (lf 8523800679)) (node (node (lf 9961448974183116652550) (lf 139653278580836) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564735) (lf 1022407285701640218) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 999920078051590232) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 1677910037) (lf 16912957620) (lf 1677910037) (lf 1677910037)) (node (lf 7047159881) (lf 1044959920468590648) (lf 7047159881) (lf 7047159881)) (lf 8707908163813707907236) (lf 3342697)) (node (node (lf 8412526037914533249156) (lf 1080976068808933452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092566125297862) (lf 5903633721598635327502) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211023) (lf 12483723397))) (node (node (node (lf 581639) (lf 13690896460) (lf 581639) (lf 581639)) (node (lf 797232803100295312) (lf 1022431474018287628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103971162662587912732344344) (lf 7674701306558673305632) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1040507)) (node (node (lf 3288473613) (lf 12483723436) (lf 3288473613) (lf 3288473613)) (node (lf 1597507) (lf 828750299010629664) (lf 1597507) (lf 1597507)) (lf 1144037465621479630) (lf 3473729)) (node (node (lf 14563877013) (lf 117659824750678) (lf 14563877013) (lf 14563877013)) (node (lf 13893214411) (lf 1022435876628267088) (lf 13893214411) (lf 13893214411)) (lf 66528037642343) (lf 3416479)) (node (node (lf 7046766631) (lf 8486529207877977800782) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461298487312) (lf 5903651739295679725588) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16040714415) (lf 1035945571099918422))) (node (node (node (lf 1384581) (lf 139651802185806) (lf 1384581) (lf 1384581)) (node (lf 134702591025317) (lf 1022435872199081998) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825607806998102042) (lf 7010591507102250238000) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17114783935)) (node (node (lf 1204243) (lf 138552827805782) (lf 1204243) (lf 1204243)) (node (lf 125907840344261) (lf 1022424878559035428) (lf 125907840344261) (lf 125907840344261)) (lf 123710025179345) (lf 3293521)) (node (node (lf 221205) (lf 126455917772902) (lf 221205) (lf 221205)) (node (lf 114912724082829) (lf 6493920523659648335884) (lf 114912724082829) (lf 114912724082829)) (lf 909355) (lf 13825531982)) (node (node (lf 15637881001) (lf 125352379449428) (lf 15637881001) (lf 15637881001)) (node (lf 8265082710607389065360) (lf 990893083023835156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16174948529) (lf 138553767010404))) (node (node (node (lf 10403045515) (lf 123159932829786) (lf 10403045515) (lf 10403045515)) (node (lf 1107989974287270038) (lf 124809334915092) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 139103053766861) (lf 990906279982137406) (lf 139103053766861) (lf 139103053766861)) (lf 3211529)) (node (node (lf 5704425491) (lf 102266259308590) (lf 5704425491) (lf 5704425491)) (node (lf 127008023109831) (lf 124809335062566) (lf 127008023109831) (lf 127008023109831)) (lf 8302034753247350751392) (lf 3277151)) (node (node (lf 1335331) (lf 1144037463137697888) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 6493974566855176880140) (lf 1695823) (lf 1695823)) (lf 7584194661) (lf 2064517)) (node (node (lf 130304007577741) (lf 1135033564296691798) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623812) (lf 990906277297782806) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056371) (lf 12483674158))))))
set_option maxRecDepth 524288 in
private def p23285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a468344738c8e11ca679c64919e533b60e68cec99bb00cc66e4ce180663382667c1df199d06d602281b4860b011c1824309808e0c22181c04706050c060238300860f011c18346678c8a199a2a7c6450a9d067601a819c88eb191c23a429d8c920a7223cc64708f111c6323847088ef191c23b4cbb88fe32ea04cc0310131025e01880968313142c0c442cd8a120b32084c033021104160198104815b010405640b1808202c229ac5070a6933260198cc88237010c08d40af808202ba054c041015102ae02080aa813700c404d41078066041a085c03302151476282851c8a67141c29945318a0e14c2297c5070a5d066e01a819a833f00d40cf41a1806a0682171c03705c50b8601b82e085cf00dc17342e5806e0b92174c03705d10a5e32482968533192414c429b8c920a6a28fc5050a3d148628285208c9f190c327438d80820e326b5c58b1ad5350e3238d429a430114690408381520204041857a91e311940a848bd91e208cc45e42c9860a142416486069b0b181c07d8d849b1315cc0f981f10c0e361e1f983f5004d36162b9857101123422294c5a30a510e36067838d1b07020c0554d81808201141154d7f90ba128c43d4d7d808e10a26bdc50b0ae6067c10349ed803e0d2c4f64d79828605f26bbc15702c62de26bac5b1067e0e92608cbef02c62e6a5f1c015002e053a5c8cbe3182205745c84d73867a32a26b8c15d153935be1f7849f08b135b624f86529ad700c401a823903c6081a6b4c1b916051c662d685308db31c6439b86d89acf094413e47138e561c4a6b2c6450c92087c1554d638b46149a340c72f0d0201426b0c3c11aa335440284d5580a235540c64d5f843606d26adc6ef0d2f1cec34b49f38282356a4f7c38313d3102c3d946918e7a1a424dec0e1022126ce4de8491092612544d949bd93d226f424e89f293d3127c25089a8936b26d425189e8937727bc24b89ba934f126424d89a693db0c141d449b987b601ba396c043008a0a122f3c7370e5a179a345c73b0d1526c64dc89b113d926e624f84a31371357630f85a3085a10ac24782eb0cb633fc29346ed8c46103c37685269ab7035c0374d59808601141404d57859e0ffa0c7c051031e3556351867e9aa713cc0be468380a21a0c3784d518d021cbc36e4d4f847a01ba352c72f0d493536067806e9a97051403741538c8e19240a8c153003605424d8c4a113611bd6142827d01e204dc08d46798cf21bd2375c7370dd51c6e395871a9a9334242bd4d478c3e168c3294d45819a02aa6a1c5710c0211da6a0c2ed0a4d34fe0ed828e9a7b0f1c1d14d3b867e0dca653c649194a0a6c653825704b2346a69cc5870ce934de3418050994b19242bc81f103e63292390c59d0ca5158639085609a530d246944d178c92181412b82591a2e11e269ac3af0b9534ce0f6857a9a6319240f682a70b7a0a5c2fc86669a5f1d0c37a4cc38c92052c1a78cc31a59196631f86589a5b19240f9814b053534ae033806b02e932b617f81788e1716a432c467b8b62339a226c67b0e1511263248cac882310d42084243889201ac226424184860194120442f8c920a942a74429885e17dc2144d298b6215ea693c34b068e009a32ac63f0c3e168c32a4d2583ba154a691c5070b6e0bfc31585349a43141c28581b49a3f162c6748205047206d237ec67b0df9347639f86f69a370d3c68b4d19810e052468bc34d004d34561a28341004d344e32983e387c61bda688c023029d343e30382cb810e0b2c07c80269a1b16541024d0b8436091267fccff0e8d3426284850b004d341e31084a30ca51b5639586d49a0b165c6734d038c7e1952680c5050b22339a67fc7370e311bb638d872b0dd933f6069824499f70fac20746538c7e194a341c7230d0533e612a860701ea09fa67bc2c3060533d601a81cd0306067a239c3f108e503be07780ed0c0d33ce125829699e3092413f41038066092412a810282f318b40bc44198bf218142134413882610643034c5998b230940e58c3098b3071c0e48c3c98a7314c62c831d1899314e18f831b18a533be019813d00dd33b60c1819c858f011c163833f060133ae673857b0c8e0552674c1cf039a08121cbc39719420c1c182838f05860dca650c32106460dca1cbc397194130860e481c5184a07ec6104ce78c92079c2bd4ce58b6e0cfc2bd4ce3808a07440374ce181d6040a66fc14d029e0a4c236857a99bb03ac09e810299b70d0c2bd441f8846107c3034cd9828205ca66bc323071e0f9266ac047064e01ba669c5070c8a18943034cd1812a025c2cb8204999f0cc42ec8554812b00c404a46a38e7a1a8a666c14102f51b2639d86c899970cc40374cc981d20422659c647095232ca663c5bf075132ae1f88647195611e41a68302998b32dc26746798e861c0a1f1c6790e890f761ee806707c5330e30284789947328c23c44d3875a134a660c24b04d1146e282851a997f18bc3034cbd8c8e0d0c23b4cbb8c86164c1a1864f0bde11da65cc2510c0d32de3a08702996b191c1f884b119670d242384cb18c8e0fc4258834908f132be3248251052d32b612881ed052d32ae1a483f108f132a632083ed08ad1d063a18740994f11dc302829a994b11dc651c3f707f2009a0bcc5070b7206cc29a417782ee018c0bc4ca1858e0c222a7c6290ccd15362a6806d0a9d) (q (ReplayFast.packedGroup 6 0xa3c03180a891ef0f1c2d885890a3a178419f8523064e077c2a98e29074a14140238e2704e609ac47b86430c2238ac2bd8d89044a0aaa636cc2d18de1334636493992c6183449c48f78a46077c193855304e209cc29b833f1c520e942828e2711ed33fe6c3842a940f02042bb826b04e6011c71380a900c6032414783770c2a362465448f7853e0bac3948047140e10ac2fe857b0102361c0f288f68e53187c32a8cff0e5138a6282833f0cca36a43398611118b190c139826b083e38aa28ec523078e162419f8e270b62176c4628067019a034c13983a506ee09ac3328da919520b0c3398e2f0c86147417248c58bb6148c19f8589078e16c471d88c51b520e9471b8d6504e638a271bc21f0a460cfc71b4e3b867e1914332865f074a38e610f8e291c6f32a41bb8e3580ee02a2654c321195138a60ed8047067e389c17c82f700de04dc21585ef0c0a180428e8e291c670b941bb4e318e161d1a6d4c4db09560e5a462c6730c86076c2ed8047078e162419f8e270b6209ac462828d0c2601bc19083771b5215ec10b81f7047d36a62c483c7067e389c023806f06420ddc6d4850b0ae623241348105003603ac04a829b04720aaa4f6c181031923260fd819c918b09c413582730ce6190c29181db0bb60f1c2c4833f1c4e16c414f828f00d638ac17c8e2f0c9e11fc28e82e506ee38a42b988c504720aac14d81471191232e5378a4914ea29e401e80bb005e3542464c6011192258c4ad893912a614ec21d8b4e919310ac247850313da19543a28d1d103e14ec49a8df512892316300829f0a06232446588c50a7627b2714c41f0af60e940fb8e288a3b011c282851d083e15ec3038185074a02046c34e2f8c961844716c2e506e538ae3218047059232a432583729c53087c066823e9c4f00dc01883769c4b19241288cbe9c4704fc0854e218be20a6a707c2511c1d387e2db81b10a6938762db857a9c3701e40a74e198192026a70bc25104fd385612882a50531384e2c18df29c23018c1224e0f854607b414e4e0d86760d6a220cd370881382e30c86569c1303e41fd801f029d110637884409c0f362414b4e058c42195a701c0f10235380603181049bff092c07e828704c937f60c585129bf716dc31582ff0a5d08b60f1822c9bf318543034df783c615ea6fac3ed08b137ce169851492630664134492992520eb44984df1849636246794def9a4e15ea6cdc6151b3537b66c4829a9b8316dc6e04deb8c2a146a6f4c077004d379e21b83fe9bcb066428e4de384960a626f0c06d00d2114a208c3eb0821377e2bc82089bbb03441bb4ddb867e12ea6ecc0651baf01a40ba4d49829605241498d489bab019c1714d0f8cc6197c6878ce69ba7018c1f34dd1849609926d7c3eb1b5d373e0cc85910a4137362df857a9b97079c14b4dc98496181a6e3c31d039635466a883bc9b8b079c6794dc380f602526b7c3431add370617f839e9b7f0b1417046cd8d9a1b723a0c74108ae15743294dbd8a6e0bac2974dbb8dfa11626dcc4330c6d36de29a852f03a6155a6dacd1d08ad36ce16a8db18d7601426d7c437081d36b604183a29b571cdc31b870d8e1a1cc26d4c58f05be146a6d3c28704c5365e2c68d969b4b0b4c6af4da380fe02a26d0c14508a515460ef85509b3f182c29d8638816301fc0584d9d8a7635062c18d409abf357c4f94d9b8332098a6ccc1110d2e19f26cbc6110a35365603f8d449b2701fc0554d91878a0cfc1cf46798cf213426c7c5111b1b0ffc374c6e90e29362e1a4847d08e135ee06c81749adf11ec2384d6383ba15426afc3ff0dca1be26aec60d087618da6a0c2d30a21347e21c863699a31bac2074cab819a02ba1d0c56d074132a61618304994714ec31b4c21886e18da4f9c33b195127b631f8d5c8107010404149bd8a0a35ea3a1c01513d91bb628186ec8deb1cb437a473f808a347a39ec64719451cee0188cd08e6f188c6a04397808e0e5a39ac1cb18411cbe0238caa8a53140c294472b807626f2394c5031ac51c8e0228d5e8e3f076c4f9471d8c7e35ba38bc59519d1144628085108a4f140c2934191805a06420c6c02d03190b5e01782d685ab00bc16a42d9805e0b62047c029011d044601d8110822700ec089410f8076043a080c02b0201027e01c809e814300e405040a38072028a0d3c03d034d06a601e81a8834b00f40d241ad807a06b216dc02f05b5064e0168192835700f40d542f1807e0bc2179c03f05e50bbe01f82ee85eb00fc17a46578c7e195a371c73f0dc51c3e39f870e8e1b1d0c38b46b18e461ac2347c7230d1d1b3e39186ce8d871cbc36146af8e5e1aba34dc72f0d351a4e39786928d9b1cbc36646e98e1a1ba236bc70d0dad158639585608e231cac394470b8e6e1cd2372c7370dc91b1e39b87108d771aec36347018d761c7a379c6bb0de51b8635d86e08da71aec36946c18e021c7235bc7010d6d1ace38086b28d4f1c0435346ab8e7a1b02343c73b0d55014634380508d0b1a14028467f8cfe014233ec67d00a11bde16985830c1e0d6c045820b0316145222fc7450e7e1bdc22f465b8c7e1c2a320c63f0cb5116e320845a88bf190422f44578c82115a22cc64108b11176320845c8a27140428945158a0214526c1c0411b0535160208d448e33141c38c4d75878e35d267bc04719ed34360f38d0c9a0f) (ReplayFast.packedGroup 6 0x200607b86068dff092430345198a32155a361c41d023517fe27b845284ef03ac082426d84ee09b430345eb8d1e1bfa296c079012d148e042814e8a3b095401343bf900a200424d880a877b1acc0d543b980ee032405543978c0617d414042f980f6035404b422583aa067a10bc1d7033906b606b8ccc801734dc028869d0da6044400582ee831b0c6c26680c51ac105fe2d885c3078e162419f851d042e0e7c1d282f90bc20c9c11286430c921914339818d05f6152c0bf81ad05ca0ddc03b8094835b0294155417f83be09bc2bb833f1c4e05fc1468cd5019208220bfc6490c8a13142bb8353051e04f40a08205033e05fc155837f041e06b41de8a7a835b0ee41cb86dd15e21abc0d643bd82ca2b321cbc3b90dba1abc0d682b9157506361e385b10b120be42f082250c86077c13882170be617f421585770bd60cfc1cf8327074a14741a9837f0b86154c654830506ee148400f80c9012a06640c686c3127908962d883c70b120cfc10b839f074a0be42f081df064e0ef42bd83970aa60efc112851d055619a445243bf844a0cfc50343978b620f1c19f8217074a16241de857b044a02041cf82f90bc20c9c17d854b1c66032405442f98b620f1c19f8217074a16241de8912842f0ef42c483c70b620efc2f08913078e16c419f83a3078e16c42c483bf0bc20ef410b827304de1c6210bc1db0cca0cfc6d486730c8615ec10b83971c520be21cbc067064208fc0fb837685f30cfc3328da90ce60be446a88c485f30cfc1cb837305f20b921dfc33f0b120f1c2d881df0a460e8c19388f7078e0cfc2d8852307460c9c2ed83bd05fe0bec295852d0a960f1c19f85b10cca16241df82ab0c9215ec14982e506e6136c3398cbb09790efe1e3833f0b620e8c02386650b12389c11581ef03d615dc0138255077e181c1fc82e5097a136c1b943bf878e162419f8e2f0ce6136c71643b9877201341df45238b620e6c291826f0c5a14d2291c04103be09c433283bd078e162419f8e270b6217fa1dec33f0b120f1c2d885070a0a18042fa83bd03be154c1938ae7073d0ef628e83c70b1216c42e185e10a0a142419f8523077a2bf238fc31b16910ef61bf833f04de148c54683bd0a1614140ed88c901a6141c19f8a8d074a36a4332804704de389c1a9837f0ce62bec38f806f023a232c56c8af91606294c01681c5063600e457248cb8bda076c283833f151a0e946d486650ce62bec06980470c9e0db4713806f023a142c28288c906a60dfc01e88cb14ca2ccc5a48aed017600bc18b81b91aa1232e01e833f1c4e076c02380d3074a19942838da90ce62bec037831f037e232a57dc33f05ee38ac65048cb83b60cfc1d286650a16141446485071b5219cc13785ed06a60dfc08e813d02820a34327836d119600ac5728b2715c6143c40d4ae59aa202ec0628a4e877b076c282850b06a62cfc57d8b4f037e0c7452f80bb077a1b743578b1111922b94595c18103512c46282850915fb0ddc19082e4951b17d42fd8507067e0e6c0668e388a4715cc301833f07460e7c066821f0cca2bf228ec3c70b120cfc2d885230a3a0e8c1cf8665151a141430185730c0217d457385e1019a087c57ec2ab1b460a6a573c66503be154c138832d085a0dcc26d8e36951b0f1c19f85b10a3a0e8c1cf86650082148c2c48e27122617840ef82710bff2a3432186490aee17f42ff86470ce60aac26d826f014a029c1b9832d19de154c28c82dd0312009c549c15101f52a360ef86650082389c2bd8081044a02a4155806700c60324139826b0526154c14783790c2a136c6f6860708c212f2489c0cd043e359404146df8d4e1a122d3c6850d82152228ec589078e0cfc291851d080a32a41bb85b11c7a0e9403b89130b4e0d4c1bf85c3012a390c0c68e410d87101465481df064e154c13883050a1a141415f857b0c8a19cc26286df06360ee436e86c305ae2cc42048a8c8dbf2d1c2048a92831b16241e3833f19520ddc4898e2706a616c40c682310bc2077c193826f19aa154c182811d0a1a141415f857b16822cac57e80c7005e0c5416b803d037636c20c6c589078e0cfc654837706a616c41bf85c3031a15ec3228b4116562c4433983150bb609bc0fd84c516a22bf457383b9037e143c0c081910d4e1b7a0c6c589078e0cfc654837712260d4c2d8837f0b86142c2828b3f16522c3c18a85db03b609bc4648e3b169e2bec5728673037e06040c684c50d521b841dc4e438b12148c2028ca906ee01dc321857b0a120c141938e418bc238fe10f80a89c7b16241e3833f0a4614742028ca906e619946d48e378ce638ae23f84bc92270cfc2c483c70b62019c03280c901a60e942f088f79c52154a2d3c589078e0cfc291851d080a32a41bb83730b6215cc03d85a7074a19946d488d50ce623dc04a8067118923de2b9858903ee178419388c491e70194031828e91ab192c33945a78b120f1c19f85230a3a101465483770ae615dc2d880c9044a020a28ec0470a460cfc2c483c70b6214742f0853703be0c9c2a985051c520e9447b86450cd2197c336857b0102089471586150b4e32a4164825b0a41169e1388081044a38ac30a804705d60cfc7138287085633fc1f488f3030a079429082cf11aa186c30686390e721ccc38d86e30a4e0ffc2d3843b122523ce040833f1c4e361c0f288f29c57))) (q (ReplayFast.packedGroup 6 0x2ac03f8ec89b0b08bc1518271085623c46c24e85843a09d46c2842b08ca1f4e26d8484814b16542f6864f0ad615c42b986030a0a141c28585090fa633a40da8e85014a08741d284db0cea12dc1828ebb1d56232413440a58b2a15cc674850b0a0e09bc0da85ed0c9e17d42b58209045a01dc1cd80a50cce025c24086749d0b142c2ca857319d2141c0da820f04ea2b5c5358acb150a0c74015803b023e057c54e8e85157a072406385c504693a1630185730b2a33a4285850704de0a5c0da85ed0c9e15ac2b8821d11e20e923e9c0470b2a17b4327856b0ae215cc30187d303b63a1426d848108fa0e940668245014e087c04b829702a23b2675d8ec794623b160b08a9c9d7705940b38a2a9d0b19d47428eba9d8705945414e8583b617d4301816502ce056c5158e8514d13aee0ed85f50c0629ac0b4815f14622a74742c03101a601e41228d0901e20aa414247d38b2a17b4327857304123aec26d839b1d0e2bbc76187d31d8a2b3c56b8a6b15962af455c8a4f025600ac06385c5007a3a12762c1651d6d3b0e6298ebd063a0c6c5a747d38fa62bbc7618ebf159e29ac5658abd1572293c095802b018e17147424ec39d7e2b5a577caef162e06ec5814aef839206fc5774ebf82ca3afa760c2b9162d1f4e01e87d316053a1e1928e869d7f0ae45384ebd82ca29e275dc031008e17d42b585710c02180c1d280c900ee342404b848108fe3ad275cceb9159e2b542638aca9d733ae459f84c916893ae626684cb16993ade53e84cd14f13ad633a842f0cce09c45494eb3828a0c942294eb18d3a0442537c507150629e45388a6f0b8a29dc4e2c3810a4a2712757cac702ae2a9a756ca7d02ae2ab2755c06b00da0a3a4fdc5050a0e27d44fe854313f5268e1c08407134526f602d89bc93bf04ec08549898a0a141c4f2898793be14e44f149859312261c29d89849d5304446adcd5b087d399e2038e669d4f257c4ac89618a722582752c0eb02113a8e28789589ce30ca47444a138a0a141c0ef855300d60a3a508c5050a1639c2507ca11141e150c5094a118a7614fc5084ea18036025a74fc50f158d3a7609081109d3700fc01d8a8e9d33141428385d90a99273e09b8e96939b141428389cf0a76273274bc5f50c02141c284842d08560e3c1814e958bea180c283850b036a0aa413f4e938bc23a4633286749d1f2b445a184cd16953a36282850b03b2067a6c7c58305a6363a745cac707fa2b3a22cc49107de1162744c5050a120b92360c6c10d093a1e2838509082e0c12742c21304690d961b2832905c535662fa86031ab139be0198e6e9d0705c45684e81827a042a73fc0510d760b6a73eca4302c629fa73dc5050a1239e619582e48faf2b742878b188fab1414283897912ee14e44bd47d38a0a141c3e987d50a721f5a46ec0d511b939de0a2806f03b6075c10343df81aa0f7a73ac1b5050139ce43984a310a939c60eb819e936b19444d989b495332cec5a6840b153139be07580791a1126f603280d701a226f222dc33d08b539b603b80969cd718443274e698b3a18646814b478c2a2d1a341c683087d399e18d84c707020bbc36683ba8b23164428d4e6585860b92731c3490749398606980949cbf073c0ee853284af095c0f882969cbb14840ec851a9cb7165c1054e59827e33826b2c60b1ac9395e06980db06ed377606c8ddc96a310ec30c8b5109a139560658da29ca7090c62b4e51868611ec23a434f8c0a0d3a727c57903e207cc39e4e4d81ae35e2725c5af085d392619f83c71b811cde398863a8a07140c39b4e478c0a11842358ca5053939161218c2a831f07140c74e438966199a714cd09197136ae71485c69a2f167c281853f1b550d3e23c834f1a2d39061f884269c7b06543924e3b85fe18ac2134d6d8c4235b2653c46b194d38e62a1863699cb141c6724e37859e144265cc649197138ce25384729c5b129c6b74e2b849218bc13f4d619ac218da714c70b0e4d389e14f8cae9c3b38c46814e118e261bea6fec35b0daf1b5c38a42e9865a0ba26f8c6450c521bfa6f2c62d0c0d36c61e28d3a9b4f1d243a387130e16144c31c818b1b4d36a665087488e4b092c6608263027a0412387c70f0e4935962a185109ac31c3c3994d518e2637f265bc20d041206540f4802699431c442e44b51996e194a5a3c5911bc92d063248df09663008400d811519fd2bf610a81a495f70c1418082c71c3903ce07a80f30c0d2bc603b80c9012a025c1dc80a9118b0cfc2df88c495cf032c0b94ae5957619f2361c1390d852b361fe80e102010df61be856706e90dc61b883630af51ad612b81f105351a9e09d810485eb1a9c36241a78a4a069c17a86d30d692aee34381a5151b083c0544a7b8ad215e41bc45cf86620f9c2ea85cf0af5281e19985530a4215542c28552927b1b4c34f491387fa0b0416a43a781fa0ff4133893487430e841d346b789ea05da2a2c5b50ccd08d634286b70469063e01e802d0302063c0d386870d4219f42a2819091ef102443c48dd86d20f9a46ac0691c21234e0878009034923462b1856d06f1232e465843b08722342465c8d3086a2372462c5971bed1a5635d86948a8314e44fe418f805a150429c818e901703a408245b98c5a16e40d985308bf3159c2bc820486d716541afc6130c9d0a0e1af836b0af509ee14185f904f5) (q (ReplayFast.packedGroup 6 0x141428585ed005e0c5c354826304ca065c01a88c90a9213d43ebc0d70e0304ec0be45498a0e14142a68ac115ae28c409881cb0c6a058454e80eb020a01540998d09150a01fc01d8a4f016a1522354c70109ea1aa44de8dd68d531c0427a867513be15cc282850b033e082c069817d026a3a5435447018a0e14142a68ac10fae2b5a354c5070a0a153438087d715ae13d435447d78a0a141c31a8ea68fab25844af47018a0a29cc58f83fd0fae24d212ec22d014a141c285866f0bb608ec2ef823d047206d412e86a982fa1a1e09a839684bb142c28381b50a0a2b045678ac715ae2b2c6298ab9026200bc0e58635007a09744648a310182152669b86b90511097630185050bda2adc1318ea2845b02942ca85ed0c9e15cc104822d02da13d409d80d102f908b62ca8573040a082405285ed0c9e15ac2b886030a0a141c285850904ca067c67a8e8d00da0194034825d0a921a1c181822d09b6120473683a48d0f1a1c26d84f513891a1e0be8a6e8a9313c446e425d8cde08b60be816d95820ad455e40a58b2a17b432785730a0a141c3ea80a5199e077c2a685530b86176c033830b06660c9c1968eab0412081412e8ecd045a05b45658abd159e2b245358ab9018e04ac01f81bb046a083c1098e35149d05b611680a50a0e14140ef8553065a0ccc2f685950a9a3aac2b985db040a0974104832700ce018402c86690cde333c32785f50c063b2c03c852d1a120d4c07882851dba05b2116c601014a141c28281df0aa617b42ca854d1d5615cc2ed820504ba0824033806100b2193c3018275045a09bc03b8297152505b60b28a7114f229dc53a8a7d1502030c1608e66814b16542b985ed0c9e1f542b585050a0e142c0528b1102da1cfc67488c9045a1784067807705b70da404b416d8b2a15cc2f6864f0faa05b458880a515720b6c2ef836901aa08142968a1104ba0ede7698a9c85b716542b985ed0c9e1f540b68ad7037e00f45888031014a19bc2e1856b0bc22b2c0ed81fb047a0c7455b8edb03022b1c28781910d421aa435186870e021aec0d485490a4a2b2402383b70a5a39bc1a98a6b05b63acc74543b7808e2b1c01685730c06141414d8a9d1db201bc1928acf12ee10f421d867f076e0b6a76cc13d1da7057c535416d962216542f685730c9e1f54052856b0a0e142c7698ed90bc2076c0fd823d0e7e05b276ec52d08ca05fc25f4edb8a0a142476a4d55838a06fc56c46df8dbe064a4a6c02f005a2b7a4a5c31d06322c9a0b6c66f0a0a14244a5813d1daa09dc4a6816d02de056c54f8aab154200b40e2831d007a25460c08d54929b15cc301829b0a0a056c54f8aa70a1e25da4a5c6690cde17d430086030a0e14242f682691d963aac147852d028a04dc23f828502fe0c0c21684b91d7214142838951129614ec4a64ed98ae6177c1b480d5040a14b4508825d1d9705947654ed382ca056c5418ab51d0b04f413b4b118b2a15cc10585ed0c9e1f54508825d1d7925a605e80c5147d1f560a084f502fa035c0688208814b16542f6864f0bea15cc30185050a12029474282050416076c06982451da604f476a8b1109020da433a8105055203ac0748285043a1f542b585710746180c2b982970a0a2b5c5648ab7158e293c565850f070625a2588c5950bda193c2b98e850416029410281db1da604f40698b109daf006c0824ed586da0b9a769c6030a0a14242f682691d560a3c0a281371d9e0db41714ecf8bea180421685051d9e059453b8a8314ce29d453e8a6d0816143c4fd89f90a7e27da768c3fd139b27344e84ecf8c0217b42fa842d0c0609a45358ac9150a3a2c567840b12653a1605285950bda193c2b585711422097474284f11d7a0da406a83dd012e01dc1d48485096a19d2766c02b005e29d2742ca1104ba3a140fd8ebd9d763ad65358ead82d228c2742ca1104ba075c01a80a50b2a17b432786010ae6180c1048a6f008a09bc13a822d052e032403b8a93812e342423f8a9294df141c75f8ad715962b2455c8abd0a4a171445049c58ad615c41cf850715ae2b2c5648ab915aa2af42e289c4845b15ac283850b036a09bc11649cf802a014c04b49a38ad615c41cf8a6f150108ae2fa8601084e15ac2b8839f14d62b2c5648acf1d16268c56a40a58b2a17b43278573045602944e782051cef097450849cf8b2a17b4327822b014a04f401980470ae6076c147825d041639bc069806f139e1204588cea10209273e19086030ae60a6c28287d515ae2b1c55b850f10611f560b887d502b62ad23eac6030ae60a6c3ea422b808e15cc283850909e20c8c18288dd0416082401a81d701b639dc4e7806e814b16542b585730a0e142c28480a5060601b45888209045606d413783b9045908ae2ca8573162208242838509014a0c0c19083250616019c18485ed0c9e17d42b586010456361474280791d923ab4138842b09b63a42756caef080a17d43018285084a3ae47568ac5055e2af2756cebd1d5a031475a8ecb82b629a2764c03d0072294a742c5070a120c0c033856b0c020c2403080470bea180c04b8d09090211fc7424eb58056049c34183fd1d5d3a1633a8eb5023219941424d8580ee02b2115c3b904552c4630085070a12029418183250bda01b403380610612011c2ca864f0bea15ac2b885730c06190c1228eab04d207ec5888e851b0a) (ReplayFast.packedGroup 6 0x97a758c40b01c60442005c077077216fc0544003880e0e0417740018016000c0008eb09e5301b403382449e4f00ec09286809bd7066c6f5819c9e4b16c41224f23819e0e546c94f218b7e0e8a78fc58b0bc13c760698ef49e3715bc2bc83a89e3303541b4852c9e2f158c2b78204962307745884f15810e02142bd436781aa0d9a789c24d004d3c462d8833f0b1215ea787c73d1e1b05240134dc98c923722785c589067e35d410c8f09819a020a783c33906ad3c1628485070c0217d42138f0386460c0a780c87d10be12744444eff827605ca77ec5ef0c9d39ae2c68e6a9df733cc30985690c9d1bc6378837286eb0dd41bc858f1cc93be61f884b308e111de00f802307ee053423b4ef78be209fa77ac0790129345e31184371a2d324604881e901112ed65da8c9907063242378c597012a0df2376c2ed0a761bb21decd370de2110a163c3a1195212dc16385b70749069e1de86d0815702ac054837f041e069a400c25501f5175607c8800842b08542ea419183f215ea006c00d03213b3e1c08ece9de706040d24ef18506025a777c32500dd3b6601480c502423b621b3c367012d3bb626281749dd713740bb4ed9807619f216dc0d505b5175629281aa882f0c940a1841709c6112a106c5d50aad080e1018569041919f676c867c9dd324f41794ee785e61b4c34f81109bcb00840da82551bc93b9600d80949dc711942434ee1865a0b9276fc327060916460cd8591033d3b761b680969db31a5c0874ed381a2025a6fcc2491bf112de161832105c1088631384b704413b3e18782ee814302d40504ecd80ee032404b4ec581d2046a135c27304d6181a3c2c7870f0a01ba75fc0790e753ace0758cca9d4f004400b806e9d47003c00a806e84bf03bc082425b84be096c3034e95861e0e041dd4e8d80c6019c2294db3807e0b046d94e8b83be154a03dc07b00fa15ea20dc32f0272106c2254e6d870a0282733c2c10a4a0bc271ac0c901290b5618682c105de0b5435586ca844316ec3334219843208842bd4519865a14626ebc4dd02e935a609c841b0235355635981a88843019c03282e5004a067a07ac42101ea046a1ccc3991b05332e09f810498a706d400e80a896b706e40c0819080071b3c69b800305dd2c4606d8cca84c309847404aa582ca056c5ad4a938c2618440cf4a6f82ce056c5174a6d840a082c0698096942b33a4391827e94032d3c2648b5693fb01fc68449df890a193a4edc0b714b9267e2e28aca93371524542498994d604ac56749598a7e276a4abc11f01c2043a4a5c50712962624169899f12ab14e44cd494b8a8614ec4cc82d313c11cd6282850712aa256429f89568dbf252c599831516910bd66aa8d6915d905ae2ed854c81ff04bc0938a7c814b029407f816b032509760648e3482d705ac17a422d8c6a226a0b5c5730b2a1b7c0b5820b03aa08220b5c5950ae61b7c034806500ae142428285ed0c9e0974172822d01fe05ac3d080790a5a39bc684848101e2114c39a81d51d7d1cd62b985f50c02141c2848205047619d47678305060612dc21546df8b2a17b432780a50dbe014c39a852d101711fc5f1473580aa005c2ca85ed0ae6180c282850b041625840cf46df8a0a16542f680a50ae6180c28587350dbe018c069880a8dbf165405287350bda193c11680ff13be14b41b48e6f02ca1b7c541831d14f1277e05280ff056e27160b38a388f4300d4018820a84bb08b407f80a50b2a17b4327805900ce01ac036830b0f420972405c20b033e09dc13247a18e6a059436f82771d751b7e30185050bda07ec2968e6f04c629b41b683691d9a2a0c5398a7914ea070c287812d018a1e8436f47358ae6180c282850b0bda08241028e6f1015097607f80a5056e097217ac0ff045a02942ca85ed0c9e097476586030a0a14242f6816702b628bc55a81fb1daa098c54f8aa71c46143c556863512b109760ad8aa4845b03fc05285050a0e15342ed8193856e0ae458240ff8a0a141c17a822d1a4a02942ca85ed04ba193c276822d0ae6180c17a895f04ca26f410580d31af22b045358129156e14242828e79158e2b5c39a850f032624d412184530d4203fc20281390d2e044454249bd8a0a142c112495f827e114a17ac5050b2a17b4327825d014a15cc301850b00ce01ac03682f512be08241028097033e006c4b0c10504c9257e036806b00ce13b4282850b1a56257c4648eb5146204140758ec492bf15cc30185ed0416098c2968e23076d0bd612e832f064a0ccc185806d0a1214142ca85ed0c9e39e427680a50ae2180c285835306ee257c132819f1a562b1c5648ab705822b5c39a850f03260bd416b495f8a1214142ca85ed0c9e097473c8571065e0ddc2768243064a0ccc03680a50ad6180c2858e230a92098c46485e10bea180421886031d2209fa35bc0c70172297212ec0a50b2a17b432785f50c021414283850b0a12097435b82e500ce01ac036832d0642257c39182e709020db40be8ac1159e2b5c55c8ac91d6a18d4292854913c62854216843513f9257e284850504ba0b9c28485050b2a17b4327825d05ca01b405285f50ae6180c285836d0416067c354c6a904c9202e132819e8d6f15cc28285091daa0822354c54904fd15062828507140215044fc45498266202a12ec0a50b2a17b4327822d04ba1adc5678ac70c06)))) (q (q (ReplayFast.packedGroup 6 0xffa7bfc33f0b6216241cf8d751cca3dfc1bb4f838c5e36227c0c5ed0a0a085a7bfc091012602a27bec07b0131346e2b88606849b093468d4f7b869211d27bcc231040d3dde2c7837685af143c16b4f7582ba2e22714c14908d638a27b9c537059e146a7b8c045008e14d27b7c1a50d631ac434e4f6d85a6100a7b5c18305013da60c181b49c83189c7204f5b854a37127a6c02b005e100a31cc53f0c3618e21b7c25106dd3d2e1528cae9c9f079c79940ef81de0422706c349095211d2703c1ef03d6009a6fcc5d502991b5e36b8e0c9bcf0fc43034b618c1a2d8269ac60d1eb534061f58de699d316fc1a4857a99b70b4c2d24cb985ca0df2650c62d03660a02623cc9706aa2e5a610c2d3188d2d8630e8c208e1f09cc13045c78b3e150c2bf82d3075e169438785c683332d840cc883a98d307842b0495b867e256a62fc5bd0552153a5b0c19916c130ce00f802302992d863358838968f373c5a38df9058a2d825b6cdcf168e2d8619682e0944f0f14511c33f06f105562ea8154926318544984a2185720abc6214a1d85a631a2506c58919b506660cc866d0cde22c24cbc195041506664cb8198941723cc13f4997854a265a4d0c1e704960a6a4cbcf351291258e2cf8d3492b70f141d249498cd61fea1a7ce4f069e0a6a495c5bb085d1afe5138a1d0a76288a35ec54314490dbe152829d0ade10ba1b0c36106de15ea28ac60f05a61454210c3ed08b906667a587fd1162066445542bd8e261b5437b4199814a1654210861306d6354423e844903ce092c14d8a6d03321af40cb818b028e3714324892b04ee09941438273197217541f4814f00f208241188245057a019c79c46bd8c1a183c51042bd857a288450689a10afe0b4c19d8f68857b1af415e86bf0a86227a35fc16502ce2db235ec6bf0d7a1c4c68e89490afe150c28949499416265c22ec33b08b924ae03188d50a5a0822210c4490841246603d80968843079c2ca87a1014a1084240864b08fa1b0c0a38a6d123208c40ea824500ce014c76c8d11033e0b847a6851b0a6e24ac4a4862d1972160419d83ed0596117468086fb0b32328249cc16502ce2d8248cc1e714da192410480790a5a019c0328ed91a22053c0cf85d50c5a3d3247dcc5f057230ca361c1e71cb5108647d88d51a7e079c2ca864f0be20a6c2f48e6b0d86108410580d300f20914674828101e2046c363ce2d029d1b0e0f385950c9e17c473588d51a7e0a6c4ad857f046217a449c89630a8629b40c58cf503aa067c2898281048a008435a86c70236019c06d80d70e4e129c2ab84ff0b921b0c2cd85a10a662462536ca6d00f2082a210c1d503f6091421080db06f931a62bf85430b4a1c3c2e448fb98d208cc47d4c699cd6079c2ca864f0be20a6c4ad820900f234342f785e9014a31a40498f6b068635bc3958d0509ca17043788e650a32381a7b5ccf51db2053c0cf80f103ae0a02634c097084231a4169892a9ed3117428ace110a293d9e2b1856d06e53d967a2829a9ec7164c6d845118c1e15fc2a183ed05a60cec2888e1108b93d862d085c888930a8c2244d11803e34427afc0671ebb01ac0b94f5b8c3a10dc31d4f59808e0bf40134f5783a206d27aac0d51de936b62b785730af236b27a9c0d702e53d462ea814e9e973d447a54a05896e146c1938e5c9393036c123449d941a272424e8a049ea319ac14f8f350ff93d3e1148d45045d3d361708e5d9cba155428d4f4b853e3cd414f86711e9632be657856f0a9d3d2e338829f09d213842568449117a0904456887b086e0ac46154d178c1a345a37ac2511c1e0fc40a583f70dea06bc0134f498c3218844e84f478b1216c419f8d75073e38d473283769b6b35b41f7849f1b6a1d127a2ced9042d3cae03c80989aa3120479549618a86182c2bf8da91cd208c43a48d510409085e125896101d6330410b826492c3092c392819d00d2075c4b04f4383da33ca7a0c2331b513cfe1a184749a3718141278d1b08f13cf61fb834d08e134161a18d049e77079c10246b59db21ad279cc1df0aad36a62ce857f1cd2150c6d44f3583ce32ba78bc1e30b1615ea180c1790b720c9c180467b8b160d2433d4e2d87e238b272dc251053508962cb8e5b044a082276cc01d0042053a703c52f0a6633d478b49b987b226e24acc54312b1000601d80009bdb19246f64db38c92381a6a4c6491a9115d62ba8f34861b0c346d94e2f8b2638ba0c6c12f031936263248d888593011c1644ec580c609da10ac1bf042937966908de49d63038c76c4b3180ba2cc2503c1df140d329e2308ca69abf0fb46af4da58c1e3692736c1251d61000e1888002811f02fc0474e67817639b270fc3191ccd37e62828df89b3f13a40bb4477869a11da489c31112252b360928acc9923186c6cf41fb81a607ea1a2c345192135960998ec48837137c20d451983b214624f6c1b913d916962bf8d648a0716942814d8b8c5a387a464c1d511911cae2548d8a8a53187c2944723823e1caa38bc1cf0e4503260f38716801703240054e3580ee38d279bc13b04ed39961908e649b0b03246c245458c4a15126e7c6151b9d33de1908cf699db00d46764f358baa021c0aa4f33854a32ba789c24f1e253cc625b852e9e5f0ccc2294d4b83b6352a0fdc1d503f6091a130c13d04c13cb606a809a9e57164c327426184c2) (q (ReplayFast.packedGroup 6 0x14dc71b4def8b6237ba6dec1251d5136763058e3892430ed44904ceb8c8633aa281c53f0a05363617f84309ac316a4250864083fb30cc18141f583ea07f42bd42dd8b1e345416e80269a27152421542dd85ba0dca4b7c60d12dd340e0f3823e99d716fc37445a58c1a0b4c2d2440f8b5a103a66dc1db19dd3346125826901d61c92657c34308fe253c5b9c5ef08e1152e2c386110a952d1e2598e408b4b150c6b085a484b33a94084825905312d063068d9c92ff14fc293497d8c321c8238ec71d07c635b24bdc613168125de1e38f4692df0fac7b9496580f23b4a37bc3390ded253e2c98d8c925b16b4316840e924b0fc471248fd9e2a0532467c8930ada3be2461ccd10e8d22e62b782088a37161428d45298a7614a2402c58b0411172e24f88728a3b0d0c77c440f8c3a10dc1f586eb0e16103c6de8b608a2722e4492408b81162062200c4b318bd0d66129851c811710042e5864706b2092428988050c261654052836b0cea022c0f38dc5134234b40a4846708d233ac13585d304ca0824417cec50a59022e1ac8401100a172c41785130cea0294689860d12ee2594169808b19b618344bf896f11fa18642d583eb086e340c7c48746905f09245b68d9b1262008c1468104900b19cc289c2490802172c32383590c522d1c4028f5b1186184c41783e90cd225dc4bd896f086e144a461c4011eb625f2402c4010b960fc4402882f814a2dca402c5cb100a20ba45cc94f075e24b23c8c6270c0d1e3e1f884b308f1100646785cb0c1a11244728df90f1e1e4445c88d911860fac21b861d0c2632bc47385ab0542340c3a386e50e1610046ff8d34995f09446968e15054a18a47148cae9bf3230c1288d130a1615cc7c0829a900b0a944024df38a9210b2689c64707e218bc6894d39806a00cc1344d138c261bfa5b9c6131be1250e2de88938c4e390a402c4b30cee16bc2a745cb905e1fcc0f385cb0c320d641288f3508920a6c14f8147108620141ac88930fe6250c4efc48506d5254e1508b72900b201421085ab0dfa1d2c68148939bf2172a2a5c5ad0a95172e44985cb12a5224e44983590c26172c4ef4c699a72193a2e5c5cb11251bde36a87130a02160c63486f68bf3344c4f9454b8a963cc428d408b8b060b4c2c386430b6608e437481e3066e17e4104818b011637f46f949df8cea161c4ef4df98ca219ca6fbc6fd13e5172e33485ca9ae712846b94d8d88fe193a68bc5b1078e17825b9c5ab1a051e360d8871886b320643c685931b1a090c1ac861302ee345c41784490c9e2dcc23f84bd10e637dc24f887e9bef10dc30c865718ae1d1c15b8f869b1b20646c6878d08fe164c1af4d8d9a2e206430c882f0f1a164c1ac86130cea363414f887f0c26112412886430c5e20143b6876f0b5636246f68d03028e1fcc3a280a51a3a3c444b98df49b1b09443178dc50e5a0a647a28f91168134ce2e186749a2f0d6444a4cdb92fe0a8447e4b73854220124b9c89510fe128442a49678b6634ca470c5b31e2d1e361ac86728d53045c7974477885610a42fe860107ea0fcc023878c86b30d641a188e112e619dc23f8ef9048611dc4398437105e393c354824118dd11de1a1847f1df2112462f84b508ee0c044b34a238296052468449799e2a37e24bac6110a41259e4b789671a2e25e2180cc5f096a0c024b9c8e1111d0d66470865106b123863348892919b0f1c7bf48c18a9617823c6ce070af51e2e2c483c714451ce61e3833f06ed0d661ac85cb0e0a230421d8171101a0a9470a8caf028e123c33c47059c9e20322e5c3590332172a354c2331171172e66d88c286b306641ac87050b96220c2e5843b0cee164c3548739054e233239cc67708761aa40b882410c52184c466878d0f1622dc1528233168205dc72246a9849218a43098645014a1ce44708df112ea0fa428945cb8d5210ec33b85930b9620d2354c3ed087619dc2c985cb0fce092431486130c8a029447085131061172e12486290c260a942e582870d51172e30985ca9247098c130826891c324c41308d9a82ab3c540aa4705833219dc1ac85930e0a25cc39c88e08e0b0664382882f050e19dc309824b0c520a943544705833219dc1ac8705124620ba4a3c16916e5248e21b86770c26164c12587390c520a947998e150e5a095c2b981f3042e37c47c88d8711b11ce63098645014a37144d0865f0cc61c1e78a8f508e0b184c2c9882f0b970a9470a8dc5195e095c0a3848f042e3e3437c8df486b3066433b87391b1a0d644a384851246172c735894486b3207440783ed087618341da833b0b0205c426a87090e0e1c1436a86e51a3a0d64200815d084136363f98cdb9c9e20ba39cc1990e7119e633c8df48e7319dc242873306d61f9a399ce6b06d6184c125864f0ad23d92374c595014a37da371c2331ec1144e30685430afe144c31e828704c61ba413245138e721ccc38986e30a2610040c580fd04d117962c685208b4308cc2d045cb8876183466d85431b1a1c4c2f287390c6d104e20982428b4316842e54f91806e00d429046e981fa062c20086e90a250a9e1538f429b1b18341698d8d19b53e3e2498d729f1b1834372870b0c7a18ec29b85e51aae146a6d2c3ed1b4936867558da09e9f3d3c0d78d189f170d0c1bc4f898dca0ffa7c3c70b1a693e1608c83f501f53dce21b8b611ee6) (ReplayFast.packedGroup 6 0xc1256ccad90a1e2bd2477c8f50a7623ba1cbc5f50c06141c285827f0e2e0e5a680ce9f156d33b653883fd1611279e28285091dc1235e0cc89e68a03141c28485008327064c33a819911ad32fe0688efe83270294338416d832605b2651c1d50339267e56b899f1579324e6768396992313ec6bc4c8b8ae214142b2850906520de41734c89958e28ec0ac8aa693fb03c44fe49d993b2224263ec3310dd9276604589d898eb0cbc4dc8452976f0cbc6a647378c321254306840f0a521cda5a0c359197d27fe2f485ef121d279664d8bb70706324a4f0c62707e2243a38cc3490e3126ee2dd833f0751267602a805908a5112e02c80550895263e2d8804700820cfc69e49318c36328a491c5a91d5118962da86251ee1244602a8059089d243e0218047086124262cb8db09207342432381e10c0e0fdc71e802691bf131c61f48a9812e026c2c5807a9127011c777478f81a6036c53d478d8b2a193a3a0c78f0ada224a394c59503ce388432747198b760ea2389c323060919063238d1b08f1187e30f86408def1d1c4a946ed8a0e14142a946a983b2067232ac9a1049624c47428d9a8c7f01e401346158b560a8432046138c8e379a2e3c9b3137514d60f089228a6333b429a8f410a610f4e0f0824b1a720f4a2d0c4cb18f916062c085a08b4b0cfc71c4561807a234a0f0c1e10c261fec7ad883887a70f4c4d045479886199462d452f8c3a347a280c32706050fae1a1847b06e50f4e6a48dc4867315e41b941e19da60784174c19910dd09f630e8dae83c3184c41c81e10a5e0a7c6e287fa83c3184c41c87830efe3d1c37b8e3104fa123c30c89e50c2a18242f785e903c20d24354847910f605240a5843709320fac0458d6f10960ba42d28d8f004e14dc3c641e18c2609f424786f710723d1c71886190c7e27942f7885d1bfe16a40458d6f1096171c19c88a903c21d241e941e19096160c28087130ac2384c0f0818b0a8e1fea297cf470dee38c413e89e50c2617bc45286ed0ca90ba62db86150bde17a417d82cd05d214ba354ce291bf636343548e3a8cab123c30c88a50a7619543a487470e261c2c5a08b611aba21046b7808a8ddb09f42478f4713ca14ec37646f79e8e38c413e8719092a022c24f84a1091e2794309885d0efe1e0c43d86f7114a14ec37682a11b4a20e2376c6190c1217bc2f486ec8e33184c44346f78bde36dc1e686fa8ddb1ca432a82eb0e8e109c3858db88a5334bc3a043e39f1e0f8c4f0440f8876022a13ece310c2609f47b6840f0e8a34746fa814713421fea207c40f1ed909f613e86510c2619c213ecf6d081e09f430986ed08922442207cf470c320f4e3098e1084fb3db47a38d8b1c62022c30c89e50c2618242f885ef0bd21d243a387130e361b94385840f0dee1c641e9853b0b463244293852916c20a1c0d1898f04fa11ec37682a3196624221e9c99d13fe16241e9847b068610dc1f58d5706e51c661698b411a0227fa37bc40f0e921c4c7a38d8b1c62022c4f286131c5a212c5a088a4881f3d1c6c58e3101163db43a487130b5a17a43a3840f11be17bc4f286150dee0b4c6a085370e3214bc7328903094e322c2768c89085618d413a8c74920717a47a38e310e8e103c7b686130dda243a46fc6130bda38b468288de8def3db430986ed0892240a376cf730b1616ac3a48f471b1638c4045863f13ca184c2f688870cf6217437b884b1a0a38b42d6887b114a10dc1f586ec9ee7184c3fd4f6d8c2620e2718c61310d9367630c897d1c623672487c5b9121d38464a98da5889220226c5c4c50ca23b4a4bbc1510a5a079c10448cd81a614b237dc2ff1b1a37046c581191a4d151e2c58a6d1341100e466897686b70fac1ad43ff87da3db21adc43507fd0d5e19d83ed0b060b4c31f85011c2227cc6d286fb0df21c4c36a85610dca35041ad83570b46100c0e2831d018204ac2a34f658a72228a6dbc5b70c2a17bc2f484ab1c760bfc2228db69ec3167432c4f478c2622b27a2c34908f13d0619381d90aad3cc61a184789e5f0ddc2464d498526352453681951a313c960cc808a9e2f16242004cbd88f632f2769c6130ce5279630a8613113927862d484a10ca5277619e8ed2930f27744f2853b13c125664ac8986943f19440cc46c18a7e14e450f45478d82151a708c9f31c22384a783c3250609258e11989629df30d2425a84709da716a46da4721893218843904ea98c32194a730c5e10b0e19ca502c2ff140925465b08e311ad9234e0dc89508d5f1a6c35788d29c9b01cc04f4e45819a3c2479280ae86570cac01b8041019a352a36bcd4105a61b5a721c0991e5607cc14d4dcd83da37324b3ced71cc1116e249845a880319244b342d786320b5a180c401060133a63238ce8941b191c5064e4185423d02598c055166123062c288c09c27183c70947398b121ce2374c6430dd135063078d409b4f13ec7264ae5807a2b921d3c287074d343e3248d0e922f182c6d340ab837e02aa484c90f122e0bb44844e078b06381a608cc1118b538e61e3839e92df1b94385896e9c6f16347c8451d88fe14722d2c8a90b4a2272703c2d31c0d38a625383f1069232d471d84eb1b81381e1d68f069b57166c29f8dab1ab9258e2c089629b1b18ac6c642c385860b8a6ffc49b10b937f62d883a289a7126c26948c18b5a23026fcc5e106e6))) (q (ReplayFast.packedGroup 6 0x1cc0dc8eb303b906e630185ed0bea18043208aa700e2013c53a8215043e06e4563421f827e35ea10ac07300e22cbc0278a7503bb2ca42648ac703a304ec6bd4073965e01c40e88b29042a013c53a85f50c02180c2f681dd08aa190478c8a3b043a01cc52c421d8082281a10ac405080e08445924073965e141c28480731e0a26a41848387164901ce597837f00e617ac25242118a0e142438941dd83a22cbc0278a750bea18042a48487151610ac0528d8b11b10746038804f14ea17d430086030bda04fc759864103a235ec56341d1809e29d47598aa7037305642428369147501c60bb8ac700e206960ad8aa680e305dc56381b9164e2cbc0278a75006603ac7598b29025e03f40d286ef0d161a5c0e8804313fa342452c80711ccd0746594812f02262a2a0dccb27165e013c53a85f50c02180c2f684cb098e2b1c5948eb30c8215c42b286a7090e121400d80a506ee377404a41ab8a922a2a0d2cb27063603f40d1c43f081e110a07ecb2f009e29d42028d8b1aca2a2a027c04f163203f45848211169d063627a8ac681fb03f451d816304222b1a07ec04f163200c406981d103462bd402281cf01fa0e5c0d28135164e01bc27e8d2a81fb034c0c6804f163203f4094802b0a0e142c38b8b21072e253469b86b905120acc563813503ba05f20c6c03d0072063207ec04f163203f40e381c3161233b456f41a98a161424018863e834b013c58c80b3018e02ec06080c51612296451d8ac7034601dc57a821d0151063652c8af5023f073c10e8d20809f0844563811f009e058c51d8f191659049e10f8da2823f2a9c08f815d1475036e0ed80db0bbe091a08fceaf009e035466684f31659013e02786a30056047c57a803d035606e458481bb04222b1c0938215041e084c52c825d031a0844644418d83722c2408f8af5005600f402786a3035606ec1088ac7024e2c9c0d482150426296410781a50d021b746d180b100ce018c1bf818d07822ca42628452842b2c9c0d281a9046908460bb84f5165906e60dc8d49158d06e60dc850b0a0a232456f811f15ea013c35189ec83a3059456341b982c628ea0d5cb270a0a142c06380c1161228ec46489ed15bd047e0d48b2703a2348408f80c701762c2410e8a5883530c2c0d4411f835609d4545811f0d0e00ac69b869d12ad06ae0e88d21041e14142858d570d3a1a3c0d58b09043a296472680a314760dfc1c188c9164a2b7c28081c5166506ae13782af1641013e34c8d57009d06a628285071d161b7a0d2c5050a0e170c2e2854d1665013e57a803d0d5a00ac2fa856b0a0a15942858d25008609c409b804f0cce06e45998313037e06a42928b25035606940c08adf006a28440eb819d014a19c4339823d13720c9459385e1165223240958a3b018219fa0d5cb210bea15ac33382a1032506a65908507035606a41088181161220cc56f89bd1b8a353a0dccb2f164217d42b58af50ae218042b985050a0e333c745816b164e0c9c1998b0904522c941cf84271652084420383811209013e1388b210d5a141428381b9009e049c0958ac71652105c6b48b250036085459983331d15085610a852514b206ac0658a8c837309c459086ad0056141428581b90aa22c4459983131a3e2bf40c08adf1422075c0ce8dc518fa296405c80b51a3531f6283850910661494592839b084a0c2257ecafd0352069452c8525041e02bc1cd8b24962306e41388b21026e010c01e86ad03be31f456f818115fa069452c820f042202a4584800f00ee3a8c51d830b162219fa63ec1df0a0a142c01a806f18fa0c2c593867f0182031c68dca3b11922c222a8c1bb037e2c246a68b32837304dc02185050a0e019c6c781b9037606fc56f8b091666346c2a84d8f8166019c01e85050a0e19fc1898e8b1665349634c8d249b1710142838509081210345948f071649355e13a8d2592ae2a2a68fc03d037e19fa343c03d00762bd413a8a8a8347068c7a982870d0d2c4606080b5164e29640208b10929b1414283830b06263494599431386162534189841d164933b630185ed04ca26f20eecd4d166618d427d8b2881430c2c0ee86de80e701cc28385091cce0284593837f070e3c0c5924b4f85762b1a562c0b70186295229cc53b0a72229a539c0cb1dfd281e019850b0a1201fc0758026938b2b040b289c51cde29ca4ecce6f00a63bd24e4c9c915911c7e38f831f063a2cfa38fc71f169d0d96282850906c9272655c852515ad253618c831f165112c62838509060a12c418148f5964a143c57048ef947629041fe8a2a847b15942b987a10ad601bc11e8f1f1a3e0812475c1db1391239e6808ad691af33b458748d39d460252196c33303b9064e46b81930cde0cb22edc549072d0cb647581770bb60cb421ecec115ad0cb60bb85db02da064c0bb85db0bb2235c05285050a161aa428385ed065a3a2c4a68a0706160c9c4ec817115962adc55e8ac9159e031c01f88f5055e10f456288d304de2ae20eec1dd0dd9176e475817711ae02940c985db15ae05c447348eb91ae0294282850711de23aa6a7c5050a16328a46bc8d70ce50cb6282850703be0cb26a6c5050a0e05aa196c32d0aa535260a08f529a830ccc3764d3d839e3482697c06700ca1bb268fc0350ae61594104819701aa01ba68dc5050a1600d40ea8d4f033910762838509083a) (q (ReplayFast.packedGroup 6 0x39dc09e8e890d0a09dc033806d07860e0c54f8a4d0b861714551811f048a2a84107818e877b0dfc53c8a6907860e0c2e28a491b2a29c20d1c31d000204bc143802900a21b8437981a287773b6c027402b847a013c1b2871f036e070c258832b063a000409785050a1200ac02886e10de617ac76a81a3800204bc02783650a0e28fc51e83c31d2a0e0c2e185c5148a28a451b84db019a076c12381a3014a0bb450b432b863a00040978287009e0d9428285091d120b9c035836d12d200a402886e1077628fc0ac81630d0900a6015802d00521544515431d865609d474d41c7816606ac4b480771db9070e0e180fd81fa291a0e1c04f1db608f20dbc04f047a14142848689036e3b5452341b7809e08f40db868900020c741b2871f0a0a14241738e6506da290451f8a390c6a133406281c30a923aea0e1ca3d007e29042fa8601085a28b420587c3077906de2fa85730c0614142b285070a1606dc0e181c9039607140df8b0515ba2bcc0ce8ced0a9228520e1cb1f038e070c58b8aed0bb633b207ec001009e058c0ac8a8301fa2ad2344c16700011a1653c8277155517ae0b18000896312c40274551946639dc51c423d847a154400045dd955e055c53f455182ca29fa11ec23d04ee154210ac04304291546000854182b62aba11ec23d009d140606180bd146d110e097812115290cae01f803d15ed027604e8b38863b04bc0968b1a840f06dc69082f4835703144ed407593aa14ec4e94001809e01d4280800081d3177c33b40ab8a8227ec29f853b13ed023e2838735088614e42a1895c8003013c000807514c213d40d540758002013c2828509149e3b847388ad70aa22adc0e2802d15960c741038e7b159e02ac55e85dd018e01d43528f27150a09d44f68ab880eb087454e868915a214142848ed505ce28c41a98075011d02ae1038acb008200dc2858509065603045188077004e03a41cb820700821424285803715960cac0608a3100ee009c0748a851cf62b3c2a88ab7023e2ae40c080cd15ae0c740ed8cef06422b2420580aa8657154408f8207157200f456b8acb063a2adc0e2802d06561a143598ab915ae07142828e6513922caa195ce7b159e04944cd420795ae2b2c18e8a6b0bd628c406082070d1e04a40958ac106562b3a347c551156e047c55c818115ae07140168d71023e2ae4066807f15c9081e2f58ad70aa215ac2b985050aca141c4cf85e1040e23a429c88ec8d0f0d4c173463f823e17d430182848bd73b341b68ad08bbb2b0456b86350bb9154656b8551158239c4282850b1cf62b3c31a85dd19da232410e8ec68bbb15ac2b2899f0bc2229a2a8ce7714d62b44756836d1d9914f60ef8cee8a0308f457344438a0e1f5439a421f843e22420bec05302f9105e5a4838316790d9e1bf849b12e50c2e28285070bba358a0d5cd2b1d1102765a5840b152d00060278001013a3b1c76d8ad0813b000404e804f0ad615c40d584171cf60d9425883a30a7a0d9c74485490886131426e828900e20c2a221c0670e010d9e027809d082e12c41b3853d0ae20d942b583a30a023bac02783651cf615440ae8a41147e110c5224551809e0d9473d8a79150229f4221c383088514f62588e7b0bea180477584268a0328f40ae8a76896314147324367809e105c1b28aab013a2aa41c183671d11110e20384c706150d9e5548571009e0d942b583a31cf62ab42fa860100ce01ac7768dd7084e2acc203830a835706ac027423d80d63a220d5c0d11eba3a22000c09d009e15ac2b88507000206ac11e807906ce0e9467b80710bea08f40c686010a0e013c2b58571013a01e41b383a519ee10c42218507009e33dc73d8288894b2d4c59c840d152d110e2b58571013a0e94428423d809e08f420bcc8b1d110c4e4d389b4847b0274027856b0ae2141c1b283a519ee08f4038c071168a0e0c59d423d809e39ec2838cf70c0217d4213823d05120c2c2628505009e142469582e4861713d44d4428995320a242038409151d0a2659b840d152908f609a8e02835706ac0278a6b15a23ab4282850900f20db46ea8edc831b010c07881a88003013c7388d9f009e39ec04e804f0ad615c428280011cca0e8a000cacb159e0c6c0d58a6b0256063405d804f0bea1804282850719ee2b241c1823d035203c42168a85081626ac4d689e715ae14f4000423d9d6a06ae07e804e831b2b2c567809d0ad615c4021804704522a141d189ef159103f60758e8900d60412038c385070e2cd2027cb2d00e20634038804f09e22c9a027c04f14ea056c5538eb300e2136c0d5804f14ea087452c8b2f070a15ac1d58571074a03f42fa8601021a10ac42842298bea18040218047085906960208de880e301c45638229034a19ca11ac3690919077609f832f08a101c60ee8071009e29d42b585710a0a1594283813b02ea34ac6ec80d701b2032c258855316122c9c52c83a3164a2ccc2f085c50706228429c89c08453141c0bb8ac7045205c4446422980e2077425984b502ee2b1c114817110e508a6283850906122c94114804f14ea3594545850508160bb45948857027e114429d8333166508a6451887905da216a0eecb2d03ba121a10fc5050a0e283a10ac0e91a1107760d28177158d0696052804f14ea059c51d89d9034906e61b48f2c80e73b5c04a4071965a2cbc0278a7500e2) (ReplayFast.packedGroup 6 0x14241088edf06120ddc5488a5d167e2d241cd8b4508120504555821d1da229e2056c04f146202b451e80bd01c228fc05d813b1451038627c80e0827702b451e80bd027613140278a31009a13ec00082cf0ae2159407e8377148a28b42fa86010a0e1424520842b08123b7c5238141145e087447789cc82831024000850501c636f443a82d3108104ee027816f1461038610880cd86463a5a05ec0ad147a141c28480bd148a038410880cd061103860568a3d017a2914743804f1462141c2848d2b06063a5c066c39b147e02ec51440bd815a28f40278a31016617d4300848f017a35e421540bd8bea180c2fd85070bda34ac16440ad945a00042fa860105d60b040568a2b01c202f4247840d086204ec0a080cd14520e1c0e140cd881a00041608049009a02cc6c9837f01990506206848f00020b042fa86010c0617b432081c310e6124c438413b809e28c427d840d00020b3c4778860817b013c5188a45027628fc0638a37028202f40b7c4dd148505060a08396817b013c05e8a30827729140278a3109ce05da056ca2d009e28c4056840d0816291452084e3009e28c409d80bd816605ea056c001058228b40568a3f017628a410e8a2f01c602f45228381038502f60278a310166290c09d8dd6815b013c518813b0166354c521404f809a000405e80b7009e02b44b48a290346047c5238a3501fa28f41608525035628b40e38a2f01c605bc0d382f3036f24f474e41a781fa28f4202840d0816291452084df03b905be05680bd035628b40268969016e28a4027811f146a068c52380fd147a14940b78001058201040598a2b036e102c520832f034d071e00080fd147a0b0410e8f231456291420681b79dd21c8a0d5c0bd015a013c4b481a3148e02dc514811f146a03f451e852502de01044fe81aa82df00042828507006a05bc3ed41ab815a02f402780b71452047c51a89690346291c07e8a3d0a4a15cc3018507053620ca0b7c50f146502b602780c5016602b40d580771c7e0ac4591413395761a82056c50b009e141446480b70002068c0568a6514a2143c0db813314be05bc0e38275045a295a0e3ca5f14b617d43008505149610b4205887482df02dc0568133036e296c000804f0346299428585051192294428780b314a614940b781db0ad615cc2ef88eb048a029411782a90ce105be52f8a650a0a141c52b8635143104ce05b80ad036e296c000804f0346299428585051192294428780310166141c1978133038e294c29287dd034d04ce1978133000202dc05681b714b60b0402781a314ca142c28288c914a2143c018804d0166141c021813900de073c5298525137e05bc36282d706a60f7c1f0841b0cda1b44531819309460bca0b7c18100963552099c0b7015a06dc027850b0a0a232452880310ad615c41d48215083600c4056850b009e141446480b714a206dc10a804306fe296c00081a314ca143c05986030bda297c0b7823714a6073c13a806f14ae04cc1d38a48846f00042878e1f0d961a8c5ad416f87920f2c05b80ad009e068c532816f043d08561bf80b714b6000402781a314ca143c2fa86010a0a292c10a832f0792297c216840b02de27c210ac0b714960004160804f03462994287804d01661414283821514be3a5c20582ef13ea1eec36585250d56294c16c81cf07fa0e5c037813d1491085605b8001009e012c05981c714a6387c29286d10d662caa0e3c045034d070e024804d019906de02780b7015a17d43008211064604541c78a61036e10ac27585df11b906de05b804f015a00040d18a650a1614144648a510a1e0c8c08a838f14c2298c20e8a5f0992297c00081b707fa152452441b78a0a13c44e941a79a960e5a07ec391022902b60568f190082063401880771a12037c0d380fd152d069e02780771a8902b603b804f015a351208ac5070a123c0a056c0ad006201dc02781a3022a2a6c55a821502ae2a0a08ac50b009e141446481a300ee02b41bf8395072206dc30185ed0bea1804320811f009602cc00082cf0ad6070c71f8667032602a4107811515b223d470f8525034d04561c88395008200c403b8d090bea18042828881093e125443a888b084e04541e28bb7046e38620e1c2db152d06de027811f000214142838b0115d62cec5ab850f0a4a225a0d1c331061502b60278077008200c4684850b0a0a232406f82db015903360668110815b013c08f8049009602cc5748aff030203f4056820f031f3dbc08740fd821a0124026800106fe0e541c884a51672044416080cd8d3a1b3c177404f818603145628501161a01dc16d8b128003013c73d804f0a0a1424770804f047a14142848ed5000100a6282850b15de232417a4001800200a475d402b819a049a014c029036e013c11e80010a0a142476a813d04ee03f473b81c51466056454f4029836e013c11e83650e3e0004282850900522cfc0158ed5027a290413b8aad1d62152454a402b8052013c11e85050a1229f4173836d0bd62902014c029009e1414284802b05ce013c11e8365000213341b68163147d00ae0008029099a06dc027823d06ca14142848eb71daa04f43428159147d00a602785050a121a1c027823d06ca00040e3823d009e0d9438f81b7038612c4195831d000204bc143802b077600a40d180510dc205640c78a771d0a2aa20c7c365077a))))) (q (q (q (ReplayFast.packedGroup 6 0x1643af877102de1d6c17183ad0ec60b4c643416f82de0d0c0c08053002a006402c82e50de1068e2f485ef085906063aa87830a0a05bc029801506d6025407d805300aa05d400b84c1016604146084179825e04b431d416f897e05bc0bc417d80aa05f20b7c08d02de1d7a0bdc047008231445d58383189505e625f87d90fa21ed4249816f808e01044f2400b878a36441d0800b11a1050e00781f11e19050611c8e348277086472241278c920cfc1e385890b62141c72482ff0802049c1d1413783c2099a099c133081e224421a887882672194430843910d503d609b80f504d9049e655839d1e1104561bf836712e6124c44440fd80f211940a740c18c5e12fc21340bd8c3a167c176853f0a4e1b641c440a7894621c2044c07f0e85017e03c86c70a59016e0f780a70111003e007877e806b15e41bb40318c520a946b3400f817a003c02d8031006a017c33480c1048a080c3c440bd817a03043d240e183c237c205ec0bd024e02f4007805b00be03f4122877f006a34343ca40bd8266003c02d805f01fa09143bf80e1017a00d472081151a1a1e4a099c77f001e016c02f80fd048a00d43d58d0d0f2d049e07e87a8821f078466040fd81fa161c060810f0f42079c3cf410f81821e2207ec0c10f45031e31084990ca502f6007875080ef2f645f384cd17d5003e00780c1017a1e22007c00f0ca21e646b5867080c300ec6cc405d8936248a01bc5850a41004e5ea8b8702ba3012008cbd71eea301a007c05d00b6017c03087850892004c008800f0299004e009877880670bb467d40138892004c33487ac802711243d487611e4a1d8402e805b0062004c01b805f00c2131407e86f9006615542ab80e118be01dc0bc830119ae1f3c1f689f308ae1ec419b8f7680671d8407e872700ba018426284530876031c2a18c1d00622e64019815d17d9031e01a80370b72031c2be851f0f2602f43ef40c7806200d406380e10fb61e4c29f859b03c616547bc85c8818f017c03087e10fbe186c6d580c7076a1ec207ec7610e16043c07e41158f4e03843d6410f8c3614fc6ae40fd8876183407e85370a8616e43ed80e10fc103f61548c5f0a5e18f4143877300be01842dc81790366155c13d80e1084a1f1a063c035006e163c2aa851e80ef01dc037848f18be3a8c75380c70f0a03f43bf834919d61d3207ec75d09461d9c24d876d091e1dfc23e84730892053207dc62f03c2092430940c780ee01bc7538ea3018e1d5a070c6111c6d031e0a78e0e818307841248d38817b078c2ca87a080ef123c62f80770f0902ee02280430c0a17dc14240ad808a01042bc856d045d01de03b80ad01671da4251875e815b011c021848f0c5e10c41f8808d8ebe12843b54077808e05e402280410086123c1d085bf198e0d2419f8f1b1b02159c1178231053e01dc317843113fe36fc3b584950ede0f3472e87770ef636a43b840778ed2127c3b5400d8a1e003416b404d86420b0a025c1f71b8501262468f31090d00260248009009e05dc5424009809e0124542800900020b3c2b8856509fa2a4405d8a4b1d9a13d41b940498092012c27e81770091012e0248009009a012c0598cd8809b000416785710aca0dcc7668b4301762982025c397009601240048031016617d42b585710c02180c2fd85070bda023403b804d1c6a03ec05283b9015202b424381751a5611940a18b3105920e7a056c5f50ad615c42b285070a1213bc26e8477073e3d74182408d8d6e295405d8b0c8097012465f80088093013c059804900962b2c05d80c7149e2af4093863e80970024024804f1e322b42024c009009e012402580b300020b3c282850b153a038c04680ad009a293c05c8abd1192068c55b88e7017a02942ef8241048e083c0e78ab9021e1ac477940bd8a0a227205ac38f022902b6046804f0012006c16d8ad0811b013c00485050a162b2c05d80c7149e2af403b88c9009e2adc08f8ab90302012c059813313d90136018850b0a120692004c0ad017e02f407080c1019a08440048b0b151202fc587840b009e2af40598701017e02d452a80b300020b3c53888d702ba023455182d506fe364a004c397017a02b405a804f0166002408f8ccd149d00261cb80c1034603840668211017a013c024804d009602cc00080fd199a2b3c55c89c915920b0420582f31dce1b440048d5481fb0e5c05e804f0166333454240cd8bea1804066842c818302f405680bf0182013c0598acb161a33341cb40e1815a0384060804f159602fc6d38b0c81c302f40598d79065e02f405680bf016a013c0598a4f157a03841ca85df07c9038607e804f0346047c4e48ad715920104542832f0166000416785f50c0214142838ad5086210344fa87bd1a02352c0ea8ced027e2eda05ec0ad009e02f407084f909d62b42070c0c1009e13ec56540bd815a030402785f50c0202f4216842b095604542748aca817b02b402780bd01c205040b7813b150a13cc54b416f959e13cc5a5414180020b3c2b8856509e20dea09dc4c5017e02d40278049009a0004282850709fa293c55e8ac90346047c160840b13920bcc4c689f50d920b4c377843e81c302f426280ad016a03040278001059e15ac2b8856506ee2b2c5488a5d167e2d0c26e8b45073e013405981411b262aaa05ec4c5015a02d4060804d00020b3c2b885650a0e) (q (ReplayFast.packedGroup 6 0xeda342c41d04791a0e12186510332393c41445cb876a172c1d788548cf330b415a8c388cb7317c73a465780da195a32cc06700c6113a32bc069089d00460088d77178e05645b44417882e29922c1cbd302d22e12109c5830426251c5df464182ca059c5b2450f8572143a31fc16716f118f65c48161180d18de743853c8c3f15942b9820a8c3b2e140b08c0283ff07dc0ff857a8c2f15942b982088c271bc404b45678ace377a308c5631171183e308860f17ad18460b3816516d1183e0b48b888bd7150c29f89908bcb05745c245e3854a385a100c2331165064610081908bb731445d383871891173e36086bd1435172e1da88428b93170c28983b11241171e1488606840700041018b1709362b6a2dcc5b9113614fc44b45c5867e0e8a2dcc5431ec90ce62b483388aab08cc3f143478aaa15340ec85e4860b0e941d083470609143e15b8bdc805b00b428783191cfd00e601d8039173d0ed61da83b1107916de11988b68b6b08cc45d413783c204dc66985548253048c09445a98aaa189403741c183821a0a2d3c6450c8e12f22cfc6650ce50dde2b2857106ed16665c38161180911de1288476861b0fb4186458382ce2a92109c15f02c22d72003c213000d16060b88818889b1cac23e8efc80bb113402e457d81d6386a0fccc5f0ce9066e0fc8185033514f62b8856b074506de02383270a79000e20581b70005157621a872109323312094c129025a2eea09cc1390aba22522bbcb9b183e05745f74575867e16dc1d1456d8086011413d44d18e061342173c4c505cd15860b4816717b1157e2b385630082011c1d4455d8b9621fa22bc457170605a45e8445782ca115a24dc50f0fe904e624d81391111126e24c849510e10c4e739849b09322142180c9b306010b9e173849510a50c0618983011411156e28783190b4d1566354826289a716c4731444d8e961134269455788d2053a2a8c1e118d1152e29a81e100d2075c12f823c89cf03ac0a74491881e19e222bcbd102ce2d8a1c8c16917010d5e0358dd2826f07640ef8136846303540fc81a580f63bc20bcc0c50c7618dc0bc8dc6815b07b470782a3015a06920ddc127092a36ea0c7c127092a37da003c1bb0d5e1a3404f8005000e063a093c4950e96195c24a874b0cb212543a583911ec2049c45085a90aa1049e09384950e96382c248412788ae12543a58f611c161c542ab86590b56195c31086170bc6196c2a584491cd616ac2cc8559121624343cd8915120e0d5c09383c7067e08c222bc4e708ae12543a58e0b072227444f1865b0cb226942d58cad1215124632b86210722196c32c85ab0921139e24a874b1c09115e1f6874b092a195c2f186590aba115c37c86e51e9a16ac31086170cb63d8470584e70aaf12547058391114512462488a248aa318842d5880710ee32b442c43578abe16ac1ab44e789ce152e47f8971195a25aa273c5990b56157c2628455090e112448386491ee2139c2c98ce5121a0944325847689cf125445383578a961e74480835712291246501891b195a271a1c8c5a30c3d09d613a83319cca002a106cd7504ba1e2a0e9c19910d90736448808b10c906c61408263039a3da209cc49110f9003e31685b71ee2348c17f8dfb0362074c00785fd074e0d2c6e083a90662033c04080830b9e163c106400f9bf6348c0e981b105fe18b42db8f7109ce109c6c6811902720e4400783a88a5f026404d801b1c01149e19d8db48a4301e40a6400f801e2eda28fc00f18e9145600789028a03003c44944f9801e2d02273c00f0df5138e0078dee85bb003c16e434f801e0d3a1acc00f06b112c6007897a88ef003c7c14473801e3d62212c00f0de90936007824c883b003c789441b801e3c3a206c00f1c8d0ffe0078cb687bf003c65343c9801e37b21dec00f19fd0eee0078db2874f003c6c3439d801e343a1cdc00f1b110b2e00782ca872b003c6524391801e349a1c7c00f1a310e260078d1486cf003c39e4365801e338a1adc00f19a9009e007802680df003c0374351841207a40f3814c866f021c1a8432b8c8a1e42190c5bd0b6a06d2186c4c50e6d00360e2800c861700b42b04301898a171a17ac59d12a108562bb8214828702140a142ef8c923732173c65106cd0b8e09a8dd685af183c1ff42d58b061b5a161c5830a29016e1a5805a84eb12047b1426d896a1c62134c2551f09099e0f08dd084cb07846e4426383c2098a123c1e104d108f60f08264846f12cc4f042318b1237e2116c1e1122d085e0f0821684333c5466f42158ad236b20f7c5b11e1507760f08cd0838f15c42ba41c3805e0c320d9c94b000106ae0f08724834f164c67241a5801e052c2b683491e9d06060078a231a8505be020804702de0e843c381a5097a011c0208349074616c4790876f0ed21d4c3bb87210e921c440d3875b0f060604304894e8303011c0208349074616c43bb87210e923c843a98711034e1d6c0c08373059e1d1c372835b0ec5069e1da8580834b0104023816f0742123c65a81a50ef61dac3ad805500b21d8c229840f0c1a273c6238d5e834b05bc0238041067e0e8c2db8f21131e32d43c383a1091e1ddc0d287491a8e1dd20d2c053008e011402b87110ed61d4c3ba876307da351c3a28d1d08ae156c12282330dc631ac2928c5c8303158c2b383a282df1e1c0c0876f0032) (ReplayFast.packedGroup 6 0x1a1c23188e1055607fc17388a885f30be40d24365826205dc39784b5123e32ec33483dd06ca1722397c13102ee1d44343864708c619cc33a84c10b2a32ec47085b105561cbc39ac91905cf23cc308427b91c20aac13d4131826219d433282e6826304c40a8846d11e230cc0bb87350b0e193c3ca8f2b1dea3d540338e2e8e6b167c33982e78cba3a94098815102ee1d442908ef501e203dc50541319d4a05444788177026219d425982430e6a10ec48e413182a205dc3a8852101e2005c03c846d08d623c46198153123e0294735878d0cd223842f482ab0eba1b14098874d0c2623cc173474d8556177c3a6475d8cd20aac2f4852101ee03c46d0827e8ea3084c232860e8c3b0424011875c826339e43a8412d8c3a056c0b28bc0824704c40968123186d172e2e5888e8f3f03ac290463b8b7220722ccc59902ce056c5bb45f38b5e16c425f45c58c5e0a021cdc5b10be617d42118af10b8a22a214ec39b053906d630c8e1d0c75060e0c181b48f3b01ac2a9479b8902164c513419b99923a94711810b00d6066a0acc1e71b85004e0ac80128bfb17bc2fe85f70c0203ba3cccbbd02ae2fc2397c643014a19e60698678828305046c2467980962462320c055074d06962c38643034918ae085810900c63b92287cbdf02ca30e21c8c67902ca143a0d2c5d101aa069214ac9390721066e1f88429085618ac397403786da1624033806500a61bb41b880370c560a540aa4037833600dc2a94295852a0e6a2c1c6410b0516d62da88a6877b10a402383bc8da30df47b386d112b51e5e2f485ef08551e563078ea50c791bd62ca85931e551abe3578381070a2eba2edc6f50bb51e4e0b08b8a8f230e9c27c478b80f23a3404a4163898e30aa0acc16316ce05645e2416382c6055c5bb461d8c3a300231acc2b0c6a30c2098c12f026107ee5f0815f181d06260fd81cf0311003e283800e8c83158426584c7170e05a45ea41c1863607022c1c6410b050e461c88bce8ea33994216461d82be2f320c3c61d02b6059c5ba41838306061a2b3c0a50acd18463a887208b9317240ad816517851726601815f17a5144e08581091c462cc2100c201118d0d961b285128acf079c2ca86110ace15ea1b2c4c50b9224a2025c0d300960dc2081c8f3199204f408183648f131c346b9478782ba2fa2311c2430d8915b602b8055051e15b2019c6230065134629484d08eff32342058bfe86cb0a1413f8eab06c91de60cc898a8e4f188424f87268e1b1bf435fc74b124518e638686388b9f173c35f477384a20a623b8cf5705091dbe0f68d0284f7379413d476d8eda056c0af8bda8edb2f2c0b28c0a8bbb177456847518a1e055c3a84753931e273a1ebc75307ad1d9e23f8f3e8ac315845c5816516d51d86204840717ed1d762b682e686ef0004167837688771d7421d8435127d1d764998439126d1d365108c67056230b237dc74d18820ab461b43b5876a1bea374c6e901050ca61948dbe8eaf0364666475385720adc632475185720adc606474d85620adc639422d8a8608b2098c12502611ac606a874d1e5904c60988bf4816f02dc6158ba9186e2fe43588c22825b04b40908bfc8e9b370c14147358e6a31523a1cc7118de1324616404d809a230465441bb8376220a2bcc57918b51cf62c98f8a8e6f17a477b46ff81aa14b2061c1e10dfd02de39b80c3016e2eb239bcc2b01722ea2091c12317f11cd60b28be88e57320c63f84cd18851c9e2ce85f88d8b1b140e647239d4a183a362c13302e231522adc55b0e4613242658c968ab7315462d84c7189d0f5e3628c2e87a30f5c1e8806e838b07142ad472583ca009a391cc9b099a327a390c721055e0ab4612472191f60ad46134719856e31820cac1950a6915e60b28bee88bf0cf422f8d608133174438c402d800200b40e18ae080fb38d404c8f2d00fa0e921bdc37b17b22e2c0ae8c0886f70dec5e4815916d50dee0b1815716f50ce62c4857903e60ce41bd83d701291c7e0a28d3e8e33175c2bd47158082011c1d0471385421ffa381c5891a2d1c0629487028df7211c1d6885886830de41a08cb88deb0e141c08ba48de30bfc2ba46a79122022c4c14637867e360a1acc82d0926209a173c35904fd045608a897305ce217a0e7c1cf1a15029e25080a681a3034435345e38c6e1b7a2d2c6290bc510962d885a4873b0a441ce42a385461092377c15914851b9620e86068dc7189c33a46df8ae215ac1d246d987020e145ce46c5856a30ea2f5c5eb0d891b5e1dc825d1d9a38d419f8cea893b127436b84a1093e26ba36bc9b7094627aa368cecd121238d2119c23311691b2e60f815b18b51a1e3438bd702b62f1a343c1650d0d1b2660f8bef02ae316a363c15b1561061e00e81870e751b164aa89948d4f3a8435346af8d5e32322aac5550d651abe1c38bb08bcb17945e186af180517962f286af02b22d922f2c5e517a51b0660c8ba10706304a35ec3431bb5001e05c80068d7316f437446b797ca2e540ae8c14838f398c0e383a48d671acc0b2816716bd1ace5bf816917991a0e341894904851ac60918006806b15a401a463f8496390a31ec63d02b618fa357c15702c62dd2356c5650ae20dca352c5650ae20dea350cc4f02ce2e52244c46509111a66124823c8d2f19147a8468f8cd61a2632881d28d0f057c60343b79d96))) (q (ReplayFast.packedGroup 6 0xf9a025c03700f6012c0f0864500b501ee03d804b006e078402dc54901ea1a62025c03700b6012c06680d50496199414c40d5809619a441c40cd806e033432281e10cba19942ea826508d60862066c0790c8a07840d1814c80f7190c33940759122022c03a404d802e0154082404b819a012c3218647090e0692025c05b006e0134087804b0ac615bc07685f28097034c02588a8809b016c578803703c2043c02681fb049203ec0ce404d95e200dc0f084bd0982118c23085b10ea603546fe8e61064e19cc2c3847f00f63df4454804d1b9e01942a9852b05f61b920fdc5d101ab03541b488a8834b1b1c56940cd80b603343248af1006e092c0f0810f1e32119425e819d897e121420f83631bf9043e01b81e10339033601b88f102a203ec311405b821e00dc02d824b0532199402d810f006e092c0f0863d0c92104c2cc829b134200dc0f080cd097a12fc242898f08ed033607d88cb0fe5016e087863d006e016c33480cc80b7043c10981fb00b60694339864304c218bc25e41a5806e38ac25e405b8cca043c10986730c861c3c01b81e1021e19cc32181fb04260924209824903c212f425f82ab0c5e171420f81af00b606920fdc10f042600dc10a8ccb01f6043c0fd4215806e093c08781e10c8e104c07d81fa821f085408786691dc50b9e73080dd06b637f2087c215021e119401b81e1043223c425e80f91c49085601b81e1033a183c0878e85042908660a8852319e5043e08780eb05ce054c23285f30432161c2c4848885cf00dc0f08665033b31a4339410f82a600dc0f0860f0ea223c42f986b517c6099c087819d05e20b9c65142f182a607d4165826a833b075c478829302a600dc0f08805033a0b9e2c2821901f209aa166c5250f7d0a5e0ad816716f90a0e141818d0a921772141c549021509ee02c80570dd909a63778aae842b18a467841a5885a190412f4131959a1a54489411d81f6121207ec3b50b9503de5cb8787183503b607d811c819b03842308486806f03b406680370a0e159428286030ae615ac14d829701ee3c7477a8f5500ce01942a98e9281ef00dc2b9860301da0a5c052859e806f03b401b8e1501ee00dc06680ed01fa18ac0bb86870c960944721829b1976056425e805308ed03f607680370d8503de01b80ed0b3e1dca01bc0cd01da192407b813101fa00dc32581a38cba175201bc0ed019a03dc09880370ce9060e0c18280806f03f42328f190dea19242f986790bc219a432584bf097a17541cd80370fa504c606680f70dea05dc07681310cea193c2f88e910cc2372c13d8f1d034904c607b80cd01da19242c386690262068c0698f1d0bbe174c11d876f06c209a20d1c0f70b0e193c2f88177019a03b40d18dcb1eaa06963c581cd18da0abc39541a3826203dc33485871d4a05dc06680ed0c920a4c0d2811d039a068c77a878b11e631b415a850e834705dc2c38ea501da033433482691cd6399432780931a1a08540d18271072104c67528177019a14b406988f3072103de33b80cd00f203b42cf86730b5e03dc77a806311e604c42d240f78b16339c6e580f7010d09ee3248f550dfe079c14142699a760dcc23684be842b01e46f08a93004a008473c80870c2504c60788e030966053a066c0ed019a04c43018573053503be32480ee8263033407681310cca1dca098c0cd02ee18f410980ed0ce6192c09880cd02ee084c71181fb82661662098c5fd1c49047625e8d2909810336076811d0ae603347998674819b05dc08e813108ca15ac0fd8669097a3af46648ce119ba39640358069019a1bb41cb8e6083f703b40bb811d026211945f18001059e17d430185ed09121ce425d859f077504760768649023a11940fd864b0c9a085433a865d0cc21c1a10ac1fb023a193432584651db234445f180ed0c9217cc3348f150f2212f20ffc77104fd07ee771811d82ee1c8a043c08708da053a016c00100de348408e8ec9038600b459e41319d4a042e73e8ad082070c3c17886cd078103b645f82e703f6332448f86430b2a04c407686750cca198432e807b02061872076c131123e165432181fb03fe19a42f984bd097e01ec085810900d6018c01180ed012e3c4419f88c5078e0854717841e8263247c32181fb03fe04c40bb863d0c96121408580ef00c6197433a84bd097e17cc211833f078e0e8c2ca864307321ba20fdc2e7026205dc343821304f6190c2ca83650cd21994330867900f604b42c8836d06c60dc40c881e512ea17340fd81770c223aac134856d1e72009c1d3876d059a0bf431d461182ee18420fdc133055e07ea2e6c27b0b2a04c40bb86870426190c1b286650cc219e46d086108b2305dc09882130d0e19e439a436584f604c40bb868704261b5c2ca864303fe19d425e84bf0be619e403d82db1e3e12141b683630de223140c88dfd055625d417b8e8b0c2109ee09881770d0e121c0ffc2e703fe042400d810b00c604c413d80971976247a13dc1ff02120fe408580691d023324323813102ee18f423183650c9603bc32e827b0ce90d96098817703fe388c2cc8673096604ca0ffc1ff05cf029448f41ff826205dc34384630ea2191c1b284b30ce619d42ca8cbb0c96238415581ff0ade174c2e682050b220b9c04b4591803e00743088eab03ae0b842c841ff82ee04c43a88365096619cc33a8cbb0c8e) (q (ReplayFast.packedGroup 6 0xa475c88e5005201840048677007a000c01686730a0a142c11d80dd0bea018400186030a0e142c1318cc90cb500b675c85f50ad619cc333827111ca39dc076861e801305fc00480a5009206e401680c10005012601e802d00c200a42b585650bc23ae410f843c807b000c03080290bea1804121895f064a1524218402d800600a40de80030012071c74c85070a0a153405f80610bea19a4052850b0d5234bc0148001005e15ac2b886011d722244045802d034604f40db831d001a109c1cf83011aca2c545a28b4d15d603d414481c0805b284c0b6400d800601842b88601021d002603080290ce63d2c41c400382fe3af400180091e3a0eda004c0030a0a142c464802900c2180c12380a5024a353433b8239005a081c28385730e7e000416780a1005e0edc4e288cd031a16040948353001200f456b8ab7001a19fa016c71f1d720732001c5730a0a15940018049041200b40b540498006012401680a5005215ac2b280708093000c0248603047a06742b98565040a15ac0dc85e1011e3b0a024c003005215ac2b28049005a0294038c125037d01263018247076e01e408840039d32000c1bb810100521232001ce9900c200a430085050a0e142c02486a903b202942a983330005012669785731d7e0eda001c32700060122030c06100e2035c1718029035a0e5a038c07100c200a4301803700e6098c6a780a501d101ce038806100e6036e05280da80e704c4038c07100c200a4301803700e602946a78263027a259c0668061005209a2039c029006e01c403085f50ae6180c28285070a16068406688c901a6098c09e86770b3e1524142873f00e501c6030802900e104c601480e900c10496014813081bb232417840718c06141428580371d7a2324123406182fe05040928071014a01840dc80c182da141473b816a80c300a409280710aca15ac2f08e9100c2065c0ce40718052141428380711bb206a2038c125028200a40e38e990a0e14142a6866903b63acc232821d0182068c038879d19c1030606e85070a0a15342b585710c0204f40ef81b705ce03020edc125028203340e3c0a50a0a141c31581a3027a3a2c0338072837f178433b41bd8666257a0d4cd2b0aa506860148e6f034106762b98565040a06720d0c377091100b630185050a1600b40d0419785620ae4583417f805205da092c0290c06049411e8036824b00a43018141014a04941278247006d05ae10182b90575050601480ff9dc603fa092c029024a34ac6ec86ec824b0494080c0a5020205b2092c0291dc60eda087c27708f100a627884ed0051040630185050a161aa41238a1281bf1414283895905f500b6127823c805313d401480a500020b3c30185050aca141c285802d0cde153475e80cd04ee3a9474280691bd6098a016c47d090202940878f2b076d00a627a80290a9200b2014c4db005a00a406f80ff0a12141c30085f50856087436f8309051214147428c930c06098c4a040ff8ae6180c14d883881bf185c30f8e77072d00b675e80298052152426d8029005a037c1cb80ed81a6141428588c90a0e05ac30085f50856000416785730c0614240ed8cdb066a0404184873f0dbe0a140bf8ecc81bf00a426d802d0ae6159410280619cee05b2016c6010bea10ac28385091c6a1b7c18482890fdd00a6014818d076d00a607f8215098a000401785f50ae6180c28285650a0e142c00483b70352037c26d80ed02d623244668f1d048e0d4c0148a15007a06f402886e1005a170c1e18af906162b8a016c08f05f900a630185050a16232412380d30a0e05ac30085f50856002410a8001005e15ac2b885730bf617b40ed8eab05920e7c14481010e7e08e40a08029005a018454a83fd14cd04062fa856b0ce233f4154866681db05b41db81a901be03b407f860300f20444123824f032e15942b585e109b606a42fa86710cce04042458093024a368c6988150824b18042fa842b00020b3c28385090dbe0c2419a828d1d4d04062b2856b0bc206a406f8009042a000401785f50a0e14242f6847b024a3b3429681c700ce09bc181803d0052268c144867f00c21a440808a94822315cc50881be81db18042fa84db085603fc26285070a123b7c144816d0a0e14142a685c3001208540008e8b00ce14b41a980ed07861b74349869b02222a540808a6685fb3b0c56b42fb8a0a141c4c341bf91e61cea0dec1bd039606fc57941bd963e06f458140718c0601a403842f180020b3c2b885651e5d0b461318cc9072d0aee30f819d800214140ce40c1818212e205fc04f157a02fc518426988ca000416785710aca3b8c24280a506ee395c77a424f80020b3c2b2850b03ae37aa11ac0010a0a1ebc3db82d30f7508ae15b8b1c81eb110c07a421980020b3c2b88ed70c2508560008315062e2cfa07fc0ff131107ee2a08ad0834b393c0a841a38c06141428580a50ab1067655b849b15ad01c60ec826319c1000e30085f5031a10ac75c8001059e15ac2b8850504560e7c14483b913e21ee44e589a905a206a403880df14ba298c52d8a4b0006297a080c3fd020104c611a80a5037104962b8850b0a12052c20d410f8a5e0294245400d8d461aac00640f5959e0494542403d807a00ec54340ed80022a4459a8b3f026229e204dc0a50135035615d8b1c819b29bc763407b84d22b4202dc05900a6) (ReplayFast.packedGroup 6 0x92c2a48267013609c403841b38b3a17e430c87f8835b01940ea8976835311a468883368027004c0d4837a813b082404e41a98812101c3cc8760811f30cc047411d814e214a01ac4f100690006000811c8347000417c40ef800203ba025c00100950656000819483430004358409980020262061c0010185067600088fc832f00044bc419380021a5a0c8c00103210636000854a83030004118413b800204ea0bfc00105dd05e60008f1682db00040fa416b80020caa07dc00101f5055600084f88283000429a413180020552097c00109c504a60008400824b000478a411f80021c3a088c0011189043e0008ce8821700045064103800219ea080c0011a0903fe000826081eb000478840f3800207ba076c00104c903a600085d481c3000412f40df8002096a06ec00104d5036e00080f281af000457840d580022bea069c00101c103460008370819b00041ce40838002020a060c00119f102fe0008ce6816b00042bd40738002181a028c4a10f1100d6344807308f6221c174805100e602fc3388839006a22b405a885d0dfa128435f40bf891e12ac45680b50e1a217205ac86d1ae62172055c119077902960f0824b053900d600085b11aea0cfc2c4864905de3c440f78af1080600d423b85170bc10146039847b09b619c417488870b860d4c456886d00a21e043be887b01160fb421b860d13ba14a464c8c5701471cc40bc40a18002191432f85c6813b22f4359409b9c86084a047c01f004a0d341b3407380e6122c26d87fb0b1620e4410834f198605246e283d30052174c1398351105e1a62045c87b093e221a03ac6390c3601d203dc74b1cd101d62cd897e80e7074c328867080e33cd42248f2b04821552030c5450e8208840fe40518c32188443c404f80022492024c48f0bb500fe1e286d0805f079c19c40038bee000a016c47f0e7900a61258514801b120413a4009898a1242001c3f9054500060008177001100060018001059e00a43568003001a290c004802d1e6e0584557402d8006290c0b48a7e805313f4004400d80060024068896514fe057c5574009801a015402c800908a600b2006c003001a00246f08d4116aa141c282807500063a0a006c001059e000c01486a506a600242838505001a01d47478ad11696013c09784c916a602d459c802f07fa29fc73780030a8100be001800101be070c2ef81c9162500a60068029000600242838505001a01d47478ad1169613245a980b5000217d4300802f086a0ff420782d314fe37cc4fc402f8002000c00485070a0a003403a8e8f15a22d2c2648b53016a2ce4160803f025e013c18c802f01be177c58981c900a21b4c35d82d900921014220853b05e5012600680030012141c28280751d1e2b445a584c916a602d44e68283013900a600180090a0e141403a8e8f15a22d2c2648b53016a2ce401f812f009e000401780290bd60ff42078a7f038a2ba473b822a801b01c40018001059e003474c86ac801b3a6400480031d1e1a9c0008b4306aa290c0068d2f0135003600488910116275a004c5f50c020024006802d09be243c488402d845209ec02380450086000c2838b5515fe2ce404e82cc801b0024006800300020b3c3568047008608a404e8234801b002402080470a7a010c00185f50c0213845a984a50d5e243c3d94009801219bc02484e509ee17d4300802d001901260048061009101c60018b5480c3000c2708001059e1ab428385050cde15345a18b5316aa01841aa8a431d9a29842f183850366141428389bf138614fc4e04049801219bc052800300020b3c35685070a0a15345a18b55001a01841aa852f1485002600484f70091018628385050bd6264c29c89988093000c00082cf0d5a0024283850915a2013c02484e100c20c9418185e31d9a01ec759810a80c3000c5a98b5500022d0c18a84c50ad6159459c82c1070201842e185e10782040c36d85250d162bfc69e811f041e028c530406180062d5428285070b9d012600185050a0e0cb41998b131d160352014c5050a0e2612004c0290cda064c00185710c02002427283cd08e22d4c78289b08013000c27f800900c2019c035800300020b3c356804904ee086403d40618bea180c2fd85070a1217b416484ab06050026030800316722d0c00082cf0d5a17d43008549013a10b40048003000218046a18cb3030208743cf8a6114860e0c1aa898080c300a42b5856500c217840018001059e1ab402480d3021501860018001059e1ab4697804980061774296810a805b00b46898210805b000c5a985070a0a15345aa8b4b0bea18042138b39080e02aa014c0030a0e14142a68b5501be287c338400d8a0e14142a6800300022d2c5aa8a7f07fa037a004c00315a207ec0b3857d1485000e004800d0006014c6668d58801b00340528003001200b40298015012a00a2006c00300120034016c27b008e011402185f50c021414283890f08960a243e287b90f761efc29d8a01139100a600180cd08ca2f8a006c0ff001313c42b58003008215c402384db075218042fa890f04f6010c282850709da0a243e287bb0f7e1ecc29d84168007002400180290fae00240018603005a02946a7800d01b60b42006c009005a02946a780030c060b44004802d014a000c014813d001a259c1bb8484807b07e4120402d801200a4074803d00c2)))) (q (q (ReplayFast.packedGroup 6 0x5e0208047002600541d0875f0082011c00980150742010c02a805300ae01643c280b3002a004c02380410ef6005c5da84370ec5005e0218910802b010c00b81cd00aa014c3b481750b4e005434186650cba1dec05d84390df500563c1805500a6005c0ba8043002600540b784bd08ca11fc02680970425005e2708783008a2f8c2328017010e01540298173002608443af80950eee0064016875b075e1a82022c05500a6015c02c8045021e1e12022c0450ebe1d8c00982110ed602543bb859d00861da402d85270eb5016e0218769012a1ddc00982110ed6011c02085750ef61dd429f82f4808b010c3b480950eee19442478047008a0dfc261877b12fa1d243a3871b0e16140c3ba876300b62d8465e85370bee14ca02dc04d00861da404a87770026014c00a80970eb60ebc11084dd0bc9010e04a805500a6011c021805700b2016c3bb809d0f0a02f43af808d0852123c253876b0ec635cc37e874b12fa1dea046c0bd0ebe016c0098047008202345f184a709da07e2046c05500ae014c02c809d0f0a016c02680bd09c213b427d86c9040e023205ec05b0026085204ec0950eee016c009805500a6011c00b80150082015c02c8625095a08dc2d4820f0eea06fc0a7877b0ebe14fc02686c1040607ec0fc86d9070a0e0427781571749016e3ac8209012a19d2009c05500a6016c10e805500a605cc0098783013a005c00a80bd020e070c0a641078026042c3c1809500a6016470683e109ca1d9a05ec0130f06015400b80bd045e041a05ec05500ae014c02c80bd0f0a1da43b5849f002a005c0a780130216004436489cf078a130a009c10b0ed21e0c0238017002a010c27982db09d611f426c814f009a004a085c05500a6016e04a8783002e005402d817503ba11fc0a7810a83bb1e0c3ac809d03873bec3aa40bd838602f43b541c38f060254029804700820164335826d07c902f63c180bd0cd60254029805903be0f9205ec015002e11540a7876900aa014c05e8175045502f624786250eea02543bb83ab095e1d7c19e80bd0ef5043e1048758813b025404e805300b20f9411883ab00aa011c020804300ae1ddc5f181cd04da1e14087899d0ec610a42ae8768821f025404e805300b20f941188017002a0534149815300b60e4c0ee874e813b13941188017002a05341498be3012a070c029805700b208d404b83e10abe043c026844d048a027211accaf0f0508c602a805302e608c2085c01505b6042a118c055002e08ae082822a845f0dac3a7422b84261a1c1b489ce80330154029801900ae01644e788d31c5e1e32110c04700861dfc64b420780aa0164719844e82f7011c0218c4b17f6315c0bd89e8835710e424b8c56812b1e0c04a875882170134109409b8b5e02d204ac58702160d7c1258095139e202c1104095812a042c029805502e607842c3835f0c86005c103894f013606ac0f38805020626842e981a902d9081e029805502e6005c00a814f01bf0414109409b84960d7c0f08643002e253c02681ab0136099c233827301bd0256085805300aa05cc00a8dc5012a081c026822988ae0abc359410b8ada015400b810700a605cc02280150086015c1478251050217a41148be30216253c2e980970d660ad414a422980a601540b982130443014c0ac829a8217161c3218053002a2f8c149810b016a025c2348794843f1c04267421d89ee13940df4219998a194a10ac4ab0e2908462548714841318a41528208841f12bc38a420780a6015c3b78207047d0826128872c8177015402b828f0176030a103c045008216cc1174203808e010464a8bb9070632720fec05500a6015c02c85a9092e124c0fe820704061f1411b87cc840f1f0411b87ca84070ec429f81fa83fb18943df82370f9107ee0238041191e0e1c5d941f98d5e27920fac2171bc5058e265816283bb0cfc0ee41ef83c2107403941df8082011c38a89bb00b507762cb80b480f7137403d41db8b860ba433a41d982e20732097c6430b0e04ba0e9c6b50b2a37144d08be3019907260bb804a801f32b400741139ab6044a0e3c4cd18f5071626584c918ed070e02a805302e5070619785fe837f010c6be402b805613fa0dec3ed036f125426841b5849205020d9c2870369062e3108d6d093e0fbc461411d8ac616342988246817f07a439240a79cd6399203dc4d7005501d62d883a480e33c0408e8f01014e127c42840518b1602fa01ac5b711c500ae01a866b006a19bc01a802b05d211f40a884810c96136c32684f1105a20d42ce8825105220dc39380510c1a20ac413807105d6281417f88311066287415a807480e3190c21483a10a92035c109402b806a1204015864d0ef21fa44238849101e079c6e28655053e2584422402b806a120423e82e909b61934278802b0fe2205c0f38dc50caa0a7c441888512c22202015c64d0c9601c4015881d10d2268432a81dd028e22640c582c280570cec0f3859d1b6a01ec409881f00a200ac40d82bd0a2206cc373815d05ad06ce2a182d4805701ec40a8811140a00aa03dc1e71b8a268432a81dd053e051c0c581b308420b0c37e807b113506ce435896110cd00ae0f386430742106406b8dcb053600ac2b340718fee1ad43f2833b0b3a36d403887ed0366128431f87eb0fde10a417b84b705fe28142dc83470fea085c14b8c2080e3) (q (ReplayFast.packedGroup 6 0x33c094808280df132438c405180a20f6c1ec802c80a3092c028813d0c9209dc08f829880a3175c2e8824b048e192404680450426175c2e8824b048e192404680c1008a015436285df00a20264149822880a311a41ae8484808b092c27e80d903a2333411e40198c5219240f0824b00e6006403783f7014a03342eb846f0135006632481e1049601cc02a80190ad2382414d4019812e19a400c80c900aa030433681cd0eae01442ef874302660112028c05503c20064324824b00e619b419485af09760e2c04d805103e21764332851b03e903263368482812f01541338d650b49015612581e10c92025c0df804f0d6a0a6c02a80988183092c064823d028a091c0eb80c0819304fc0e0402d85160a3401640b78b2a1ca473580c88147063c05140b382860832005ce2d09520d24323847b0b1e39446b78db100160f141bc8f3d00f203e416f80d501660b1c0f5825c806310bc1908030800f048c05b8167171e2dbc5ac80071719026e322809a80f701ec02540418082310446f8c448117022c45840ab8036008431780aa81ef0aac2df8ca105020c141138c52815f18bc02d4083815e16c4041400f801e0452071c23311b5035e0a9819c8197182c49840c5854e0562046c1810341004e0468013032a0162008c0c5002100ee090803a818b035c36b86491071004631e8a73022200440b08b68802304440ae8011018a2dc408680cb192203dc09581771ebe131427484fd0aee1adc08083fd1722038c25b410d822205745c980110196324407b8e6d0d3a1a7c36786f301ee05745c9840b021a0c44095801102ee3d7c26284e909fa10fc2bb84290d6e0ff41c08ecf1722214415f800b05c104465e3816916f1038e31b8374818b04d4573403b81c600ec062867c81870fc431386450185040618d8409022502ee2ca815702f6040405d40299a5a00a2053c57f0459024e049866910de204c049866f10ca0784431805f02221bf43a58127053e3d0c67980971e92029a088c8631026024c33781e10b0e193c3218865090a1fb40f389a101ea051c22d884e8127024c43440a78c2a200a049c7ed1c9e34cc0a180a70a1a1fb400680930b2a1ca4064c1e714da1ad40d6819e814f34cc04981431cd624d2049c7ed02ae074c699407182aa19d2036c33f02fd017e24a81cc805732c465a864b0c9a065a006c59503b634cc0e98481001a079c79a8e6b053e207c4b0881a801b0d4c0068d3300be38b4015848f03b620dc1a9897d105a1d1468e81751ae6209a02fc05f005634cc240859500da13947c5406d80be0d0c699802b00e2170c1a9800d00da008c65d814904aa03c40e985951aa217a427281c71d5638ba036c091012632ec24081d30b2a05340f38f3504a211240be81010b8213942f483eb0236029c686851900d901c60b78d3280bf00ac1a9800d098500ae699848103a60d4c0068111195e00ac03886cb1d4a15e2015cd33005613dc1ea8d510bde17a42408e6b195e04440e9842b0a260464343805f1db2148c112402b86a6076c6998481022232bc6a885f10c1200ac21981d31c46045c2ca8e6b088a0d040498447005a074c2ce881f0d0e054402f8f35019203c414f81b30b89045e7118e6b001a170c2ca86590cae1a1c08b8ed90892067c1228f3a822f054403886c8822334cc24081110686077a088cd3309f613f40e984811cd635441a981db001a207c088807112fa1d1468e811702ea35cc408411790c6251449d84371b3904462f785e90f2e109c08b8e6502e6024c1be406d99ea14ca007c48f001e04e2006c1dd1a660f143cd81d30b8616542268d51001a17c42f4809101260cfc321811103ce0a6c0d38d11029e38bc078806d1d563ca40c1400d9aa217c42f484811cd6165422681d302a2003427486871d0233240e341dd83ba131469941df96e61e320eec1cd101e074e0a1836a839f07944cb418983d20d2c05a411b91aa062467e81cf1a7e397c14084730235071e140827f19ea0aac0f1821b0409071602c81be838707941298f6b0409010e0218c37186a131c61d41bf8c5e030a0becd510ce905ee2b7866319e505d62e186510cea20fc240859306be204a0b7c4811cd5058e1b581430ce90566698866b006d055e0f081d282ab39ac0a1c4db09e213d4276802a825f03ec260403f866200fa087c2430ab5042e2c9819d0ecd004e00981ee80f7004c03d4107802604ba015c013005502fe00980be811f004c04740db80261a12066c01302850306009851e8053004c01440bd8026055205dc01307a502ce00982dc814b004c1a7409d802612c204bc01308ed000e0098002812b004c126408d80261072043c01307fd01be00983de80b7004c1e4405980260e9a02bc0130199015600982ca80a7004c1ca404d80260e3a023c013071100be0098366804f004c013402d802601ba00cc0130cda392c32286650cba03b42c4840d003219a4679801301da092c0f081f103da00bc24382c507f6030406d828d051607fc1e8802d00ce1e3c46082e48033004c07685af0c8a0064052404585723152017c487005d010e0e281c718f101060208c85099a3202020c4c90b4100b60ac8a7a80330fd400bc125029d005661781631851004e02c8041008e015404a8013008600541d08783002e19ac228817d039a05c40bd81fd0ebd005e00b80430ed1) (ReplayFast.packedGroup 6 0x54468682930892235438b8a6d0416003c2d680d118b50036006801303ce0a6a009c001101900362ca80050086190c0a381511db2148c0a781251b9601e41a8829f041607543178a9300e61e342e983e9090a00340e681bb11550006000816304920dac0f08595000a010c32180bb0c4e05ac0a8801307ea0fcc00e8059090a06340438345008e04ea000c0270b2a00940e7836b0086190c00f801b03d2021c10585d302da011c0004027804a16540e786430389009632181bf003b0dac00280430c8617dc1fa83f30026009c04884848027009400e8012800b013402181d902ee00b40028045018600bc015848f0a8d00ae0618caf005e010c0bb81cd00560f74087402f808605dc015847f07ba03f4121802e809b010c0ec8177005a0734002802b1022207c01b8045103a0ec402683f10a3a0f7461f819b189e192c40680a10b91013640a868303550116334802d80860734015817703b200b442f88af104607844a7884d075a21bc20784d50e121b543fe8e0702c6227c0258b6d0caa023a016c04303b205dc0158045005a0c4c0998e52808b010c01b804f0aa100b6015804303b20734657802d01f6207c02e880e805b03ec4084005805a07840028043008a119423580d318d101160218177005a07844a78005008a118406980050056010c097402d800a00560218036800b014c052829f04ae32bc79a8f2b000a0964015802d0b0e0134094804302ee19a42b083bf0542208a002c053014a010c0bb802d039a0014041801480a700b4334802b101a03ec021824302ee07640998c57062620ea016c097005a010c0158caf053e018c0bb809900a6250c0308da11d1a3784122872080c31d04021802b195e0f740e6817700d2192c32181a90c4e023429089430c9a2d1c45f80611e520d42029c04302ee0a7c0e683dd0486014a034c8cf021d018e02181770086020c021829f039a00ac65783dd00a7001c2a7402f808607640998c4c805b3d2c04b402b8086014c03e8349005600b42328ea504ee03ac031864d0cea16c406b817f000a368c03a402d80a6010c0bb807d005a013c052402d805a010c0298cb1048600ac2a4817700fa11fc0178105027a01ec7a280950bee01a409986fa80d3018c034806b00860aac07b828106ae088c0d7810680f7010c0bb804e805f010c029817700fa0d24010801b005e013e0218080805b00ac021803702120fe47a2402b805a010c029807d0486192c33a85b1009e00aa016c07d0112025c03d802d0fca040c406402d869216c43218587016a0f3c1e5804300a605dc23f8005011e068c1098085005a036a03dc04300a605dc03e807b0ea200dc0b181b88113010c04486d7039a010c0bb87510b050226021805302ee01f41a481cd00fe020603d867480ff001c1d2407d80a612d42dd83490c8601f4495808f0c52193432580b5011a02fc45f407d896a24ac33484b500a611fc2dd808f00fe01f402181770692190c32680b501123d1404a85f707f205040c2802f01020e941ab80de8113014c23380d280ff16ec1a486430b2a02d405f83f901a5014e03f8097008605dc1a480530b0e16c4025847508e20fe406b4053808605dc04483490086190c2c385b1016a012c0298f3d0199022604b807f896a24ac77c83f90bee18142f78669196a010c12181cd069212d423a85bb0c8605dc0a680d70216156c03f859506ae09b40708323117e0474044409b80860722015c6430c5e00aa04cc04303b1025e33a804380860664347886e8087010c337814301320dac04b881c813319bc3fb80978286025c3c685f10b2a0dac735868f001a203422481e71b960a7c05b89611cd211343a4871111f224bc4b18926812f050c73587f51c821f8c22487e68007000c056847080bf025c0e6873302e200dc0bb8c5b00be124c411892b1021025e3998816811b008400d80e9005d0156338868f0ced012605d8162808722b43fc81d3103d010670684ff1caa398a00cc5c9003205940af8c05098e3022003c4c5000e010c0208663055616cc33a4043800e012402a880d02e20ab415787e700860a2c046883b02c616cc389408d8b7619a42de8827106a33f41d88c28800f15bc0468041000e396a046c56f1c4d0126003804102a200566578171055a0abc0218e850b06233400a40078ab6192c26286430cc619d42d685b10ba616cc05882ab000e01e4024814f022a03e406e83d68093156c3258643195e013c233852d01ba019c762830704ce05c41eb80491021001e14886630c86156c2c185490ade192c33a811f089216b42d885d30162201400381b101dd001e32185830a92047c31782791196001a037c0d70526023202ac59900de061c2638054811b04942ab80b4810703ec121407788b225bc37c406f899213340ad8c1680ab1e4c604405184260da42e4404586d61a1c297863c8073186424a84c507da0f8c207830d0c1a14a40de821f0566028a00cc3ab00ee132c2638bd4800b011400284e50095001602285d70bb2177c00c8055018201441338d6501060f5c046806f0572048c01c8c59186e2fd455f8ba3158630f418f840901721d9443c887d1b321a043198631000a039c072868d0bce1bdc04f406f818201542ef85d9008a01441338d6507ae0234612806f039a13c4631408d856a0adc6158bf30c6a23da041c649071a))) (q (ReplayFast.packedGroup 5 0x8e000885c80430004404401f800222b200ec001110d006e000886c803300044584015800220e2009c0011149003e0008820801b0004425400980021fea003c0011139001633980018002004c0028043090a017a000c0090026078400286430b26003c0bd801900020494679865f0325000600c8001000e004c004800f018a0904006800503e207cc10b801b002a139c3594015802607c400480010032085c003800f002a164c1af824b000a3bd41b680671d8a365c7048136803700640a3800903c2004c0078043039a031400a8593000a024c003800101c600d403b85b48033004c70a800e802b0024009859306be0784125800700020014321801501da027402d80f90d6a01bc10b817b00e1005600380430dc5004e00087e68013000445f8043006e0024003836f0ce9002602180070002005401e800f002a317c00380010402010c00481771d4a1aca004c043000e19d400080131dea01940028ed9008623cc00480370061004e02180070cea004c0048043006e10ba009c009001e19841b7400f800e025a004c001117d001e334804303b2010c0e68019001e006c0028151028e0024003400f800e004c006809b003200043f3801b001e316c3f787e50c96092c057401b800200143f840198026000400284950fe100260048092802700043fe400f8c320fbc21c81b6800f1fe4000c001000a010c4ef800680030004006c04302ed000602181cd00020014006800f0872103c049896c801f010c0e681710002010c1218007039a16540028643001e012c74884bd0d7a012437d8c410cba19840a882af01fe02d42cc81f70259003e1b58001000a010c62b8139017605441ac8599067e024416d86d700fd003640f800f001a001402181cd0002090c32188370176079c02480f5093a05c462b400f801a000402182430b2a00143218037009607841b581630092197433081310b320d8c0c881b4801b010c0008132800f02640218177006e000400281cd048610ec62b87050271000600082510025000600680010c4e010c01b85130cd205dc2ca80050c86001c6f08da11d1a003c10986870dae1214325834506c601cc35c841500b209140e1400f8b2a00140a88ed9018a079c6e5824500ae2a4c1024007801a00043138043006e144c3348177039a16540028643000e0eac00d85bb0312006400784850d0d006676c814f01e20ef2003c04302ee165400280070ab60064333864b02a23b6402b401b808605dc00283ab07ba0694007c0510d0d00360008099008605dc00683f5003600840118595000a190c01b862f0156046405e8513086237846d08e8d0a02200454987370b8a) (q (ReplayFast.packedGroup 4 0x8645a8874707661bac38584111a6a2d840e5803a800f00d400140058002003400c80250a4e0072000c005000e009400f80370032006c21b800b003a00046b687470e16014406580128017006c0028007004a006400f86190c8e002c3a38653018e123c01f81cc8017007c21b870b16c2032c29b8013009e0144247804a800b00dc008800b00090046012801f003610dc19f8003028e006401b801d03160bac0218049009a0e8c25e84db0021000e0018014802f094400c801f0c32003c32a80268007005c00c80130b46009400f8029000600dc002402980a6006200bc00f001207843168649134203a40148047008a005a029c71d0039009e05380068007000c01340338066009a018c031004d01464968026809f1c0c013404d884a009a025c0f3004d01262d88026808f16b401340458b16009a021c3c7004d0106250845e807f11ec005803e806b051c0a18e0c8067011c0bc4019806e0062001c68f003200cc25481431ef632d4001814b006900ce01980fb001d00ce01280231a0e1d1c37584a3003610dc4968033002500f6176827d003500de01380150d1e0724725403589520f342d884d30082196405440318b1212ac03680b28053092c01440018002022a017c0011afd00b60008780805700043be402780020152012c00110f5) (ReplayFast.packedGroup 3 0x2a000400c801f0c32254c22480208003000400f802d00560064001800f01f6007400d800500720732002c015001e00140a389a10011001600280210032005400782a10002006c31780ed07d203ec00e87451a3a007c30c80410842008c018800c800b003c00a8e0f028e19243a28d1d000218bc0f080fb01da03a400e8ed907d200cc22e800c8007005400b80088003006400085ab0042000c0a38e0f002900060128019003e0004011802f1a0e1d1c002801300a2006a002c019004a00040118d070e8e1bac017803d003d000600180250032007c30c802b0002003400d8437000a001c0e68499018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23285 : (runProg 6 (evenMask 217) (s23285,get4 s23285 0) p23285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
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
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23285 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4926 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1121,(R Z5811 u124 124),Z1121,Z1121⟩,⟨(R Z2159 u46 46),Z7295,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z213 65),(R (R Z5030 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1391 91),Z6158,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z7784,Z2388,Z2388⟩,Z3353⟩,⟨⟨(R Z464 u26 26),(R Z5255 u124 124),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1813,Z6438,Z1813,Z1813⟩,(R u57 (R u53 Z2512 53) 57),Z3756⟩,⟨⟨(R u1 Z814 1),Z5654,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1982,Z6782,Z1982,Z1982⟩,(R u53 Z2756 53),(R (R (R Z4115 u15 15) u62 62) u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4950 u15 15) u26 26) u62 62) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,(R Z5861 u124 124),Z1165,Z1165⟩,⟨Z2228,Z7400,Z2228,Z2228⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z303 u15 15),(R (R Z5047 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1562 32),Z6242,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2415,Z3488⟩,⟨⟨(R u4 Z551 4),(R Z5352 u26 26),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),Z6570,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2611,Z3806⟩,⟨⟨Z915,(R Z5706 u124 124),Z915,Z915⟩,⟨Z2025,Z6930,Z2025,Z2025⟩,(R u53 Z2810 53),(R Z4291 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4993 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1230 u96 96),Z6010,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2266,Z7456,Z2266,Z2266⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z5080 u22 22) u26 26),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u1 Z1663 1),Z6306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2452 u79 79),Z3633⟩,⟨⟨(R u68 Z589 68),(R (R Z5388 u26 26) u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u117 Z1903 117),Z6656,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2672,Z3880⟩,⟨⟨(R u4 Z982 4),Z5739,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2055,Z7056,Z2055,Z2055⟩,Z2857,Z4608⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1330,(R Z6086 u46 46),Z1330,Z1330⟩,⟨Z2322,Z7638,Z2322,Z2322⟩,(R u128 Z3245 128)⟩,⟨⟨(R u1 Z389 1),(R Z5165 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u106 106),Z6374,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u128 Z2486 128),Z3696⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R (R Z5412 u26 26) u124 124),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,⟨Z1957,Z6737,Z1957,Z1957⟩,(R u53 Z2736 53),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨Z1023,(R Z5779 u106 106),Z1023,Z1023⟩,⟨Z2079,Z7140,Z2079,Z2079⟩,Z2908,(R Z4702 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4935 u15 15) u62 62) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1126 u94 94),Z5822,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z7304,Z2196,Z2196⟩,Z2946⟩,⟨⟨Z225,(R (R Z5035 u15 15) u79 79),Z225,Z225⟩,⟨(R (R Z1418 u26 26) u27 27),Z6186,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R Z2398 u78 78),Z7809,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3375⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5266 u62 62),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1817,Z6462,Z1817,Z1817⟩,(R u121 (R u117 Z2550 117) 121),Z3761⟩,⟨⟨Z859,(R (R Z5669 u106 106) u124 124),Z859,Z859⟩,⟨Z1998,(R Z6789 u46 46),Z1998,Z1998⟩,(R u117 Z2782 117),(R (R Z4126 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z4969 u15 15) u29 29) u79 79) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,Z5954,Z1177,Z1177⟩,⟨Z2237,Z7428,Z2237,Z2237⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5052 u15 15) u62 62) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1597 91),Z6266,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2429,Z3496⟩,⟨⟨(R u4 Z560 4),(R Z5359 u26 26),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1857 68),Z6610,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2635,Z3829⟩,⟨⟨(R Z941 u27 27),Z5718,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2029,Z6941,Z2029,Z2029⟩,(R u53 Z2820 53),(R Z4406 u29 29)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6030,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7468,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5085 u22 22) u26 26) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2461,Z3642⟩,⟨⟨Z644,(R Z5396 u26 26),Z644,Z644⟩,⟨(R u117 Z1911 117),Z6666,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2692,Z3884⟩,⟨⟨(R u4 Z989 4),(R Z5751 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2061,Z7065,Z2061,Z2061⟩,(R Z2881 u64 64),Z4632⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1339 u94 94),Z6106,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2330,(R Z7663 u46 46),Z2330,Z2330⟩,(R u128 Z3292 128)⟩,⟨⟨(R u65 Z415 65),(R Z5179 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1764 u106 106),(R Z6386 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u128 Z2490 128),Z3713⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R Z5536 u29 29),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,⟨Z1965,(R Z6744 u46 46),Z1965,Z1965⟩,(R u117 Z2741 117),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u117 Z1059 117),Z5789,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2083,(R Z7163 u46 46),Z2083,Z2083⟩,(R u121 Z2930 121),(R (R (R Z4909 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4941 u15 15) u26 26) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,Z5839,Z1134,Z1134⟩,⟨Z2212,(R Z7373 u46 46),Z2212,Z2212⟩,(R u121 Z2977 121)⟩,⟨⟨Z264,(R (R (R Z5039 u15 15) u79 79) u124 124),Z264,Z264⟩,⟨Z1485,Z6210,Z1485,Z1485⟩,⟨Z2402,Z7824,Z2402,Z2402⟩,Z3413⟩,⟨⟨(R Z515 u15 15),(R Z5290 u62 62),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1827 4),Z6476,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2581,Z3778⟩,⟨⟨(R Z888 u26 26),Z5693,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2010,(R Z6859 u46 46),Z2010,Z2010⟩,(R u117 Z2786 117),(R Z4164 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4973 u15 15) u29 29) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,Z5970,Z1182,Z1182⟩,⟨Z2241,Z7432,Z2241,Z2241⟩,Z3060⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5056 u15 15) u62 62) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z6280 u46 46),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2438,Z3503⟩,⟨⟨(R u4 Z566 4),(R Z5369 u26 26),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1863 68),Z6620,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2661,Z3858⟩,⟨⟨(R u91 Z958 91),(R Z5723 u62 62),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2038,(R Z7023 u46 46),Z2038,Z2038⟩,(R u117 Z2835 117),(R Z4506 u62 62)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5003 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6046,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2293 u124 124),Z7476,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3211⟩,⟨⟨(R u68 Z371 68),(R (R Z5148 u22 22) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1720,(R Z6334 u46 46),Z1720,Z1720⟩,(R (R Z2477 u46 46) u64 64),Z3649⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5400 u26 26) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1919,Z6684,Z1919,Z1919⟩,Z2715,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5758 u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2068,Z7073,Z2068,Z2068⟩,(R u128 Z2893 128),Z4648⟩⟩,⟨⟨⟨Z175,(R (R Z5021 u15 15) u79 79),Z175,Z175⟩,⟨(R u91 Z1373 91),Z6122,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2342,(R Z7682 u46 46),Z2342,Z2342⟩,(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z5188 u22 22) u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1788,Z6404,Z1788,Z1788⟩,(R u128 Z2494 128),Z3729⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z5556 u29 29) u124 124),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1970,(R Z6760 u46 46),Z1970,Z1970⟩,(R u117 Z2747 117),(R (R Z4100 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),Z5796,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),Z7181,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2934 121),(R (R (R Z4913 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4945 u15 15) u26 26) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,(R Z5854 u124 124),Z1158,Z1158⟩,⟨Z2221,Z7386,Z2221,Z2221⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z279 u78 78),(R (R Z5043 u15 15) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1496 u94 94),Z6222,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2407,Z7834,Z2407,Z2407⟩,Z3424⟩,⟨⟨(R u91 Z535 91),Z5306,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u4 Z1834 4),Z6502,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2602,Z3787⟩,⟨⟨Z908,Z5698,Z908,Z908⟩,⟨Z2018,Z6876,Z2018,Z2018⟩,Z2806,(R (R Z4182 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z4977 u15 15) u29 29) u62 62) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1212,Z5986,Z1212,Z1212⟩,⟨Z2248,(R Z7440 u46 46),Z2248,Z2248⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5066 u22 22),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6298,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2448,Z3585⟩,⟨⟨(R u68 Z581 68),(R (R Z5381 u26 26) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u53 Z1874 53),(R Z6638 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2667,Z3862⟩,⟨⟨(R u4 Z973 4),(R Z5730 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2051,Z7034,Z2051,Z2051⟩,(R u117 Z2845 117),Z4596⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5008 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1280 121),Z6070,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),Z7481,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z5158 u22 22),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1736,Z6350,Z1736,Z1736⟩,Z2482,Z3683⟩,⟨⟨(R u14 Z654 14),(R (R Z5405 u26 26) u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1948 u46 46),Z6726,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2721 53),(R (R (R Z4068 u15 15) u29 29) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z5773 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2073,Z7079,Z2073,Z2073⟩,(R u128 Z2902 128),Z4672⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1385 91),Z6146,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2347,Z7720,Z2347,Z2347⟩,Z3331⟩,⟨⟨(R u65 Z431 65),(R Z5202 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1802,Z6426,Z1802,Z1802⟩,Z2498,Z3737⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5567 u29 29),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1974,(R Z6775 u46 46),Z1974,Z1974⟩,(R u117 Z2751 117),(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨Z1108,(R Z5804 u124 124),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z7197,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2938 121),(R (R (R (R Z4918 u15 15) u22 22) u79 79) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1123 u94 94),(R (R Z5814 u62 62) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2161 u46 46),Z7301,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z214 65),(R (R Z5032 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1392 91),Z6162,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2395 u106 106),(R Z7787 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3355⟩,⟨⟨(R Z487 u78 78),(R Z5256 u62 62),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1814,Z6442,Z1814,Z1814⟩,(R u57 (R u53 Z2518 53) 57),Z3758⟩,⟨⟨(R u65 Z840 65),(R Z5665 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1984,Z6784,Z1984,Z1984⟩,(R u53 Z2759 53),(R (R (R Z4116 u15 15) u62 62) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4951 u15 15) u26 26) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,(R Z5864 u62 62),Z1166,Z1166⟩,⟨Z2232,Z7418,Z2232,Z2232⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z306 u15 15),(R (R (R Z5048 u15 15) u79 79) u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u91 Z1590 91),Z6246,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2418,Z3489⟩,⟨⟨(R u4 Z554 4),(R Z5355 u26 26),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1851 68),Z6578,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2613,Z3823⟩,⟨⟨Z917,(R Z5708 u106 106),Z917,Z917⟩,⟨Z2026,Z6935,Z2026,Z2026⟩,(R u53 Z2817 53),(R (R Z4306 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4995 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1232 u96 96),(R Z6014 u46 46),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2267,(R Z7457 u46 46),Z2267,Z2267⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z351 4),(R (R Z5081 u22 22) u26 26),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1689 65),Z6307,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2453 u79 79),Z3635⟩,⟨⟨(R u68 Z590 68),(R Z5390 u26 26),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 Z1905 117),(R Z6658 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2677,Z3881⟩,⟨⟨(R u4 Z984 4),(R Z5740 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2056,Z7062,Z2056,Z2056⟩,Z2859,(R Z4609 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1336 u94 94),Z6090,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2323,(R Z7639 u46 46),Z2323,Z2323⟩,(R u128 Z3246 128)⟩,⟨⟨(R u1 Z398 1),(R Z5168 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1761,Z6378,Z1761,Z1761⟩,Z2487,Z3708⟩,⟨⟨(R u14 Z663 14),(R (R Z5416 u26 26) u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1959,Z6739,Z1959,Z1959⟩,(R u117 Z2737 117),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5780 u106 106) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2080,(R Z7148 u46 46),Z2080,Z2080⟩,(R u57 Z2914 57),(R (R (R Z4904 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4936 u15 15) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1127 u94 94),Z5827,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z7305,Z2198,Z2198⟩,(R u57 Z2948 57)⟩,⟨⟨Z228,(R (R Z5036 u15 15) u79 79),Z228,Z228⟩,⟨(R u91 Z1422 91),Z6202,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7812 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3382⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5274 u106 106) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1818,Z6466,Z1818,Z1818⟩,(R u121 (R u117 Z2551 117) 121),Z3762⟩,⟨⟨Z864,(R Z5671 u106 106),Z864,Z864⟩,⟨Z2005,Z6790,Z2005,Z2005⟩,(R u117 Z2783 117),(R Z4158 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4970 u15 15) u29 29) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,Z5958,Z1178,Z1178⟩,⟨Z2238,Z7429,Z2238,Z2238⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z329 u79 79),(R (R Z5053 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6270,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2432,Z3498⟩,⟨⟨(R u4 Z561 4),(R Z5362 u26 26),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1859 68),Z6612,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2647,Z3830⟩,⟨⟨(R Z942 u27 27),Z5719,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2030,Z6943,Z2030,Z2030⟩,(R u53 Z2821 53),(R (R Z4410 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5000 u15 15) u62 62) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1268 121),Z6034,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u106 106),Z7471,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u68 Z365 68),(R (R Z5087 u22 22) u26 26),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u65 Z1703 65),Z6326,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2463,Z3644⟩,⟨⟨Z645,(R Z5397 u26 26),Z645,Z645⟩,⟨(R u117 Z1913 117),(R Z6674 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2693,Z3885⟩,⟨⟨(R u4 Z990 4),(R Z5754 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2062,Z7066,Z2062,Z2062⟩,(R Z2883 u64 64),Z4636⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1368 91),Z6110,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2334,(R Z7669 u46 46),Z2334,Z2334⟩,(R u128 Z3293 128)⟩,⟨⟨(R u65 Z418 65),(R Z5182 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,Z2491,Z3719⟩,⟨⟨Z758,(R (R Z5539 u29 29) u124 124),Z758,Z758⟩,⟨Z1966,Z6745,Z1966,Z1966⟩,(R u117 Z2742 117),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),(R Z5793 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2086 57),Z7164,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2931 121),(R (R (R Z4910 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4942 u15 15) u26 26) u79 79) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,Z5843,Z1135,Z1135⟩,⟨Z2216,Z7381,Z2216,Z2216⟩,(R u121 Z2979 121)⟩,⟨⟨Z270,(R (R (R Z5040 u15 15) u62 62) u79 79),Z270,Z270⟩,⟨Z1487,Z6212,Z1487,Z1487⟩,⟨Z2403,(R Z7827 u46 46),Z2403,Z2403⟩,Z3415⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5296 u62 62),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u4 Z1828 4),(R Z6478 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2582,Z3780⟩,⟨⟨(R (R Z890 u22 22) u26 26),Z5694,(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨Z2011,(R Z6865 u46 46),Z2011,Z2011⟩,(R u117 Z2787 117),(R Z4166 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4974 u15 15) u29 29) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1191 32),Z5974,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2242,Z7435,Z2242,Z2242⟩,Z3066⟩,⟨⟨Z334,(R (R Z5057 u22 22) u26 26),Z334,Z334⟩,⟨(R u32 Z1612 32),Z6282,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2439,Z3505⟩,⟨⟨(R u68 Z574 68),(R (R Z5373 u26 26) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1864 68),Z6622,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2663,Z3859⟩,⟨⟨(R u91 Z961 91),Z5724,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2041,Z7025,Z2041,Z2041⟩,(R u117 Z2836 117),Z4520⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5004 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6050,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7477,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5154 u22 22) u106 106) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1729,(R Z6336 u46 46),Z1729,Z1729⟩,(R (R Z2478 u46 46) u64 64),Z3651⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5402 u26 26),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1924,(R Z6690 u46 46),Z1924,Z1924⟩,(R Z2716 u124 124),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),(R Z5768 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2070,Z7076,Z2070,Z2070⟩,(R u128 Z2894 128),Z4651⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5022 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1374 91),Z6126,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2344,Z7700,Z2344,Z2344⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5190 u22 22) u62 62) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1789,Z6406,Z1789,Z1789⟩,Z2495,Z3732⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5559 u29 29),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1971,Z6764,Z1971,Z1971⟩,(R u117 Z2748 117),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),Z5801,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z7190,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2935 121),(R (R (R Z4914 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4946 u15 15) u26 26) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,(R Z5855 u62 62),Z1160,Z1160⟩,⟨Z2222,(R Z7388 u46 46),Z2222,Z2222⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5044 u15 15) u79 79) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1498 u94 94),Z6226,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2409,(R Z7837 u46 46),Z2409,Z2409⟩,Z3425⟩,⟨⟨(R Z541 u79 79),(R (R Z5310 u62 62) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u4 Z1836 4),Z6514,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2607,Z3789⟩,⟨⟨Z911,(R Z5699 u124 124),Z911,Z911⟩,⟨Z2021,(R Z6878 u46 46),Z2021,Z2021⟩,(R u53 Z2807 53),(R Z4241 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4978 u15 15) u29 29) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1221,Z5998,Z1221,Z1221⟩,⟨Z2254,Z7441,Z2254,Z2254⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5070 u22 22) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1623 32),Z6300,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R Z2449 u79 79),Z3613⟩,⟨⟨(R u68 Z583 68),(R Z5382 u26 26),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u53 Z1879 53),Z6642,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2668,Z3866⟩,⟨⟨(R u4 Z976 4),Z5731,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2052,Z7038,Z2052,Z2052⟩,(R u117 Z2846 117),Z4600⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1316,Z6074,Z1316,Z1316⟩,⟨(R Z2319 u46 46),(R Z7483 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3237⟩,⟨⟨(R u68 Z379 68),(R Z5161 u22 22),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1738,Z6354,Z1738,Z1738⟩,(R u128 Z2483 128),Z3689⟩,⟨⟨(R u30 (R u14 Z655 14) 30),(R Z5407 u26 26),(R u30 (R u14 Z655 14) 30),(R u30 (R u14 Z655 14) 30)⟩,⟨(R Z1949 u46 46),Z6732,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2724 53),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R Z5774 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2076,Z7080,Z2076,Z2076⟩,(R u128 Z2903 128),Z4674⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5027 u15 15) u62 62) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1388 91),Z6148,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,Z7724,Z2376,Z2376⟩,Z3337⟩,⟨⟨Z436,(R Z5207 u26 26),Z436,Z436⟩,⟨Z1803,Z6430,Z1803,Z1803⟩,(R u128 Z2499 128),Z3738⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5568 u29 29),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1975,Z6776,Z1975,Z1975⟩,(R u117 Z2752 117),(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨Z1114,Z5807,Z1114,Z1114⟩,⟨(R Z2131 u106 106),Z7199,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2939 121),(R (R (R (R Z4919 u15 15) u22 22) u62 62) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4930 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1124 u94 94),(R Z5815 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,Z7302,Z2189,Z2189⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1393 91),Z6174,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7788,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3357⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5259,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1815,Z6450,Z1815,Z1815⟩,(R u121 (R u117 Z2538 117) 121),Z3759⟩,⟨⟨(R u65 Z843 65),(R Z5666 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1986,Z6787,Z1986,Z1986⟩,(R u117 Z2780 117),(R (R Z4118 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4967 u15 15) u29 29) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1169,(R (R Z5866 u62 62) u124 124),Z1169,Z1169⟩,⟨Z2233,Z7423,Z2233,Z2233⟩,(R u121 Z3036 121)⟩,⟨⟨Z317,(R (R (R Z5049 u15 15) u62 62) u79 79),Z317,Z317⟩,⟨(R u91 Z1592 91),Z6250,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2423 u15 15),Z3491⟩,⟨⟨(R u4 Z555 4),(R Z5356 u26 26),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1853 68),Z6602,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2623,Z3827⟩,⟨⟨(R Z938 u27 27),(R (R Z5714 u106 106) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2027,Z6939,Z2027,Z2027⟩,(R u53 Z2818 53),(R Z4310 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4996 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1233 u96 96),Z6018,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2273,Z7458,Z2273,Z2273⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5082 u22 22) u26 26),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1694 65),Z6314,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2454,Z3639⟩,⟨⟨(R u68 Z592 68),(R Z5391 u26 26),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1907 117),Z6662,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2678,Z3882⟩,⟨⟨(R u4 Z986 4),Z5743,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2058,Z7063,Z2058,Z2058⟩,Z2878,(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1337 u94 94),Z6094,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2325,Z7640,Z2325,Z2325⟩,(R u128 Z3247 128)⟩,⟨⟨(R u1 Z401 1),(R (R Z5176 u22 22) u62 62),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1762 u106 106),Z6382,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u128 Z2488 128),Z3710⟩,⟨⟨(R u30 (R u14 Z664 14) 30),(R Z5525 u29 29),(R u30 (R u14 Z664 14) 30),(R u30 (R u14 Z664 14) 30)⟩,⟨Z1961,Z6742,Z1961,Z1961⟩,(R u117 Z2738 117),(R (R Z4085 u15 15) u79 79)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5783 u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2081,(R Z7159 u46 46),Z2081,Z2081⟩,(R u57 Z2921 57),(R (R (R (R Z4905 u15 15) u22 22) u26 26) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4938 u15 15) u26 26) u29 29) u79 79),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1128 u94 94),(R Z5836 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,Z7332,Z2207,Z2207⟩,(R u57 Z2949 57)⟩,⟨⟨(R u14 Z243 14),(R (R Z5037 u15 15) u79 79),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u91 Z1423 91),Z6204,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7819 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3385⟩,⟨⟨Z493,(R Z5282 u124 124),Z493,Z493⟩,⟨(R u4 Z1822 4),Z6470,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2560,Z3763⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5675,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2007,Z6813,Z2007,Z2007⟩,(R u117 Z2784 117),(R Z4160 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4971 u15 15) u29 29) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,Z5962,Z1179,Z1179⟩,⟨Z2239,(R Z7430 u46 46),Z2239,Z2239⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z330,(R (R (R (R Z5054 u15 15) u62 62) u79 79) u124 124),Z330,Z330⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6274,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,Z2433,Z3500⟩,⟨⟨(R u4 Z563 4),(R Z5366 u26 26),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1860 68),(R Z6614 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2649,Z3837⟩,⟨⟨(R Z943 u27 27),Z5720,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2032,Z6977,Z2032,Z2032⟩,(R u117 Z2833 117),(R (R Z4414 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5001 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1270 121),Z6038,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7474,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u68 Z366 68),(R (R Z5107 u22 22) u29 29),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1706,Z6328,Z1706,Z1706⟩,Z2472,Z3645⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5398 u26 26),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u117 Z1914 117),Z6678,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2713 u124 124),(R (R (R Z4050 u15 15) u22 22) u79 79)⟩,⟨⟨(R u68 Z999 68),(R Z5755 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2064,Z7070,Z2064,Z2064⟩,(R u128 Z2890 128),(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1370 91),Z6114,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2336,(R Z7674 u46 46),Z2336,Z2336⟩,(R u128 Z3298 128)⟩,⟨⟨(R u65 Z421 65),(R Z5183 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1782,Z6394,Z1782,Z1782⟩,(R u128 Z2492 128),Z3721⟩,⟨⟨(R u14 Z771 14),(R (R Z5542 u29 29) u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1968,Z6746,Z1968,Z1968⟩,(R u117 Z2744 117),(R (R Z4094 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),(R Z5794 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2089 57),Z7165,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2932 121),(R (R (R (R Z4911 u15 15) u22 22) u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4943 u15 15) u26 26) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R Z5844 u124 124),Z1146,Z1146⟩,⟨Z2219,(R Z7384 u46 46),Z2219,Z2219⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z5041 u15 15) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1490,Z6214,Z1490,Z1490⟩,⟨Z2404,Z7830,Z2404,Z2404⟩,Z3420⟩,⟨⟨Z523,(R Z5300 u124 124),Z523,Z523⟩,⟨(R u4 Z1831 4),Z6482,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2585,Z3782⟩,⟨⟨Z895,(R Z5695 u124 124),Z895,Z895⟩,⟨Z2012,(R Z6870 u46 46),Z2012,Z2012⟩,(R u117 Z2788 117),(R Z4174 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4975 u15 15) u29 29) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1205 u22 22),Z5978,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2243,Z7438,Z2243,Z2243⟩,Z3072⟩,⟨⟨(R u4 Z335 4),(R Z5064 u22 22),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6286,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,Z2441,Z3506⟩,⟨⟨(R u68 Z577 68),(R (R Z5376 u26 26) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1865,Z6630,Z1865,Z1865⟩,Z2665,Z3860⟩,⟨⟨Z966,Z5725,Z966,Z966⟩,⟨Z2044,Z7028,Z2044,Z2044⟩,(R u117 Z2843 117),Z4552⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5005 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6054,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2295,(R Z7479 u46 46),Z2295,Z2295⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5155 u22 22) u62 62) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1734,Z6338,Z1734,Z1734⟩,(R (R Z2480 u46 46) u64 64),Z3675⟩,⟨⟨(R Z651 u79 79),(R Z5403 u26 26),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1937,(R Z6694 u46 46),Z1937,Z1937⟩,(R Z2717 u124 124),(R (R (R Z4060 u15 15) u26 26) u79 79)⟩,⟨⟨(R u68 Z1008 68),(R Z5769 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2071,Z7077,Z2071,Z2071⟩,Z2897,Z4655⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5023 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1375 91),Z6138,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2345,Z7709,Z2345,Z2345⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5191 u22 22) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1790,Z6418,Z1790,Z1790⟩,(R u128 Z2496 128),Z3733⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5560 u29 29),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1972,Z6773,Z1972,Z1972⟩,(R u117 Z2749 117),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨Z1103,Z5802,Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z7191,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2936 121),(R (R (R Z4915 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4948 u15 15) u26 26) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R Z5858 u62 62),Z1161,Z1161⟩,⟨Z2224,Z7390,Z2224,Z2224⟩,(R u57 Z3002 57)⟩,⟨⟨Z281,(R (R (R Z5045 u15 15) u62 62) u79 79),Z281,Z281⟩,⟨Z1499,Z6234,Z1499,Z1499⟩,⟨Z2412,Z7840,Z2412,Z2412⟩,Z3427⟩,⟨⟨Z546,(R (R Z5333 u26 26) u29 29),Z546,Z546⟩,⟨(R u4 Z1837 4),(R Z6518 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2608,Z3799⟩,⟨⟨Z913,(R Z5700 u62 62),Z913,Z913⟩,⟨Z2023,Z6894,Z2023,Z2023⟩,(R u53 Z2808 53),(R Z4243 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4991 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1224,Z6002,Z1224,Z1224⟩,⟨Z2261,Z7442,Z2261,Z2261⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R Z5071 u22 22) u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6302,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R Z2450 u79 79),Z3615⟩,⟨⟨(R u68 Z586 68),(R Z5385 u26 26),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u53 Z1885 53),Z6646,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2670,Z3868⟩,⟨⟨(R u4 Z978 4),Z5737,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2053,Z7046,Z2053,Z2053⟩,(R u117 Z2847 117),Z4602⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5010 u15 15) u62 62) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1328,Z6078,Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z7574 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 Z3243 128)⟩,⟨⟨Z384,(R (R Z5162 u22 22) u124 124),Z384,Z384⟩,⟨Z1744,Z6358,Z1744,Z1744⟩,Z2484,Z3691⟩,⟨⟨(R u14 Z657 14),(R Z5408 u26 26),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1952,Z6733,Z1952,Z1952⟩,(R u53 Z2728 53),(R (R Z4078 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R Z5775 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2077,Z7107,Z2077,Z2077⟩,Z2904,Z4676⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5028 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1389 91),Z6150,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2377,Z7782,Z2377,Z2377⟩,Z3351⟩,⟨⟨Z440,(R Z5228 u29 29),Z440,Z440⟩,⟨Z1805,Z6432,Z1805,Z1805⟩,(R u128 Z2500 128),Z3739⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5570 u29 29) u62 62),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1976,Z6777,Z1976,Z1976⟩,Z2753,(R (R (R Z4113 u15 15) u62 62) u79 79)⟩,⟨⟨Z1115,(R Z5808 u124 124),Z1115,Z1115⟩,⟨Z2151,Z7243,Z2151,Z2151⟩,(R u121 Z2940 121),(R (R (R Z4920 u15 15) u22 22) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4933 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1125,(R Z5816 u62 62),Z1125,Z1125⟩,⟨Z2194,(R Z7303 u46 46),Z2194,Z2194⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5034 u15 15) u62 62) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1394,Z6182,Z1394,Z1394⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7804 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3359⟩,⟨⟨(R Z490 u106 106),(R Z5265 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1816,Z6458,Z1816,Z1816⟩,(R u121 (R u117 Z2544 117) 121),Z3760⟩,⟨⟨(R u65 Z849 65),(R Z5667 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1995,Z6788,Z1995,Z1995⟩,(R u117 Z2781 117),(R (R Z4120 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4968 u15 15) u29 29) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R (R Z5869 u62 62) u124 124),Z1172,Z1172⟩,⟨Z2236,Z7425,Z2236,Z2236⟩,(R u121 Z3037 121)⟩,⟨⟨Z323,(R (R (R Z5051 u15 15) u79 79) u124 124),Z323,Z323⟩,⟨Z1594,Z6262,Z1594,Z1594⟩,Z2428,Z3495⟩,⟨⟨(R u4 Z557 4),(R Z5357 u26 26),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1854 68),Z6606,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2634,Z3828⟩,⟨⟨Z940,Z5717,Z940,Z940⟩,⟨Z2028,Z6940,Z2028,Z2028⟩,(R u53 Z2819 53),(R Z4398 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4998 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1234 u96 96),Z6022,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2275,Z7466,Z2275,Z2275⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5084 u22 22) u26 26),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2459,Z3641⟩,⟨⟨Z599,(R Z5393 u26 26),Z599,Z599⟩,⟨(R u117 Z1909 117),Z6664,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2691,Z3883⟩,⟨⟨(R u4 Z987 4),(R (R Z5750 u62 62) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2059,(R Z7064 u46 46),Z2059,Z2059⟩,(R Z2880 u64 64),(R Z4614 u62 62)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1338,Z6102,Z1338,Z1338⟩,⟨Z2328,(R Z7656 u46 46),Z2328,Z2328⟩,Z3263⟩,⟨⟨(R u1 Z402 1),(R Z5177 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1763 u106 106),Z6384,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2489,Z3712⟩,⟨⟨(R u30 (R u14 Z666 14) 30),(R Z5535 u29 29),(R u30 (R u14 Z666 14) 30),(R u30 (R u14 Z666 14) 30)⟩,⟨Z1963,Z6743,Z1963,Z1963⟩,(R u117 Z2740 117),(R (R Z4086 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5788 u62 62) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2082,Z7160,Z2082,Z2082⟩,(R u57 Z2929 57),(R (R (R (R Z4907 u15 15) u22 22) u29 29) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4940 u15 15) u26 26) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5838,Z1129,Z1129⟩,⟨Z2210,Z7365,Z2210,Z2210⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z251 u22 22),(R (R Z5038 u15 15) u79 79),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6206,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2401,Z7821,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5283 u62 62),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u4 Z1825 4),Z6474,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2576,Z3776⟩,⟨⟨(R Z887 u22 22),(R Z5678 u62 62),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2008,Z6824,Z2008,Z2008⟩,(R u117 Z2785 117),(R Z4162 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4972 u15 15) u29 29) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1181,Z5966,Z1181,Z1181⟩,⟨Z2240,Z7431,Z2240,Z2240⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5055 u15 15) u79 79) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6278 u46 46),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2435,Z3501⟩,⟨⟨(R u4 Z564 4),(R Z5367 u26 26),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1862 68),Z6618,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2660,Z3854⟩,⟨⟨(R u91 Z954 91),(R Z5722 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2033,(R Z7018 u46 46),Z2033,Z2033⟩,(R u117 Z2834 117),Z4480⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1271 121),Z6042,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7475 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u68 Z367 68),(R (R Z5108 u22 22) u29 29),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,(R (R Z2475 u46 46) u64 64),Z3647⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5399 u26 26),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u117 Z1917 117),Z6682,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2714 u124 124),(R (R (R Z4052 u15 15) u22 22) u79 79)⟩,⟨⟨(R u68 Z1002 68),(R Z5756 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2066,Z7071,Z2066,Z2066⟩,Z2891,(R Z4642 u62 62)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1372 91),Z6118,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2339,(R Z7678 u46 46),Z2339,Z2339⟩,(R u128 Z3304 128)⟩,⟨⟨(R u65 Z422 65),(R Z5186 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1787,Z6402,Z1787,Z1787⟩,Z2493,Z3725⟩,⟨⟨(R u14 Z773 14),(R Z5552 u29 29),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1969,Z6759,Z1969,Z1969⟩,(R u117 Z2745 117),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),Z5795,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),(R Z7167 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2933 121),(R (R (R Z4912 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4944 u15 15) u26 26) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1157,(R Z5845 u62 62),Z1157,Z1157⟩,⟨Z2220,Z7385,Z2220,Z2220⟩,Z2999⟩,⟨⟨(R Z276 u78 78),(R (R Z5042 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1495 u94 94),(R Z6218 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2406,(R Z7833 u46 46),Z2406,Z2406⟩,Z3422⟩,⟨⟨(R u91 Z529 91),(R Z5305 u62 62),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u4 Z1833 4),Z6486,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2600,Z3784⟩,⟨⟨Z901,Z5697,Z901,Z901⟩,⟨Z2014,(R Z6874 u46 46),Z2014,Z2014⟩,(R u117 Z2789 117),(R (R Z4178 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z4976 u15 15) u29 29) u79 79) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1209,Z5982,Z1209,Z1209⟩,⟨Z2245,Z7439,Z2245,Z2245⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z5065 u22 22),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6294,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,Z2444,Z3550⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5379 u26 26) u106 106) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,Z2666,Z3861⟩,⟨⟨Z970,(R Z5729 u124 124),Z970,Z970⟩,⟨Z2045,(R Z7031 u46 46),Z2045,Z2045⟩,(R u117 Z2844 117),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5006 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1279 121),Z6058,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),Z7480,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z5156 u22 22) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1735,Z6342,Z1735,Z1735⟩,Z2481,Z3677⟩,⟨⟨(R u14 Z653 14),(R Z5404 u26 26),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1945 u46 46),Z6702,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2718 u124 124),(R (R (R Z4066 u15 15) u29 29) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5772 u62 62) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2072,(R Z7078 u46 46),Z2072,Z2072⟩,(R u128 Z2899 128),Z4659⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5025 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1377 91),Z6142,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2346,Z7718,Z2346,Z2346⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5192 u22 22) u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1796,Z6422,Z1796,Z1796⟩,(R u128 Z2497 128),Z3735⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5566 u29 29),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1973,Z6774,Z1973,Z1973⟩,(R u117 Z2750 117),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨Z1105,Z5803,Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z7195,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2937 121),(R (R (R Z4917 u15 15) u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4949 u15 15) u26 26) u79 79) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1163,(R (R Z5860 u62 62) u124 124),Z1163,Z1163⟩,⟨Z2226,(R Z7392 u46 46),Z2226,Z2226⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z302 u15 15),(R (R Z5046 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1553,Z6238,Z1553,Z1553⟩,⟨Z2413,(R Z7843 u46 46),Z2413,Z2413⟩,Z3430⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5338 u26 26) u29 29) u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),Z6526,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2609,Z3800⟩,⟨⟨Z914,(R Z5702 u124 124),Z914,Z914⟩,⟨Z2024,Z6902,Z2024,Z2024⟩,(R u53 Z2809 53),(R (R Z4258 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1229 u96 96),Z6006,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2264,Z7455,Z2264,Z2264⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5074 u22 22) u26 26) u29 29),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1659,Z6305,Z1659,Z1659⟩,(R Z2451 u79 79),Z3617⟩,⟨⟨(R u68 Z587 68),(R (R Z5387 u26 26) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u117 Z1900 117),Z6654,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2671,Z3875⟩,⟨⟨(R u4 Z980 4),Z5738,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2054,Z7053,Z2054,Z2054⟩,(R u117 Z2848 117),Z4604⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5011 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1329,Z6082,Z1329,Z1329⟩,⟨Z2321,Z7634,Z2321,Z2321⟩,(R u128 Z3244 128)⟩,⟨⟨Z387,(R (R Z5163 u22 22) u62 62),Z387,Z387⟩,⟨Z1750,Z6370,Z1750,Z1750⟩,Z2485,Z3694⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R (R Z5409 u26 26) u124 124),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,⟨Z1954,Z6736,Z1954,Z1954⟩,(R u53 Z2729 53),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5776 u106 106) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2078,(R Z7124 u46 46),Z2078,Z2078⟩,(R u128 Z2905 128),(R Z4686 u62 62)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5029 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1390 91),(R Z6154 u46 46),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,(R Z7783 u46 46),Z2382,Z2382⟩,Z3352⟩,⟨⟨(R u14 Z447 14),(R (R Z5232 u29 29) u124 124),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1808,(R Z6434 u46 46),Z1808,Z1808⟩,Z2502,Z3754⟩,⟨⟨Z811,(R Z5571 u29 29),Z811,Z811⟩,⟨Z1977,Z6781,Z1977,Z1977⟩,(R u53 Z2754 53),(R (R (R Z4114 u15 15) u62 62) u79 79)⟩,⟨⟨Z1118,(R Z5809 u62 62),Z1118,Z1118⟩,⟨(R Z2157 u46 46),(R Z7279 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2941 121),(R (R (R Z4923 u15 15) u29 29) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23285 ok23285)
