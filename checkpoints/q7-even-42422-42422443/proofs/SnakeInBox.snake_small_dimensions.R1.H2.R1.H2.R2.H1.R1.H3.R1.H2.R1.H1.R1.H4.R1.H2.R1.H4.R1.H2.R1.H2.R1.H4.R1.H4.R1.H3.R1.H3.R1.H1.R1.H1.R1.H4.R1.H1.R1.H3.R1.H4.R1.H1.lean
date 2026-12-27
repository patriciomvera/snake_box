import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s37175 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440973) (lf 1153042462697816112) (lf 90117)) (node (lf 125905692598437) (lf 918829986595848220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1017924579749298371) (lf 1144013269855109172) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 13282196222757233557544) (lf 8117396131735627300876) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 7895981169550786134046) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 8412679181188222074958) (lf 1679437) (lf 1679437)) (node (lf 17248919785) (lf 792721505279934484) (lf 17248919785) (lf 17248919785))) (node (node (lf 11879587985) (lf 1026915279751708677) (lf 11879587985) (lf 11879587985)) (node (lf 483379) (lf 1035914783767707678) (lf 483379) (lf 483379)) (node (lf 14832836805) (lf 140752723230734) (lf 14832836805) (lf 14832836805)) (node (lf 13872496543862660726840) (lf 792721505682587674) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550660251) (lf 113258623926350) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 7527082325669036064814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689936415) (lf 140752723574840) (lf 53332689936415) (lf 53332689936415)) (node (lf 3162391) (lf 936857584882286662) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3342681) (lf 7969885253729721565240) (lf 1138823)) (node (lf 8486285992611741450374) (lf 98964099989532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 7896134307331279798330) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 1153042460281896972) (lf 1941731) (lf 1941731))) (node (node (lf 24740957921293) (lf 113258757996572) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 9371729702649489375262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 1144031961552781398) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 1153022669609173012) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 963865986829303854) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 7896017206044386557996) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587159) (lf 1022418280818081818) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609204256988) (lf 936852086921494554) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 34636696838159) (lf 9060679776) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021037) (lf 918829987938271278) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401323098192) (lf 140752723673156) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 17181179998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3359079) (lf 140750777450566) (lf 1351813)) (node (lf 11879653543) (lf 1144026463994478620) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 1144016568389992506) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 936836692953399310) (lf 1941733) (lf 1941733))) (node (node (lf 43432789811215) (lf 837756401035460638) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155307) (lf 9297996769550045495326) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465414) (lf 1144039658134372452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389599349) (lf 103364831658006) (lf 8389599349) (lf 8389599349))) (node (node (lf 118208171532435) (lf 98964972961844) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228325399) (lf 7896125292435443646508) (lf 4228325399) (lf 4228325399)) (node (lf 135254360244374) (lf 1022413883442593828) (lf 135254360244374) (lf 135254360244374)) (node (lf 140204243271870) (lf 972868789715271718) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 105014032031887) (lf 138547525812344) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 9371972905825460846638) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644005) (lf 140753059471464) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473717) (lf 846777896155938854) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 8117504250012521594950) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 138546787385372) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 8486466156383682871372) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 103363623239694) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574581174406) (lf 86870479274014) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 9371873817837565493278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 1022425976460066828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 991351) (lf 1153022669743390742) (lf 991351) (lf 991351))) (node (node (lf 14563877015) (lf 1135009369605242938) (lf 14563877015) (lf 14563877015)) (node (lf 3825639449) (lf 1026915279752134700) (lf 3825639449) (lf 3825639449)) (node (lf 14765605018) (lf 103365904982064) (lf 14765605018) (lf 14765605018)) (node (lf 3178765) (lf 101165807943736) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1134993975837704220) (lf 11208532131) (lf 11208532131)) (node (lf 105015844126878) (lf 918833288083767348) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805324288167) (lf 936836692819181580) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440961) (lf 855787295105073200) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286727) (lf 3457359) (lf 882808893406216248) (lf 286727)) (node (lf 8412490009117514285188) (lf 1026916379263352860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 9371981916323250487348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 972880883000999948) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 774706005379743774) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458639373) (lf 9371909873022863589454) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906513073) (lf 936836693356052500) (lf 15906513073) (lf 15906513073))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 9372080983420424912926) (lf 12148170899) (lf 12148170899)) (node (lf 14564237461) (lf 1022401787874983958) (lf 14564237461) (lf 14564237461)) (node (lf 1007675) (lf 936836693758705690) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 113258758340686) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 810743598491795502) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364418591) (lf 120958896332892) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326231) (lf 1044943975939375174) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1153040264211398712) (lf 1335435)) (node (lf 1384489) (lf 927843783054671900) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 9298086856935755857978) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 1153002877996924942) (lf 1958091) (lf 1958091))) (node (node (lf 81000833945388945089052676) (lf 125353251864604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 7896017198347805163550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 1135024762164019286) (lf 130306960629901) (lf 130306960629901)) (node (lf 974899) (lf 140750106034196) (lf 974899) (lf 974899))) (node (node (lf 10182836929063844724740) (lf 95666572296238) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 810742498980167724) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470487) (lf 124806382223408) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 1153040262198132762) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 139647037456480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138551150198964) (lf 7896134300734210031662) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 124807858077766) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 846773497975144484) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3539303) (lf 140752253845596) (lf 188423)) (node (lf 12416524453) (lf 1035941170838618140) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9298194943326812946490) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 1044923084010487822) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 927828393583034398) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 918821191845249054) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 9372081023002843512934) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566517) (lf 990879889018814486) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191877664902) (lf 1144013270325116980) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11437512784544570687526) (lf 9298077842039919706156) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 53332287348761) (lf 140752723410980) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 828759099197292592) (lf 3293443) (lf 3293443))) (node (node (lf 855771900802187414) (lf 1144052852877934716) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341791) (lf 1144009971320422446) (lf 4228341791) (lf 4228341791)) (node (lf 8707908163813707907236) (lf 6051198665889813790732) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 1153022670817132582) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646727) (lf 3506553) (lf 1153040265150922822) (lf 1646727)) (node (lf 12550758563) (lf 1144039658134208540) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1026932871938179148) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 8117459183229922230286) (lf 1958063) (lf 1958063))) (node (node (lf 3288473615) (lf 1144001175697211422) (lf 3288473615) (lf 3288473615)) (node (lf 3288702993) (lf 963857189729648670) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412305) (lf 1044959917515800588) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798679) (lf 103364160110614) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 927853682350473292) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 1144008871808598060) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057741) (lf 1022425978875985968) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326221) (lf 107764757299268) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 837764092583575580) (lf 12013854883) (lf 12013854883)) (node (lf 4228325425) (lf 927840485727911988) (lf 4228325425) (lf 4228325425)) (node (lf 135805189808295) (lf 140748226920460) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 972880885416919088) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 103366441812024) (lf 548875)) (node (lf 1368103) (lf 1144009971319816220) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 7600977394952135344186) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007725) (lf 855760901323079692) (lf 1007725) (lf 1007725))) (node (node (lf 13624254603) (lf 94567060045852) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 6862972508620426952734) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 1144027563506270286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248690353) (lf 140748226986004) (lf 17248690353) (lf 17248690353))) (node (node (lf 5570224147) (lf 1135001672419213319) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 783720899605282860) (lf 1482805) (lf 1482805)) (node (lf 16443482261) (lf 1022421579084578838) (lf 16443482261) (lf 16443482261)) (node (lf 1711436586065756252) (lf 140748227035162) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279072873654468620) (lf 1026938371710943318) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105015911211163) (lf 7896044228741662457902) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051161) (lf 104460249186366) (lf 53332690051161) (lf 53332690051161)) (node (lf 3490077) (lf 114359947477072) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3440993) (lf 972881985733853246) (lf 1597603)) (node (lf 7046766631) (lf 1035930175722176540) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 1153003977508569102) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 138547391594524) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 9371756724247253647390) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 1144039658134208608) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 1153042460818767892) (lf 2023669) (lf 2023669))) (node (node (lf 12147957909) (lf 1144009971924451374) (lf 12147957909) (lf 12147957909)) (node (lf 134702322458773) (lf 7896044227642150830124) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 124807724400708) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 792723705108496420) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357615255) (lf 1144039658604183652) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 963865984212058158) (lf 1564735) (lf 1564735)) (node (lf 64328477483045) (lf 1022438076188426328) (lf 64328477483045) (lf 64328477483045)) (node (lf 3408175) (lf 7969822192339821985828) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3457387) (lf 936853182406590526) (lf 1237127)) (node (lf 15637881001) (lf 117654187327516) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 9372080998813587701818) (lf 7047094345) (lf 7047094345)) (node (lf 16980484269) (lf 7305658328797149446158) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 86867861291013) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904783) (lf 9298077834343338311710) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 1022401787203895308) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549813) (lf 7010510428015306260502) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 927843786745823290) (lf 3825410071) (lf 3825410071)) (node (lf 11437512784544167936022) (lf 8412643133699505373228) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 12691900403601495359512) (lf 1022421580158320678) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3547567) (lf 96767761432624) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 837756396002066460) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228243487) (lf 7896044232040197341236) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616103) (lf 6789077436038792790028) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 7969849215037097885734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3375485) (lf 1153042464845299792) (lf 1646725)) (node (lf 26941055131661) (lf 138546787581980) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 1144026463994642508) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 990869989656068110) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 837764097616855084) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 1035914782559698974) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632502292496) (lf 1022401787338113038) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783959) (lf 7969849206241004863510) (lf 17114783959) (lf 17114783959))) (node (node (lf 32437673631771) (lf 1035940073541779532) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716906541208) (lf 9371972904725949218860) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810637) (lf 103366441852984) (lf 1810637) (lf 1810637)) (node (lf 3260687) (lf 12617777246) (lf 3260687) (lf 3260687))) (node (node (lf 55528894341157) (lf 94564442800156) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926021652528) (lf 963869282746941492) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870067985174806694) (lf 1153011673955860492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 140750106263600) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 8117423177522647384120) (lf 1138821)) (node (lf 96218610196643) (lf 963869282075574300) (lf 96218610196643) (lf 96218610196643)) (node (lf 15369576645) (lf 8486421110491804434490) (lf 15369576645) (lf 15369576645)) (node (lf 811051) (lf 1153035863212032012) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 98965106622492) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 783713203023888414) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 9372081009808703979598) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153052362329948336) (lf 846773496901402644) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10403111059) (lf 837765197128482862) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 9371729710346070769708) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134154915709076) (lf 124804636852246) (lf 134154915709076) (lf 134154915709076)) (node (lf 141304224719037) (lf 846777895350632474) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52228882915351) (lf 125353251864672) (lf 52228882915351) (lf 52228882915351)) (node (lf 846779546229620890) (lf 837765196256067630) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517712) (lf 1022431477776384068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 140751985180760) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3539297) (lf 107764756758596) (lf 303109)) (node (lf 3825606697) (lf 963882476215304220) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1026922976333529146) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 792721504877281294) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891447050372) (lf 774706006252159006) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 837756398552432670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 138546787582048) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023603) (lf 738678309885607958) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 963869285229969460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 837764096744439852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254427492550) (lf 124809335013468) (lf 135254427492550) (lf 135254427492550)) (node (lf 140754603131118) (lf 828753601639153702) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 105014166282391) (lf 1135033558995271782) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341883) (lf 1026916379263762478) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 124809334472796) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 846773498109362214) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598033) (lf 3424627) (lf 1153030369411907652) (lf 598033)) (node (lf 3959808043) (lf 1144031961552699420) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 9298086866831360507980) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 1153018271159943182) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198828687) (lf 1026907583170199559) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 8412643126002923978782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936862535504150670) (lf 1022413881831981068) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 1153018271696814102) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 1035930177802911802) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 8486466138791496826924) (lf 8120639541) (lf 8120639541)) (node (lf 119311374549144) (lf 1022435873809694758) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227913) (lf 882806692772347960) (lf 3227913) (lf 3227913))) (node (node (lf 88521290481808) (lf 86867861291036) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 9371783757939645825076) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563297027211302) (lf 792721504743063564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 1153042462026727462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 11068532859376786292772) (lf 6641602572536254922782) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695947) (lf 1135019264605880396) (lf 1695947) (lf 1695947)) (node (lf 16040927441) (lf 720660612706942996) (lf 16040927441) (lf 16040927441))) (node (node (lf 14026940559) (lf 963864887183458348) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 8486529181489698734110) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 1022421578547707918) (lf 14027448465) (lf 14027448465)) (node (lf 66527500640313) (lf 1153030366324899862) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102815008776339) (lf 1135019265209892940) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957909034) (lf 1135001672419835948) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001999) (lf 1022425979412856888) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 972881983854805054) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 1135001672419213340) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570601027) (lf 9371909858729212428340) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755017) (lf 846777894411108364) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227975) (lf 1153029268558086192) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 140749300285488) (lf 155653)) (node (lf 125906229469349) (lf 927837185984806940) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 1026919679140855860) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1153022669072302092) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812045835) (lf 3408255) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 774706003769131038) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140421) (lf 8486466157483194499150) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906709713) (lf 828750302298963988) (lf 15906709713) (lf 15906709713))) (node (node (lf 14027071633) (lf 1026915281966759980) (lf 14027071633) (lf 14027071633)) (node (lf 417827) (lf 9298194927933650157598) (lf 417827) (lf 417827)) (node (lf 16443482329) (lf 124805308383252) (lf 16443482329) (lf 16443482329)) (node (lf 13872496542763149099064) (lf 828750302701617178) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627475) (lf 113258758144078) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 7600869301964008489006) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701855) (lf 124807321976894) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 972886381901316166) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3211615) (lf 1153035866164822072) (lf 1204359)) (node (lf 1035920284480454790) (lf 1135006070465789980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 927843784262795322) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 140746884366348) (lf 1941707) (lf 1941707))) (node (node (lf 42333143965709) (lf 117656804573212) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 6862999530218191224862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1026938370838528086) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 855787293226024980) (lf 958547) (lf 958547))) (node (node (lf 29139004465171) (lf 1026916381478387758) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996995733) (lf 810742497369554988) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721031) (lf 1022424877887946778) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153060609204256956) (lf 103364428546074) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 52228882882575) (lf 138547391594592) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971885) (lf 918829989548884014) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 140753058922600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3408231) (lf 140751448539216) (lf 1613957)) (node (lf 12416524455) (lf 963883575726948380) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 8486529196882861523002) (lf 5436416071) (lf 5436416071)) (node (lf 2072813) (lf 972865489972428814) (lf 2072813) (lf 2072813))) (node (node (lf 43433863667727) (lf 837756401169678366) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 9371783745845017919518) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 9372081021903331885156) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8121131109) (lf 855771900197453846) (lf 8121131109) (lf 8121131109))) (node (node (lf 711652314142883974) (lf 98965107179572) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825524759) (lf 918828888426643500) (lf 3825524759) (lf 3825524759)) (node (lf 1777753) (lf 1022418281489170468) (lf 1777753) (lf 1777753)) (node (lf 17249067261) (lf 990883188224786470) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014031999119) (lf 139646903238776) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 9298194936729743179822) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 720654015100207116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 7231952430489609371686) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187975) (lf 3424633) (lf 936857580453101638) (lf 1187975)) (node (lf 11745452195) (lf 139646433230876) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 963882478497087564) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 140750105985038) (lf 1958119) (lf 1958119))) (node (node (lf 7600842271574514024582) (lf 1134993975837704197) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959233624260750) (lf 963857188119035934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1022431474018287628) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 855787293360242710) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 1135009369739460666) (lf 10805780629) (lf 10805780629)) (node (lf 8120639541) (lf 1035922479141093420) (lf 8120639541) (lf 8120639541)) (node (lf 14765605018) (lf 124807187660848) (lf 14765605018) (lf 14765605018)) (node (lf 3195149) (lf 1044936279357980728) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 1144001175226662940) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044462) (lf 9298077846437966217268) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 972865489838211084) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473729) (lf 882808892869345328) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548871) (lf 3178833) (lf 891816092660973624) (lf 548871)) (node (lf 8412526037914533249156) (lf 1035923578652311580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 1135006070466347060) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1049465172316979368) (lf 103363489021964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 9297933719155262193694) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 1035941170838765646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248886993) (lf 972865490375082004) (lf 17248886993) (lf 17248886993))) (node (node (lf 1812111379) (lf 94566926450732) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 6641611587432091074604) (lf 12550824099) (lf 12550824099)) (node (lf 16443449493) (lf 124805308399638) (lf 16443449493) (lf 16443449493)) (node (lf 2072701) (lf 972865490777735194) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 1135020364721520718) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399583387) (lf 9371756733043346669614) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364353055) (lf 127558584074344) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162395) (lf 140750777221190) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1153042463234687032) (lf 1597579)) (node (lf 2751782949) (lf 963872580610506780) (lf 2751782949) (lf 2751782949)) (node (lf 118211393167559) (lf 9371873833230728282170) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958059) (lf 720658413281001486) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 126452897726492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 810734800788160542) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1144031961552978006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 1153025968144105492) (lf 811059) (lf 811059))) (node (node (lf 10182836931263069331460) (lf 1135002772535476270) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973625493) (lf 9371756731943835041836) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 124806919094328) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 1153042461221421082) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399822) (lf 1035953267547095140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138551150198956) (lf 927837187193028654) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859779) (lf 1044959921408114758) (lf 1859779) (lf 1859779)) (node (lf 3391789) (lf 1153018272636338212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3309929) (lf 17181409374) (lf 319495)) (node (lf 15637749925) (lf 113257751363612) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 9371981919621785370682) (lf 5973286981) (lf 5973286981)) (node (lf 15906676941) (lf 140748226936846) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590043142) (lf 927828393717252126) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155279) (lf 8412634118803669221406) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 1144052852273938552) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 87970997321750) (lf 7852564533) (lf 7852564533))) (node (node (lf 963857191810515078) (lf 1144013269854748679) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437512784544570687510) (lf 9371864818334892130348) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 66526963769417) (lf 1022413883576811558) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 103365905481776) (lf 3416479) (lf 3416479))) (node (node (lf 855771900802187406) (lf 774706000279355420) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341883) (lf 9372080992216517935150) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 846758103201513484) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 855787294433984550) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187973) (lf 3539321) (lf 990900775981645894) (lf 1187973)) (node (lf 12550758539) (lf 126451891093532) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1035940071327137868) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 1153030365788028942) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 1144001175831429150) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 9298122870339612098590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502292552) (lf 140752723214348) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 974951) (lf 140750106050582) (lf 974951) (lf 974951))) (node (node (lf 14563942553) (lf 112159112298572) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 8486529189186280128556) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555702301) (lf 1022431476434206768) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162383) (lf 114361827065936) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 918828887084204060) (lf 12013887651) (lf 12013887651)) (node (lf 175926021652528) (lf 927840487338524724) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870068535266394310) (lf 6789140486433576091660) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424579) (lf 990895283926433840) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 140750106329144) (lf 286739)) (node (lf 6912548903) (lf 837768490630152220) (lf 6912548903) (lf 6912548903)) (node (lf 15369543875) (lf 7896125300132025040954) (lf 15369543875) (lf 15369543875)) (node (lf 892971) (lf 7969876222341210996748) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 95666437472284) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 7527055295275178770462) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 1035941172046774350) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153052362330144976) (lf 846766899831537684) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 8412499018511429255212) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184308420) (lf 1022424877619511318) (lf 134155184308420) (lf 134155184308420)) (node (lf 1711436586065690716) (lf 846766900234190874) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1302559) (lf 1035945570965700694) (lf 1302559) (lf 1302559)) (node (lf 855787295844221098) (lf 837765194645454894) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690051153) (lf 1044959920871243838) (lf 53332690051153) (lf 53332690051153)) (node (lf 3440927) (lf 140751448309840) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 990896384243367998) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 102262634922012) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 963872582892437562) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071986468854513834) (lf 720660612304289806) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 774698310208405636) (lf 138547525812252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 7527109338470707314718) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 126451891093600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 140747421237268) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 837768495663366196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 837764095133827116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 124807858618438) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 828752502127525924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357615247) (lf 1144039658738401380) (lf 88521357615247) (lf 88521357615247)) (node (lf 516155) (lf 963865985822670894) (lf 516155) (lf 516155)) (node (lf 57731139018789) (lf 124809066037336) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 1153022670682914852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3285391) (lf 972881979425620030) (lf 1368199)) (node (lf 1400875) (lf 1035945568885194780) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 7896134317226884448332) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 747675609777618958) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911371) (lf 86870344859678) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 9371864810638310735902) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 124805308317708) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007269) (lf 7305658333195195957270) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 927843786880041018) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 927836089292013612) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987383320) (lf 1022424878693253158) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 140749300826160) (lf 3383707) (lf 3383707))) (node (node (lf 88521290481808) (lf 918821190502694940) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341871) (lf 837768493180338228) (lf 8523341871) (lf 8523341871)) (node (lf 57731273252903) (lf 720660612170072076) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 855775194974240806) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3391869) (lf 140751447769168) (lf 1253521)) (node (lf 24741897609229) (lf 139646433427484) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 9371972922318135263308) (lf 1679563) (lf 1679563)) (node (lf 17114718383) (lf 140747018584078) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 86869472444446) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 124805308334094) (lf 14027448525) (lf 14027448525)) (node (lf 16577781975) (lf 855766398881218582) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 112158239719429) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416516248) (lf 1035922480349102124) (lf 12416516248) (lf 12416516248)) (node (lf 2072797) (lf 124807187726392) (lf 2072797) (lf 2072797)) (node (lf 3293455) (lf 127555966599272) (lf 3293455) (lf 3293455))) (node (node (lf 88253503491431971867082756) (lf 1026915279751708700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 21475295280) (lf 8412679166894570913844) (lf 21475295280) (lf 21475295280)) (node (lf 1908841) (lf 6789149493632830849036) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 855780692532379696) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 855785090578890808) (lf 1204357)) (node (lf 127004935774371) (lf 98962489376796) (lf 127004935774371) (lf 127004935774371)) (node (lf 15369609413) (lf 918836586618650682) (lf 15369609413) (lf 15369609413)) (node (lf 614443) (lf 8117540246923703418892) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 102263641554972) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 8486285987109820284958) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1035945568885276758) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153052362061512880) (lf 1153018271562596372) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 12013723795) (lf 837765197262700590) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 6862999537914772619308) (lf 103916265447603) (lf 103916265447603)) (node (lf 134155184144532) (lf 140752723296278) (lf 134155184144532) (lf 134155184144532)) (node (lf 141304224653533) (lf 7010591495007622332442) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 34636696870927) (lf 125353386082400) (lf 34636696870927) (lf 34636696870927)) (node (lf 855786745484361882) (lf 9297996778346138517550) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457348696) (lf 1022435875822960708) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260709) (lf 120957017243740) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3391845) (lf 140750643232836) (lf 565253)) (node (lf 7046832169) (lf 112156629106716) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 1035930175722487866) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501005) (lf 828750301896310798) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401540) (lf 774706006386376734) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 8412553054010376405022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 139646433427552) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 747685509140365334) (lf 1859763) (lf 1859763))) (node (node (lf 87421443301523) (lf 98964972765236) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857884217955877012) (lf 9297996777246626889772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118761685827734) (lf 15235022942) (lf 118761685827734) (lf 118761685827734)) (node (lf 1153061708850118846) (lf 103365234393126) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 105014166282383) (lf 1144040758115811430) (lf 105014166282383) (lf 105014166282383)) (node (lf 516143) (lf 95665565466670) (lf 516143) (lf 516143)) (node (lf 130307766132933) (lf 1044959922884509788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 792724800190939174) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335897) (lf 3539315) (lf 1153035866970128452) (lf 335897)) (node (lf 11745468587) (lf 125351037239324) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 9371873843126332932172) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 846777894545326094) (lf 7449927727) (lf 7449927727))) (node (node (lf 6420178585566483398790) (lf 1026907585519583262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 8486430102297896402974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 1022418279878557708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523817079) (lf 846777895082197014) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 1035930177937129530) (lf 10268893333) (lf 10268893333)) (node (lf 466969) (lf 963864886311043116) (lf 466969) (lf 466969)) (node (lf 14832722075) (lf 1022438072832983078) (lf 14832722075) (lf 14832722075)) (node (lf 3260681) (lf 936849888300892216) (lf 3260681) (lf 3260681))) (node (node (lf 10805772432) (lf 1026907583170199580) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 7600977391653600460852) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777095) (lf 828750301762093068) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 846777896827027504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786292748) (lf 6862963501421172195358) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13893197963) (lf 1144026463994839116) (lf 13893197963) (lf 13893197963)) (node (lf 17248936145) (lf 1153006176934510612) (lf 17248936145) (lf 17248936145))) (node (node (lf 10805715085) (lf 963864884028997639) (lf 10805715085) (lf 10805715085)) (node (lf 434227) (lf 1026907584512950302) (lf 434227) (lf 434227)) (node (lf 14027432081) (lf 1022424877082640398) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466164312) (lf 1153035863883120662) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579283) (lf 1144026464464650316) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957909018) (lf 1144008871808794668) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 1022431476971077688) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 990896382364319806) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565667) (lf 1144008871808172060) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 1035926877187604532) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500754985) (lf 7010591487311040937996) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 1153030368069730352) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 1153049059767681072) (lf 90119)) (node (lf 125906229502117) (lf 963865983540641820) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 9371972909123995729972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257833) (lf 855787292689154060) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059301) (lf 8412490003615593103390) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 963883578008715342) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919761) (lf 103364831641620) (lf 17248919761) (lf 17248919761))) (node (node (lf 14027202705) (lf 1026915279751708679) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1134993975838441502) (lf 12550840499) (lf 12550840499)) (node (lf 14832836757) (lf 1022424877485293588) (lf 14832836757) (lf 14832836757)) (node (lf 1024123) (lf 103364831690778) (lf 1024123) (lf 1024123))) (node (node (lf 12550627467) (lf 1026933973664432206) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 7896017207143898185774) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364418639) (lf 124807724630084) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 990900780410830918) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3244383) (lf 972878680890736696) (lf 1335431)) (node (lf 1035923583082487942) (lf 1144013269854748700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 8486430117691059191866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 1153049057351761932) (lf 1941675) (lf 1941675))) (node (node (lf 42334217805837) (lf 8926265372) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 7527082316872943042590) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 9298185951520720978006) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 936852086518841364) (lf 958515) (lf 958515))) (node (node (lf 83417800140907063963435012) (lf 1035923580733145134) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 8412526040109193527340) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 124805576917028) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153060609204125884) (lf 140750106083354) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52231030431767) (lf 138547525812320) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916332548268) (lf 9298077843139431333934) (lf 103916332548268) (lf 103916332548268)) (node (lf 843875) (lf 1022435875957178438) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 6789149506826970382372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3424615) (lf 118759873036376) (lf 1105927)) (node (lf 15637749927) (lf 113256140750876) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9371972912422530613306) (lf 5973286983) (lf 5973286983)) (node (lf 1941709) (lf 990879888481943566) (lf 1941709) (lf 1941709))) (node (node (lf 81604190059559036492267526) (lf 918821194328277022) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 7600977379558972555294) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 1135033558257041510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131061) (lf 891800697216483350) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 1135006071070359604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228276263) (lf 8412634126500250615852) (lf 4228276263) (lf 4228276263)) (node (lf 53332287348809) (lf 124807187562532) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059068) (lf 91270203293734) (lf 17249059068) (lf 17249059068))) (node (node (lf 7010483411371519295630) (lf 139647037456504) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 9371981913024715604014) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229124) (lf 846754804666581004) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359031) (lf 7969822193439333613606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1253511) (lf 3449251) (lf 1153035867104346182) (lf 1253511)) (node (lf 12550791339) (lf 125352379449372) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 9298122895628379537484) (lf 15638077641) (lf 15638077641)) (node (lf 2089199) (lf 855762000834707470) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 1134993976442454046) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8412679154799943008286) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1022435872064864268) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800663) (lf 891816090379272214) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 94566053838892) (lf 66524279119913) (lf 66524279119913)) (node (lf 1654938) (lf 1022421580829409328) (lf 1654938) (lf 1654938)) (node (lf 3244301) (lf 140749837697080) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 783720896249823260) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044446) (lf 9371864822732938641460) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805726941351) (lf 990879888347725836) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506497) (lf 891816092124102704) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 936852088934760504) (lf 155659)) (node (lf 8412526040113556504708) (lf 95665565057052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495683) (lf 1144013269855305780) (lf 13490495683) (lf 13490495683)) (node (lf 909421) (lf 1044938477039058956) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 86870344319004) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 9371720695450234617886) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 113257751511118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248886961) (lf 990879888884596756) (lf 17248886961) (lf 17248886961))) (node (node (lf 5570207763) (lf 1135001672419213317) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 6862972516317008347180) (lf 12550824083) (lf 12550824083)) (node (lf 16443482309) (lf 1022418280549646358) (lf 16443482309) (lf 16443482309)) (node (lf 14020088513050675347548) (lf 990879889287249946) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069837) (lf 1144027563976278094) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911276715) (lf 7527109347266800336942) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 17181728956) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244315) (lf 972891879459455056) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3375457) (lf 140749837156408) (lf 1335443)) (node (lf 3288670247) (lf 102261024309276) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 963872581281824826) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 6124994650483552600078) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017453136196747268) (lf 8926461980) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941189349391) (lf 810734802398773278) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117504253868195217548) (lf 9372081014206750490710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 1153029266679037972) (lf 679987) (lf 679987))) (node (node (lf 10268876947) (lf 1135002772669693998) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025317) (lf 7527109346167288709164) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 15235252384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 140747823890458) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551960982613777367054) (lf 125353252028516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1135011022429913260) (lf 927837188803641390) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859747) (lf 124808529166416) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 846777896021721124) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3359083) (lf 140753059151976) (lf 581639)) (node (lf 12416589993) (lf 1135020364117164060) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1135009369001230394) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 846766899428884494) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044522893318) (lf 963857190602063902) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 8486421095098641645598) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 1022398488668962828) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549861) (lf 140748227002390) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 918836587491065914) (lf 1253401) (lf 1253401)) (node (lf 11437512781245633052694) (lf 7896134299634698403884) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 66526963769369) (lf 1022418281623388198) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 936845490254381104) (lf 3449251) (lf 3449251))) (node (node (lf 855771900802154638) (lf 783713199668314140) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216705583) (lf 7527109350565335220276) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1153002877862707212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 140750106181670) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253509) (lf 3187075) (lf 140750776680518) (lf 1253509)) (node (lf 6862972516324592599178) (lf 1135033558256893980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996995) (lf 112158239883340) (lf 5167996995) (lf 5167996995)) (node (lf 16040911055) (lf 8117504219226196017166) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 783720902088310828) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 9371909846634584522782) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 1022398488803180558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974935) (lf 7305766419586253045782) (lf 974935) (lf 974935))) (node (node (lf 14564139161) (lf 112159246516300) (lf 14564139161) (lf 14564139161)) (node (lf 12416614568) (lf 1026915281094344748) (lf 12416614568) (lf 12416614568)) (node (lf 68725987057693) (lf 1022435874480783408) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211535) (lf 118759873577048) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 927836086473162780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 21475344440) (lf 9298086853637220974644) (lf 21475344440) (lf 21475344440)) (node (lf 9076870068535266394278) (lf 846766899294666764) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 103365904941104) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3473751) (lf 7674701319752812838968) (lf 548899)) (node (lf 6912598055) (lf 918833285130780700) (lf 6912598055) (lf 6912598055)) (node (lf 13758963909) (lf 918836585008037946) (lf 13758963909) (lf 13758963909)) (node (lf 909387) (lf 1153029266142167052) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 98964972404764) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 7600842271570151194654) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1135020364117508174) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153052362330144944) (lf 846767999343181844) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10403094675) (lf 1144008872412823596) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530148) (lf 783720901215895596) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 120960776175764) (lf 1022425977131155478) (lf 120960776175764) (lf 120960776175764)) (node (lf 14020088513050675347548) (lf 846773497304055834) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 17044242358287) (lf 1035945571099918422) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844221082) (lf 8412553062806469427246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690018385) (lf 140752723623998) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490079) (lf 990910676015480920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 106501) (lf 3490145) (lf 104466221875262) (lf 106501)) (node (lf 3825541157) (lf 1135009369000722460) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 9298122885732774887482) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1153006176531857422) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 139646903238684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743823) (lf 7600896314765679738910) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 1135033558256894048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 720660612841160726) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 918833288956182580) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8412553061706957799468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 124808529707088) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953151) (lf 103365100175396) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014166282395) (lf 126452763656294) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 9298122879135705120814) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 1044959922616074328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 140750106165284) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1153040264614051902) (lf 1630343)) (node (lf 3154485291) (lf 117655797940252) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 927853679867445324) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 846773496498749454) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 1026907583170199557) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384938639) (lf 7896134291938117009438) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 1022407284762116108) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547829) (lf 1153012774138593302) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 102263641866298) (lf 3825410069) (lf 3825410069)) (node (lf 466997) (lf 963864884700430380) (lf 466997) (lf 466997)) (node (lf 14564384969) (lf 1022425978204897318) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 103366442352696) (lf 3178761) (lf 3178761))) (node (node (lf 10805821592) (lf 927828389891653660) (lf 10805821592) (lf 10805821592)) (node (lf 8523341855) (lf 8486340042399976734772) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798918) (lf 1153006176397639692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 1153035864956862502) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3416479) (lf 140751984640088) (lf 1384593)) (node (lf 26941055082509) (lf 1144052852273938460) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1035940072535146572) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 720658413683654676) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715087) (lf 927836090164428844) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 1134993975838244894) (lf 11879686289) (lf 11879686289)) (node (lf 114912858316945) (lf 1022408384407977998) (lf 114912858316945) (lf 114912858316945)) (node (lf 139654554501334) (lf 8560145016600784257046) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10404098780955983101962) (lf 112159112495180) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101716906541208) (lf 9298194935630231552044) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 1022421581366280248) (lf 16980353229) (lf 16980353229)) (node (lf 3326223) (lf 17181409440) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 1035922479140667420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 963869284357554228) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 846773496364531724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 1153025970023153712) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1153025970560024632) (lf 1335429)) (node (lf 127005338427555) (lf 1026919677798285340) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 9298077849736501100602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 1153040261258608652) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 112159112134684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 783713204634501150) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 117655798022230) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153051262549885104) (lf 846777894947979284) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12013756563) (lf 918829990421299246) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 124805308432410) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 1153022670011826202) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52228882915343) (lf 126452763508832) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 9371783754641110941742) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457348688) (lf 124807723860036) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309861) (lf 140752253616220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3424613) (lf 972886383780364358) (lf 1155205)) (node (lf 7046897705) (lf 1035940071326973980) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 102262635233338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389500973) (lf 103364831592462) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 810734803271188510) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 8486340030305348829214) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784527) (lf 1144052852273938528) (lf 52232238784527) (lf 52232238784527)) (node (lf 135256306630834) (lf 792721505414152214) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 118207768879251) (lf 1026919680013271092) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 9371783753541599313964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135254427492502) (lf 127558583844968) (lf 135254427492502) (lf 135254427492502)) (node (lf 140754603131070) (lf 855775199403425830) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 87421577519247) (lf 1144040758250029158) (lf 87421577519247) (lf 87421577519247)) (node (lf 516127) (lf 1135002771931267118) (lf 516127) (lf 516127)) (node (lf 130307766132901) (lf 127558583386206) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391797) (lf 8560081975002093977638) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598041) (lf 3252619) (lf 1153040265016705092) (lf 598041)) (node (lf 11611234467) (lf 126450683084828) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 963882476886474828) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 7010591488410552565774) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600770206283894702214) (lf 1035914784774340638) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 927828392710619166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656526) (lf 1022421578413490188) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147495) (lf 7010591492808599076886) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 102263507845178) (lf 10805780631) (lf 10805780631)) (node (lf 991289) (lf 9298122878036193493036) (lf 991289) (lf 991289)) (node (lf 1802442) (lf 140752723427366) (lf 1802442) (lf 1802442)) (node (lf 3293449) (lf 972878685319921720) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 1035914782559158300) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 7896125296833490157620) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777063) (lf 103364831576076) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 8560118009296671146032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 11068532857727317475340) (lf 7527046288075924013086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663171) (lf 9372081008709192351820) (lf 1663171) (lf 1663171)) (node (lf 17248936113) (lf 738678309751390228) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456909) (lf 94566926254124) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 9298185920734395400222) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1022438071222370318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164280) (lf 972859989193064470) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102815008776331) (lf 1144026464598868044) (lf 102815008776331) (lf 102815008776331)) (node (lf 11585104751532957843482) (lf 9372080991117006307372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001951) (lf 1022438074040942648) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277077) (lf 104464342827070) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436579) (lf 810743593928343580) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 98964100350004) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 7305739392490930634764) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 1153035865627951152) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 855787295641944120) (lf 155655)) (node (lf 6641602578041397330052) (lf 95663954444316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1035926878395613236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 936852085981970444) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033271307) (lf 3473791) (lf 5033271307) (lf 5033271307)) (node (lf 95119232770189) (lf 8486276979910565527582) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 9298122896727891165262) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248919729) (lf 855771900063236116) (lf 17248919729) (lf 17248919729))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 1144001175227400222) (lf 12148170915) (lf 12148170915)) (node (lf 16443449541) (lf 140752723279892) (lf 16443449541) (lf 16443449541)) (node (lf 1040507) (lf 855771900465889306) (lf 1040507) (lf 1040507))) (node (node (lf 837756402512576650) (lf 113258624122958) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 810743596881182766) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232641437727) (lf 124809066807384) (lf 52232641437727) (lf 52232641437727)) (node (lf 3277079) (lf 108862389338182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3277151) (lf 8560262128882793775160) (lf 1204363)) (node (lf 1035923583015338118) (lf 918836583665713180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 927843785873408058) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 720657313769357326) (lf 1958115) (lf 1958115))) (node (node (lf 80999653353768227677749252) (lf 9060483100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 7600869293167915466782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 9298194958719975735382) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 103364025892884) (lf 974947) (lf 974947))) (node (node (lf 10182728842672787832836) (lf 95666438078510) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447589) (lf 8486313016404165951532) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 124805711134758) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139544861982818492) (lf 1153025968546758682) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 52231030431759) (lf 139646903238752) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135011022429913260) (lf 9371864819434403758126) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 1022438074980466758) (lf 1876195) (lf 1876195)) (node (lf 3326247) (lf 6789194542823244169252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 122887) (lf 3457383) (lf 140751985410136) (lf 122887)) (node (lf 11879653541) (lf 1026933971449659420) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 1035930176930496570) (lf 7047028807) (lf 7047028807)) (node (lf 1941677) (lf 87970460450830) (lf 1941677) (lf 1941677))) (node (node (lf 81605370651179753903570950) (lf 918821194462494750) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 7896125284738862252062) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 1144040757646000230) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566565) (lf 972865490509299734) (lf 8389566565) (lf 8389566565))) (node (node (lf 963853893275631750) (lf 1144013269854748677) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228177943) (lf 918828890037256236) (lf 4228177943) (lf 4228177943)) (node (lf 66526963769431) (lf 1022424878559035428) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 140748629737510) (lf 3260675) (lf 3260675))) (node (node (lf 720663361889681550) (lf 1144052852743716988) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228341807) (lf 1135002771931463726) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 720657313635139596) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 8560118003799113007142) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384583) (lf 3473785) (lf 972886377472131142) (lf 1384583)) (node (lf 11745452171) (lf 1135032458745249820) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 9371909871923351961676) (lf 15638143177) (lf 15638143177)) (node (lf 1958095) (lf 1153025967741452302) (lf 1958095) (lf 1958095))) (node (node (lf 1140973581) (lf 1134993976576671774) (lf 1140973581) (lf 1140973581)) (node (lf 3288719405) (lf 8486466131094915432478) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412361) (lf 124803965763596) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040503) (lf 972880883672088598) (lf 1040503) (lf 1040503))) (node (node (lf 14563877013) (lf 1144016568994218042) (lf 14563877013) (lf 14563877013)) (node (lf 8120639529) (lf 1135001672419639340) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1022424879364341808) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 104466222415934) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 810742494416699420) (lf 11476983971) (lf 11476983971)) (node (lf 139650795946142) (lf 7896134304032744914996) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143297191) (lf 87970326233100) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 936852088397889584) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 972880885953790008) (lf 286731)) (node (lf 8412526040113757855876) (lf 1135002771930857500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758931139) (lf 9372080995515052818484) (lf 13758931139) (lf 13758931139)) (node (lf 893027) (lf 140750105968652) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 86870478536732) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 6641611579735509680158) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1135020364117311566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638077617) (lf 87970863104020) (lf 15638077617) (lf 15638077617))) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 1812127763) (lf 1812127763)) (node (lf 837768498751226002) (lf 7895990184446622285868) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832672917) (lf 124807187447830) (lf 14832672917) (lf 14832672917)) (node (lf 1711436586065756268) (lf 87971265757210) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 51129237020685) (lf 1144027564110495822) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911276699) (lf 7600896323561772761134) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382309134366) (lf 1022424880303865918) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277083) (lf 990906277968969808) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3408225) (lf 936853188714823742) (lf 1597587)) (node (lf 3825541159) (lf 1026922976333217820) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 8412679170193105797178) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017453136398098436) (lf 9060679708) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 9297969747952281223198) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 125352379449440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395718072385586) (lf 1153040261795479572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147925139) (lf 1144009971790233646) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 7600896322462261133356) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 124807321747518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902398014) (lf 747687708834709540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86441664369572064459407374) (lf 1135032459349426276) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138551150149804) (lf 9371873826633658515502) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876069) (lf 1044959922079203408) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 7674674287159932289060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3391851) (lf 891817186132803646) (lf 1171591)) (node (lf 15637815465) (lf 1144027563506122780) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1144016568390189114) (lf 5973352521) (lf 5973352521)) (node (lf 16980484301) (lf 846767998940528654) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938927759) (lf 963857190736281630) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 918821193455861790) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 1022399588180606988) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072821) (lf 846767999477399574) (lf 2072821) (lf 2072821))) (node (node (lf 1677910037) (lf 918836587625283642) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544570589206) (lf 927836087681400876) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 12691792317210438467608) (lf 124807187578918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3514795) (lf 990888685782925360) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 810734797835190300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705567) (lf 7600896326860307644468) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 720658413146783756) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 7674701309857208188966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3219847) (lf 990906273539784784) (lf 1384581)) (node (lf 1417261) (lf 1144040757645852700) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1135019264605683788) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 1153035863346249742) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 810742499852582956) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 1026907583170740254) (lf 11879702697) (lf 11879702697)) (node (lf 12396576851988690042896) (lf 1022399588314824718) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 7674701301061115166742) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1026932874152804428) (lf 1269787) (lf 1269787)) (node (lf 12416614552) (lf 9298185928430976794668) (lf 12416614552) (lf 12416614552)) (node (lf 68725718491165) (lf 140752723509296) (lf 68725718491165) (lf 68725718491165)) (node (lf 3244303) (lf 120958896832604) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 963864884028997660) (lf 1351717) (lf 1351717)) (node (lf 21475344432) (lf 9371873829932193398836) (lf 21475344432) (lf 21475344432)) (node (lf 8781695141208057757862) (lf 7969732107153134878732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195205) (lf 1044938479454978096) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7969849224932702535736) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 927840484519739420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 8412634134196832010298) (lf 125907840344261) (lf 125907840344261)) (node (lf 909355) (lf 8117504218126684389388) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 98959536390151) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 7895990176750040891422) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1144027563506466894) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469257216176) (lf 1153012774004375572) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12013707411) (lf 810743599364210734) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 9297942734051098345516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134155184308372) (lf 1022435872735952918) (lf 134155184308372) (lf 134155184308372)) (node (lf 141304224719085) (lf 1153018271965249562) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 34636696870935) (lf 1135024762902249558) (lf 34636696870935) (lf 34636696870935)) (node (lf 855787295844155546) (lf 8486340039101441851438) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555800657) (lf 1022425980218163268) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195173) (lf 118757993988184) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3514795) (lf 140750240579646) (lf 172037)) (node (lf 7046766629) (lf 1144016568389681180) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 9371909862027747311674) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 747685508603494414) (lf 8389501029) (lf 8389501029))) (node (node (lf 7527046280383705464964) (lf 139647037456412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 7896044219945569435678) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1144040757645852768) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1153006177068728342) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 927840488210939956) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 8486340038001930223660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 124809066578008) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 792724804620124198) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357582479) (lf 1135033558861054054) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 9371909855430677545006) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 140752723837016) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 6789194543922755797030) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204817) (lf 3359091) (lf 140750239809598) (lf 204817)) (node (lf 3959791659) (lf 1135024762163740700) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 927853681478058060) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 792711606051405838) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198697611) (lf 1026907585385365534) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 927828391100006430) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656582) (lf 1022408384273760268) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007221) (lf 846773497035620374) (lf 2007221) (lf 2007221))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 3825639465) (lf 8412679162496524402732) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 1022431475763118118) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 855785095008075832) (lf 3211529) (lf 3211529))) (node (node (lf 10805821584) (lf 963857187447488540) (lf 10805821584) (lf 10805821584)) (node (lf 69823216607263) (lf 837768494790950964) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798886) (lf 747685508469276684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 972868785286086694) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3441021) (lf 140753058463838) (lf 1646737)) (node (lf 59926403915789) (lf 6420241643651337650206) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 9371981929517390020684) (lf 13893198019) (lf 13893198019)) (node (lf 17248936169) (lf 846759203250028564) (lf 17248936169) (lf 17248936169))) (node (node (lf 11879456911) (lf 927836090298646572) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 1144001175227203614) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448521) (lf 1022418280012775438) (lf 14027448521) (lf 14027448521)) (node (lf 66528440295513) (lf 1153025968278323222) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10404224881745549475850) (lf 112158239719431) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1531963) (lf 9371981911925203976236) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 1022424879901212728) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 936853186835775550) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414894044227608580) (lf 94566053412892) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 9298122882434240004148) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 1153018271025725452) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 7969876242132420296752) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 1153029269094957112) (lf 1597573)) (node (lf 783718705347707014) (lf 1035926877187244060) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 9371864826031473524794) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 990868890144440332) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 112159246352412) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 9297942726354516951070) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 1135024762163822678) (lf 130306960662733) (lf 130306960662733)) (node (lf 974965) (lf 7010591491709087449108) (lf 974965) (lf 974965))) (node (node (lf 801725406134829203) (lf 927837189676056622) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101716973740181) (lf 7600869300864496861228) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721043) (lf 1022408385213284378) (lf 52232775721043) (lf 52232775721043)) (node (lf 141304224522429) (lf 855787293628678170) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52231030431771) (lf 8926462048) (lf 52231030431771) (lf 52231030431771)) (node (lf 139100906021045) (lf 7896125293534955274286) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 1044959921273897028) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326245) (lf 127554087092318) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3457381) (lf 108864268386374) (lf 1220741)) (node (lf 11342766245) (lf 112158239719452) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1135009369001033786) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 855771899660582926) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603766799) (lf 810734803405406238) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 837756400163045406) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 9371981942711529554020) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 828750302433181718) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 1035926879268028468) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228325415) (lf 7600977387255553949740) (lf 4228325415) (lf 4228325415)) (node (lf 1108004270018969750) (lf 17181728928) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140754603065534) (lf 936839992696242214) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 105014032031895) (lf 138547391594616) (lf 105014032031895) (lf 105014032031895)) (node (lf 1040447) (lf 1144009971320225838) (lf 1040447) (lf 1040447)) (node (lf 134705812644037) (lf 17181728862) (lf 134705812644037) (lf 134705812644037)) (node (lf 3424565) (lf 1153018272770555942) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598057) (lf 3375481) (lf 1153042464039993412) (lf 598057)) (node (lf 12550774955) (lf 8053850140) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 8412679180088710447180) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 1153022669206519822) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 86870345056286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 9298086841542593069086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416623758) (lf 1022424876948422668) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121147479) (lf 7969822184643240591382) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 102263642062906) (lf 12416393367) (lf 12416393367)) (node (lf 3825639465) (lf 9371909854331165917228) (lf 3825639465) (lf 3825639465)) (node (lf 1802394) (lf 1022418282294476848) (lf 1802394) (lf 1802394)) (node (lf 3326217) (lf 990893083829436472) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 86869471903772) (lf 2886000675) (lf 2886000675)) (node (lf 140200551768223) (lf 918833286473154612) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805324288199) (lf 855771899526365196) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408193) (lf 1153022671488221232) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 7600833264370896437278) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 963883576398102606) (lf 1663115) (lf 1663115)) (node (lf 16040730801) (lf 747685509006147604) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940557) (lf 94567060471852) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 9371972897029367824414) (lf 3557187603) (lf 3557187603)) (node (lf 5839151171) (lf 124804099981326) (lf 5839151171) (lf 5839151171)) (node (lf 13872496543863466033208) (lf 140747555454998) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671579275) (lf 963883579015348302) (lf 10671579275) (lf 10671579275)) (node (lf 11585104749883086422042) (lf 6862999539014284247086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 1044959920468590648) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326229) (lf 140750240350270) (lf 3326229) (lf 3326229))) (node (node (lf 99517413531813) (lf 837765192095219740) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 1135006070466150452) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 7969822179145682452492) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391821) (lf 1153040263674527792) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p37175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7460687070dce1cbc43f8753105a1f741ec8b890c6245148b281810731459631185d91286250435a830b061a1c9c238917d0ace2f848668beaa28b0e848658b28980f30342ec83bf20ad06be2ec83dd07361ae476881af0ce619ac5c49145180d455e3678516a28b08541dd8fd2a27f18f48b4872a9da30f743a045d98bb245bc60645d98bb209945c482690c6218ac4a18565072206040c18741155a1bc4377814b17ea301c113813707a2085476845d9a2de30342ec8bf5228a459c23c830b17d6161c89f8aaca28b17645fa856503022ab42be8bfc8bb345bc6068665230a45bc60686f10e821ce41ed8b890bb245945f5471b8ace1574239915717c117661d88943128211e484a855d030a060c2b3915322da18cc8ba86350e36301c60585a50cb61bac382871310e21d4c3e28841228a107c2ec5185a2de30348c1c6f107ba1d048c0c6290bc944fe1ee913ea2ff197c38386e707a61cb28bdc6670c6545be8bd916ea2fb11ec23b8032a2f706048bccaad0b062ff2386c7070e1a45de8989172a2eb10cc37985f109c2135c16980f901b545ce38386e30cae1cb28b8c5a50bb145b6108821522da301a8b7cbfd0afe42545f5516d88661bcc2f8516b88de450a8b4d1310e25459e23c8beb08fa11fc318894312824574019830d073645965fe857f0b0230341ee8aaca2c7091411f85c6a2c316a42d68220909b1d4c426861ca2bf11cc5f0515b88fe456a8aec09b0306456e23e803288e311d42388032a2b30e8432882a0a2af15bc5105155908a22128a9c5ab0b5a00ca8a8c4730ac9453e23985e4a29b1b942c2872a90072154401514b8dce1caa8a4c17902fa00ca8a1c65322114506383872ca27b169c36686490b8d44ee0f48226a267036413283d905bd300e13282de8437169c3269108835f086c5eb81af0cca303431483d5155a17960c08564843706bc33283cb181906be30f8627035e091411f821b1816179431b8c030da6171a898d13510fd179630f8627035e091411f821b181617943328c0d0dce1c1432a872d10fe1f463a988710e1d179635f86c70b8e300a10dc21b0cd22e2210dc21b12860aac3318226843744f43328c0d0e0e06bc10c8b890776086c60386eb0caa18ac30f82110fa22f5c8988b2904aa1792898c3a1221d1f46383873311061d2c3e8825903ad211643288448e9b10842ec45e7908e215440a45e585ce1ccc89982b8835f44c40f4802d0422450c60385e70bca19bc336866b17122fac606913b0dce1c1c8a086550e66220c44288890e961d343a787d10f921e54314856502de45145fa914717ae060455680c3026e06ba8a3c25906020e028a2c9430a7215040b0813502860d440c0830117ad450e2e789430cd208928a0c62b07620f5c1e68aad17ae44fe0c0839aa27b199c5f58665181a44ee2bf8bfc8e571c1c3955131928644c289cc5670ab944de3678720a26b220443847b390aa1eca899c7b310aa221a898c21f0cde088a897c053043e19bc874512d807a4494099475b90a61d6a895c3fd086d0b2602985dd0592088219ec041047e0784105433386661ad419e51298202076a893c05304820b1410f40b3807a0a440595125822e1af2891c3050725448633480bb0166191404882670c65447e35c85389f07447c7c184431f19447e222844f1f01447601f816500fd446e36a8336a23307841045117866e0ccc36a824b0c15445636b8336a22701541ff846f086944462d385ab0839443e120823f0541443669984431a69442e0f3826ca213097c3194f2f845a08cc79750f980a643e2883c053048601fa882c1150265440e1f0867307c9440608a8165026543fe87680b521fb096c32990fb88e618ca87cc223006210e287bc05508b601fa87ac5a90dde1af2879c115065604ca878d0ed016a194c15050ef870e061a876c03d01651e5e4378796a1d308fc87450eb82d20762874c05303c2088a873c2c521cb014c120822480030044002800100c2108c3aa87f590da1fd2871c6490d9a1c8a42bc46500fd186643887530f9e215c1bc86190d5d183e30786130d5e0de442c88650fa509f613e861b092143862b9855ea1bf19d427050dd82f605fc01950dba12a159486cc47d086d435e44087cea1ab1c1c18086e7070242a439650d3910220b2868c4e508d6123a867c47920f54336272859ca1970b9c1f7427d8c7e09f2864c205054542862d186cb0c724282863c35507d94316182833aa187072416581c68b8b169c2e250c18c4a1c9a85fc1ef05ca09e285ec5670abd42ee23985628fcf222c1f787518ea21f9a85cd085105942de0ea8f70835304dc0d450b58e26184c1bc50b388f21572858c205215f169c20d85cca15b1b2431e870ea1571b9c397509986f61a9484c50a99106429e43a87d084fb029413e50a585fa0de2851c5730e4d42860f885b8a13f0db47b2509d86c60fb284dc4e50b3142661be86130e1d202e3b5886d1015425e0c0909588f21592427c7070cbe0954396836f8c3a220c43a884e86db0dbc03c836ca1271b0431d870ea1230c041bf508f8a8e1b7c846c6c521170d8c37f508985ce197c1e183eb0e5a421e3ee9085910221fa841c6cf0e4d42060528ddca0ff02940c841d786020de20eac1d500e6075a83ec3ff087941ee2b9855c898315e42358421098141e612c82571629) (ReplayFast.packedGroup 6 0x474a8d4c673235144ee029913a85930904164512f847e44ba059c0fd0165458e2d39162a2570154895515984be4562899c6752265301e0288c06a29b19748a65119847e4462880c03f2201441601f9104843f014c10f422180a60882111c0530445089e02982268873015421c443d80aa10f221bc055086d10d602a84348877015421d507d80aa41f2112c053044908260208208817300f405c40b5807a02d20f6c5ad03d910062d58400826700fc09940df809e037a071c04f01c517c62d485f0828b01440a2414780a2051a0a5c05102950526028814881c3013c07040db809e036a06ec04f01b902de01e80b6817700f405d414380a2050a2e3c5a70b8d172e2d385ca8bdf16a42f745ed8b5217b22f5c5a90bd5081e0208206841f0104107420b8082082a106c04104191076021841ca15b1c1485645c98b4e17222e6c5a70b9949460279250a473010491c52118c8e48428b0c05322c144460219110a4bf036c04a925d812e18ca92dc4390b561af292cc6bd023e495292bc62f0d794956317862d013a454a929cfb91fb60d0c76b45d78cae175a928c0f909964932927c4c921b1493604b80dca497013c02982dca493015429d52478b5a18bc10582a2a48b11ac27284c4a4670bd49195243a48615fc2bd8c86a487323c2c28c9ea48305ac0ed523f82da0daa91ec667247711bc26e523980ce009410552379bbe3a1c0c78f7aa0a3399482884bb209d48d633384f30d3148ce33384f90d311f4638287d0a387169432d86eb246521fe1e6887e90e7470c4395233842a175a43fc65f0f9f1c1443f47538ea61f3a918c6c70c6e1c3e382870ea45f097c151522d814a37923d6c8550f5948ae7da8ea90626404a914c7c910ed421e84383eca44f1e2c0b95225877e45da7e1c3bb05f60d542d1865b0dd608547e183490be61f342eb87e91091488e12c91c88e231c1438850a584b24292910c2810c65487e7488de903123c4289ac6630d2921fe387913510fd202642a8808a43b0f0c1dc8918a43737740c48f048fa31f443e7521990fa1d441f551778e0a45dc3875217861e1af290ad1cf241d20fe18a87c1907e21543e0521384ae4722908c03d00820bb412d82a2a41f0bec1aa8348a41b18ac34c520b8f661f523d7c8810f5d47ce8f98060a4130b0c165839aa40f01848f980ae9f8701040218fa51f8e16cc7e152058cc617b2901c04100863ccc7b1cf630b663d62900d0d70fb947fe01f80430a32146c2a185670b3147f642a883ea3f7195c2ea475990ba1d64030480f901e01828f1c06123c607ca41ec83d10ca21da8fcc533039947de40b878190da1e028f3c16923cd47d640c877990de1de28f9c7630ead47c63dc88290ee547be0848138a3db05840a151eb87960f1c5e54859869622143e4c8650f91206e43288590d5d1ef643a87bc8ed7217440d45e790da1daa296c6e90a5a179c2ea480d901a1d8e4378762a3d305ac8f3c10100fd4796081807e933726644cd807ea3c71e5c3ab475b80c21d6c40e51e186520ea2407c80f0eb1477e40d880f90ba203a8eec04f05c51e6642e8798936726c44d9807ea3b703e403f51d9a10e0faa8ebc16d00fd475612b837ca3a70bb433482dea3a318f43895137861a0c2c23843518dda0d42409c573226d1c6e4328812835f1c6c0d78bd68e371c6c605862320f51f663f487d8a39f1f2c423c855108d075e38483cb03ad471e384830107920de243fc87f0f9e1cb6383872d0d520de2848d0d710e11c6e38d91c710e222043e7909104ae191c59451cd85ca0b6a848c7090c4642448e5c16f0ac9472638483b303ad471e38486350e2547168a98632a38721d4417474d8b4a1d328e0c3d5215546fe37186570e5542ae38390aaa37b03dc06e51bb8c5a158a8dcc2e507dd0d4609b8350a36f10842ea51b58ad618fc05290d0a36709341ba51b189e6136a8d7c46100fd1e2e436878aa35b1d6c03051ab88ce01fa8d4c3db0e7d469e2f1860a8ea71d4c3d448518c8a1a4a30ec8510c3946963328738a347191c23c917aa34319a416d519f826e3bfa8cec6f10e71466e09b80c30359466638286e50e5d465e3188564a32b0e6c8c9c30b061a456e8ad8564a28b097c3289145072546463289082a31f11cc2ae474b8e9621ca8c6c2650c65462e13283db0ce61d0435c839aa31311bc8c2c0d909b920d635c8740835f20d42b981ae8e631c1c39845d984d606141cc41af835e46142ec915ea30f19743985185906a2ff4510856b17c245a6239907aa28b1ad43934835906a06bc2ec8b8983aa3e824a1c6650e7d20d60d78aad077a2ff46058835228a06bc55685d9128645a43a283db0e6e2e248ba8b2904be191c0ea8d3b0c6611e423f8beb01c6030c72351758e0a18f4173871307de434e43988750fbd201e8698806a2df199c88451458ace45142b05169835e17648b74835835e17648b4883522df07547be4835835e0ef4556474f8e9e20d28b4c387035e176485b515f83aa3e6a8a2c56922bd301e08c814a835f17943189145180e45a43a28181035d45a68b4871f22db06042af51698c62188c1cb83930d6a459e2ad8726980f45142f286290e7e301a8a2c5e517fa17641d883dd181a1c1c373872f10fe1d4c3ee882d228a302c3a286290c4617641f782e50d32288427191658ada16728a2c5d90762)) (q (ReplayFast.packedGroup 6 0x18cc16083e322120bda9c0c1dd03e54dfe16580f705ed4c76021803d095d02c623783e307ce02c49be8633071a0e141c8931ca6fb16ac21c84dd038614f2058c24d00aa01c403b807b08aa0bdc1b584af2212097c1ce830501620a348a9833b022a0e629bdc305258f0e649638394a6f3097c9a793778d6a0e620d6c6ed077a04dc0d684bb0a5d4dd60618dc2a6e744c4388537181f602ea9b7c15d02914db63bc8782a6d719b4319536981e602ea9b3c1951c7d4d963df8316a6c71b441cf83050e4618941cc5353877a4d4a9b0c39b061a052a9afd0d3218d4d763608710a6b71d9c3be535985fa0dea9abc26507354d5636d872ea6a704dc3769346a6a30d547ab534f8ca20e84391480d901a02aa9a6c63b0e254d2e08c8144a6930f048ba534786aa4d1617d834aa68707bc20185cca6831b5c35e533f8cda4cf637984330bd54cee0f886cb0b6d4ce617d881aa66f1aa439953358cbe1cc2999c6d10e454cc636e881aa65f184c38a532d84b60a92995c25b05bd4ca612d8632a64f07c418a53258ce60f6c3a0532386ba1bfa990d17d0c654c7e38a91310e5d4c7692b8398a63716a437986bca56f19b495b53198daa171298bc6c90c7a1c5298ac6c90e294c4e0ad8142a62308142e3530f842a0ae2986c6eb042a470c8e7d1cf069142c636990b0a6171b2438853098ffa1bfa15dc0c30cc20aea983c7590edd4c161fe8518a48b030c3309244a6071b04933530186020dea97fc16102911abe3e186ae9deb17d409b8ef4a5fb090c11252fb80ea01e40e952f9842a3f2a8e2c18503060e448e252f780ee107297ac7350d794bce03b81d8a5e307547cb52ef8a2e1454976c6d308394bae17383eaa5d305a41b948698e9e21a2973c17106f54b961828336a5c71bc43a052b58b164ad2970c4e520dd0a6614c8632a5bf05740a152dd8ef21d5296dc2050c9a173296cc39f0e4d4b5e33a8632a5ab1ff43e952d3a172166a968c38707c94b3e28d816b08be1562966c25f07254b2e18286bca59321cc2cd52c784ca0f9a407c80f09dd4b1631b86c70e294b0e04a80e2a583097c89152bf811e43b2955c6db25554af60fc82a0a57721ec95cc79103214ade21984d6a56b0f148c352b3a0f6188c40952b18dde19ac39c52af8c7a1c3a956d1310e550e061298380a5570f1439752a98a8e166a953c38d21e94a96417882d0e96421438a860d0e554a8e0ea8f7ea543150c37d529fa2621c3a94ec211083e17c294dc3fd086947562b4926709ca475443d52998e1e4a5e848837aa52b091410f529382ca0daa948c4050fe60182947c81110bd3e2e7cc8f8b0a4e3b3220bc64b082e171293ac64924e94a3604980daa5171d2c430528984920dca943c119250b057c0a15283828614f2940c6c30bea1bf293fc2df05c2098c111527d82ca04ca93dc265072549e604980e2a25b44940995077a25a41da93bc6d30b8949d636685c4a37b024c8de527381260372938c119030d49be23784d6a4db11cc2b8855ca4d719cc8ce52698ce61cfa933c56924cb18ec38a52638c961b4c20d85c489831394260525f84b21c54923d09106f9481e07c80e0a3f719c48ce51ef8c9e15dc39051e78206074a8eac74f0b3147460178142a36f04640a1519b8c7615a438651478a8e1bea89fc0f701c1136631484d8a25b40b437c90749f8b3f142e99020a2430ff421c50ff8ce21ce2879c035240d43c61de919aa1b71c1489f50b58e0a42d286ac04f24bd42962d392468a5b1694296509982c644b2844c03d2241220601e90fe8c2300f4878460f8c22183a43ac705213121be383908890db1ba48db48658ada3dba431c05521b521761e590d48983196426045d78b4a175a42dc7092149215602491ee90a716948fd484b849a479a420c70923a920ee38291d0906f057c1b5482b878e451a414c16521e50df6384837c8b6b168c2da4125806e04922eac5a50ba907d601c81f483e700e40f944078076101a202c03b0809102601d8408815700d405540ad806a02b2053c035014d02a601a80a8815f00d40574139809204e2094c0370251031602380c48193011c06440c7808e031a066c0470199032e02380ca842f012c10b412b806e04aa205c03b081507de01c81f6824f00dc0934425809a1092213c04d084d108e026842288530134214472f8e0e1cba3d5c8750f551ffe43a87fe904321d441d4811910221023e2c8810f89005e42980168fe3214c3f8479b90a61e6a3b3c8530ecd1dc642987708ff7214c40847f990a61fea3c2c85d0f091dee42e877a8fd321743fc47cd8fd21f323e1c7e90f85201641b88048f2b20dc3ca4791906e1e4230ec8550c390fee43283fa8ffb219443147bf90ca1efa3edc7db10551fce3ed87f28fdf1f6c41047eb8fb61ff23dcc82910951e9641487b88f4320a43d2479d90521e723afc86f0fdd1d7643687a08d5f216c35743fb8fd60fea030c75f00c11d5e3ae80608eab1d5c03047478eaa018200bc747002d1d263a48016a4c3222c39951878e0e461a1bcc70906f10e06384838086f71c241bd437f8e120dfa38ac7050e291c4e3828712a1271c1484947338e0e1cca2dbc5a30b6d16e62d185b8a1b3015486c524f80aa493a926c04f249948ce3239232a3db01448f651bd809e46f2902c5a9240948f6279923ca46b191491a51d384b6) (q (ReplayFast.packedGroup 6 0xd8c1d089e50db6281ca2a864321464a3c50591bf110a1efc3fe86fd0be62824286528f8e524a3aa3ec64328a151ee1b69010a8771b44a1d5479a1461c42a1dc643287551de2d486f3268151d628c84a50a2d51ce3b8878ea8e3190c1cf9332a8df4a7c39546afa146499c8a88a008d3b07c4357469b8d3a187c34d486d8b4a21b2a36c1d51d9551ae3388ed0a8d31c5494586faa8cf10cc99f94590a8217c48f6824528cb00b410f54639e9a3ddc1f48f5aa8c304dc765545f82be0522a2ed28b0dfd20464088870a8b701cc0a1545988661bcc29c54578bca0604318839aa6c715dc841528f94220efc5039455141a0d749479057205a0f9c1b6818126c551562bf85831406425c4e6528f941a284437386f30b52281c851928f110a1f243fe86fd0be6481436782110d7a0be41a454538fb2222c8a050af8da642ba391c7430e4550b631c836303e250b299ec3bf22814ade12382f6a51f45048b9872f0caa1974505857b14062814947868b26794a3e8b9872f141615ec5028479256d175637d928f0ba951462b99082a89f450430b8378a89b1efc286544b86ba1bf2504c1ef03e2171c50454498cca4672a23d38322811abe28682fb0d5d083e125820ea87f118420e50a3a87e428c3248a090d862832296c4210a59428e8518a110d7e15cca22c7430e4150f61ae83b3242650e690083eaa687200c3d6848b268609e2851c6bf287a283c50686c3141219248518a0d0d8a27f4a1e8a0f073e0e8c4ff943913c9510e0b7855ea883095c1bc543f941e50f63608a0ca8770e7c851543984ae0ee43608a0f0d4a1a7c2b983790fb2222c8a0865d2166280a858c653216150de239943588fa10720d4c3d5035150ce35c8334a863106c32585cd065e146aa17c5c30a3150b62db86fd10432084430542ba10a4502a14c2a9054a07e41308032a84f15b438954258d921c3a988c64d2621508e2b390b2a84306340ca93a4827b04f429e536b862607ca889c439086a444c9b5541f828e507608d86bca837022c07990ed016a4e6c06d93e388de19d49f154198846505e3f58774a82b03ac05487650fd212ec211541382c214cc0a244b5821204a2256c4b50c4612b2a08c4a9092e18caa07c30b04d20e629f0c44107ee049c9f08404a35709448d5540d8ba6085aa05c64d0b8d1e9e2e9821708521fac3d35409806a03bc3a3540788c2132c319849b8b76126c20e54058bbe14c421c51ab804a00740b691aa8cf31a0c33c8632a8071d8c3af80ab081609bc2d7820ea783118432293c0a803190430553ff8daa17329fec3f70809137e03980b489b3136426f53fb8cd61d023d2c7570f4a0baa9fcc4050fe61da29fbc3ab1ee94fc61128f6527e23b329fac0730ab14fce03e80790ab14fc61a18f46a7df05a40ed53ed88b610ea91dc67124754fae3588516a7d305ac9ef93e780ee076a9f2c67307be1cfa9f1c65326514f863f9877ea7bf05ac2ac53dda1ae4f6e3ee83eca7b305b41b953d79f423e4c2c98f9ca7ab04648f653d381f649029e8c5051d354f3e2238758a79b188c31882a0a79719443688726a793124c2518632a78f141c35e53c5829e04240d181272776031a9e1c4cf01bd4f062dd841ca77f0c241b853bda25a146a9ddc77b0edd4ee608e86bca76f042409353b5824e4db442a512583ca082a198c24b005a449419893b38b82082a9d8c23f043d4ebe092800d014d4eb62998146a757177c30553a98216062409353a7811a02d29d2c081018e02a49d1c7630ed94e86092936d02714e7e04080c8a73b043c0ba81390f0a1e329cdc08b01e60372396c7df0fba429c842872c8d571c24355861d0faa221c39646ab8d4e1aac9c8d141263b42a41bc5257848e082a8d7c2490411143617d835506290b0602191ae8163199c279846f09ba1914058863305a2135c160869704a2116c286860b24ae4e6c98e939106d94e6e39a83e2a63b199c279864505821a5c128938d0a79495e1c6836d263a1b5439a92568a1b199c279846f09ba1914058863305a2025426b82c10d2e177c28680f301b64e660e08564a7271b5c28c537d8c1a4502953c6a906f114361688095095e12c42bb850d0e8a1af41b692a7063a0c6c18382a904d90b0633384f308de137426b80b10c8a1a3412680f726fe18cc12e82c1224e1cd42f6937c9fef0594194837489e3022406344eb889e11247fb442b89d6016427840b188de13cc33385a90b4e02c4128860b08b6135a058c6b70b521acc279864508de199c34b842b247a03dc16581c309ae14f49c980b0a72f197c12c87cea4df199c26e442b88de49bc21584dc8f73059419d442b8d6e16a423780f7059610ac06d9121011612ba300c7b90c014e5603d807d06e532c665d85f519614e1e03a9386a727191427986670e6a0db49c8937d0d2d4e46890805504a2116c30586d524b60c742e6538f8dba1b0437e886710c2211c3a585d50c1a1c3a9c6c15f06e54e269458710a63b11bc26e85a700aa4c741b9807302be05949c4842d271a1ae429e538d8c66025416890d507c60704134938b823e00ca9c4c36d0daa448421c84af0b9a00ac10290eca70f01cc1b9537d849a11bc39a84dd05964dfc2159121095e0a0c045863301b64df49c2c07b06e5448622a91208857093402a846f263a10ac03f815f0a794e0e3fe88848583) (ReplayFast.packedGroup 6 0x170c30555b5820e016c094877d0fe2563c76b805f04520fdcad284091fd216bc0b695a108ce48fc30593bf28ed56961fb805f00b6569425a85af0efa1fc420455b38b9e088aad8c5e104455696293805f00b612d43bb877d0efe1fd43f887ef2b4a153aad7c1b3283556b62f18222ab573b5cad4c5251fd9569e10f8fb8ab4b017c11483f70846109c20285cf09ca182c2328fe6aaff0624abf55a388b610e2ad0c16d2b3f119c2ac54a1840e5284105559d831237d407d959b894a02d2ac9d5971be9563eac9958eab33008c00d845d23c9565e240959581f602d2ac9c229005a358c1178235047a3ee47d48fef04461784a0e952f8dae54baac8c5231fd9563e7ed815f04520dcaac6c0fb21d9562e06e8e54ab1302d46fa5587805a507418e93b2842708a43fa802d0a4e10a42e782132b0b088c7dc5583893a13f2ac0c0ef090a02a2abfc083015155f6378953aaaf7110c211557984a201faabbc16b01ea0762abac487090a3fac2808fe2a69706c49a555738102039c063557188b210d2ab7c119028d55b604580f3016955ae2958422aad34e6c1ec94faaacf092c87b48eb91d623a403f55658ce21cfa9e7c04d279d558e00d802300fd07960f2830e865b0064010807e863b0cb418e86bca75f1d8c9d7556188c6040c27e5291809a0fdc948555f84a2182aaaec66d0bd949f6194927caab70ca48805559811e024431955578b861072a4ac23f2929555625d80c6aaa7065415880c4aaa30654278551b806e546aaa7c03702ae113ca8d554d836e506aaa5c3f70ba61092aa4c1c12519551e04084850155535632394d48e4b1b3c392554582c24d2aaa1c0f321d9203601e80fb00fd13be22480eb090a020440684eeaa83132c2688632aa7f11041fb84232a7b10143af87f6aa7719c43a05539876a216aa9bc3df043d52de360870ea7971b9c1df835523b2450226ac3a32795134e33894b70e7d0b3626984d50c650b0e16182cd0c6554d621f80770fda4ff424080b4aa67149c09c449381fe124c04880b6aa63042c1898124a1b3116c2f190d8aa5f170419e552d82ae049c8fa854eaa571c7c3a255298056037a979c16b25e64f7aa93c2510492171a9dac14f021206640c593b4aa4b13f432284b2aa47025416180de90af041442b55218076112c8d6551f85420a9c07e80b4906f093441b551d8126454aa84d5091b3e11246d7551ba35a1df4093551981e6022c06d5517808200f415355158106029a92bc5a70b5a495a9f3c07b27cd544e2bb841caa230404a87c16303b554361ef8740a70b16a42d38251270a182aa85c4a10169429632890a528a11ee61b687b906e55426228844d1b31478e0ee91e2a7074e0c8b9550786e605b428c53af8ef24ebaa82c6b30a31540e01080630169540619594bea9ff0594a7ec24d06e553ee04580dea9f334dc69d85951a6953de09e807ea9eb1e1c09c54f380ea53c60398374a9df0574a76c1b903a153ae3c887d6a9d304e48fb854ea9cf039c8d6549d82b65272888c45d222152fe2d385ad297d539686b87baa9c7009c05a54e1899e10daa6fc5b31a61537635b853ca9b71acc28b4db79b8236dc37c8d80a9b3119c30540d181a21372a6bc5a70b5a092c10554d585ea1a62888d1ef2221485615887a491331bac1dd91c3042a485244ac895113201faa69c499296b117420e50a5a95a1c7c1d185a90b5a194469f94b5299e42946c081db00f2057468d822306863572a68c2f304a21a52a57c03f295d533e035806d03b553366a185b31aed52d6a5a816900d6076aa65c18b062d53260b6807f049a092415154c781fe13f2a62c75d0e8d530e2c28ad6a97b05fca5e54c18b1631faa5fc249041552f60bd9152a9771b2c2d98314a97334ac69283131a0536ce17683e29a3336a46d985271a3152de0e084e0a96b42949f742ff85da1a52091c12305fe0c5aa59c16f296318b42b254af822a02348a954ad8c5a1572852c075020203ec85254ab80ea076aa54c7432349529e1d9921324020fba988c6d52621469e22d91a68eb71d6c2a754a58c3e189416f54a383d20c3aa50c64d0b89527e22d860aa75b05849d6549d822604ca8d3c245234d526e23c84dc8a6f14dc35e54998486088aa4bc11302b6051aa4ac1e1040d47be36791eea9270adc7dc5491861609a41c9548f82c604ca94ac5f1252a17aa789c5cd04961712749cf131bda0624749548d8ca60a9aa45c16722095226322948789f603ec25854859c8e3b2c0d08f7ca90703d494654818d1219fc319547f80a2013c0e754798302464ca2b546d8be6498aa2ad19707311abe3578a0c9403465c1cd46af9402284450394550d5e281437290a30a8e452a984c1012481452e1df90ab06ba4c244424a018d5e28148518a070dda452c1ee8943141a1d0c2a3835d141e1bfc430874b1401452e50681d5140e2734502857d0a8e3e5c1ae81371ec251b40b681488d5f1abc5034a0b82d20dd24f2c6e722811abe3578a1128aa279443b88710ffa42148df8a0b2296428c99f9459141a17cc2a186db0df527964f28a0f214628069338a0128f24a3e2b3918ea297280c32e914a8d5f279450786f10cca1d045038ed1141a0d7435781d51a5a3d541b68a09860a4d02357c3b1070e0fb43ef874b0d5d27964f28a1113fb1d0ca2449e5941a1b3ca1d89fd28fa)))) (q (q (ReplayFast.packedGroup 6 0x444c2a1954f089611147f38fe31fca107428b85bb0ace177ca0e86bd1dae047478a95ad01063ee405381dd04ee09cc00b846d09164d0c40087d507f613fc09c91c702ed177e6b186b90bbe10e421b8537096e133c76b8fed1caa02049e251139d32017c6fa86112236041c02d951b087e3fa4aba9112a75711248894611a236041c02d951b087e049c3be8767005e358c05480110106020478a8e550232047476b86bd0c223fa4a028fe50886444a308c10700b6546c21f8127006e00bcaa782a91fce3f9426784eb8bbe10da050c46709bd017e7a58e9900be17a476b814f0b7a3ea401b805b1ac613ac78a811d0c2237d40c78feb0142558c07281031fce4eac7f485590a0655d428086bd1fc614c422492911fc94eae0818fe701ca053c024803700b6041c22791ad0efa04a488bc3110626282c7ed40a19d3216f402f85e91dae18446fa818f1fd6053c0248fa9006e016c083802d02d605a47f48fdb06660c4c094877d0f3602840f99381002a3ee415495ad1fc90aa622292928143016c05080a5235a54842278fe31fce12645ef854b17c10a7e14f8625055118460a78fa900b6041c0138023005a203407d90ed02d218441378fdb04b60c4c094877d0f364e04ad344eb8bd23b5c0a7805b004e008c0c4818b1bea3fac40680fb21da02d4250959d02d605a413784811fce3f8c7ed84eb062612d43be879b0fe207cc00a84048bd3008c08c8f1503123d2c6fa815d1019017e03b843f08b6119423384611fca3f9c7f48fe302ae017c76b91171e95017e2338fe902ae11847f1845b1fca0fdc2328fe7087e01dc08380270a4e017c3fa87812af654cc25b84bb0bd1445e01b805b004e358c08c8f15031237d4aa680b51caa12049f045bd9d3200dc02d80270046358c2de8ed702323c5488b8f4b02ba53c49d58189031637d47f5880d01f6553405a84a12b3a116c72a84811fce3f8c7f293e181d64a429d5ce990b7a3b5ca78911b1e96057488b805b020e009c011801b2756546c7f180e500fe43dc2328fe51fce4f8407784812b1153c66b1815702aa3fa47ed9587277f14d4ad0511b805a446a9d5c5bd1dae3d2c0ae91171d32016c08380231ac64eac1608fe501ca0134a8d511b809a012c7f295ad1f71445e2de8ed71ac610fc9df8fe527563f8c2258fe902c2177629985588b7b358c2ee8fe508b64eac7f185bd089611247f491139fce3d2c2e0c16b0206558a2decd630bba3f949d58fe308b63a640a78049006e016c011802d005e16f4a0285c100e603943ac876522263d2c406810301ea37d47f38e552a8e09bc10382090612446a889cd63063a0dc22e0c01b247e43da2decd630bba3f949d58fe308b63a640168fe9222e16bc2e0820729e23f6cac585bd0b5e116c0a78049006e016c013802f1ac65694205875f0fe620643aa877f096a56c414380b5222614741ac8550ab6337d415280ef01ce096c7f393c31ca956960138481016a37d42428fe70d163fc2ac5c14f009200dc02d802301ca01843f9840b2b1e3d2aa78d4f12b15563e039880d020637d42428fe6ab17006cac545c1a22e170474c85dd1fca053c024803700b6006c1888309096a0cdc3be91ad01ca562e87b81691e95445e2ee8fe508b604d4016820b0612562c88b85e324a5562e016820b08b6358c30585df06394eae22d802d0b86082c18486d727561af22eece99029e012401b805b020e00b401793bf0bba3fa40608fe308c2170caab820b06221b5c094851728ea1df424c8df5235a50be0778fe68183149c0a78049006e016c0838027005a0fdc94984b50622082c2d784090fda1d7c3fa878101821d52949c5270092016c08380270eee1df43fa8781235a0306211953301ca12dc06085e98326562a2eed3bf1d3200b423385dd1fc64a4ca1785e904154a4e011801b252550be2d783f7029e012401b805b00c21fcc20453bf888a11047f485dd1fc54a4e072807f247f05ac7a545e98612119c36b83372b4251dc30545dd805a170c1058309277e4452198c3110251017e0a7804900b6009c23284611fce3f8ca0495351be9016eac78ed700b63f6c11e8fef00be116c23384611fca3fa47f183311d320d5cad2433180b63f6c11e8fef046a3ea41178fb9045200b46b1833080bf016c7ed823d1fde08d47d4822f1f7208a40168d6300be0cc6ad8833089bf05ac406405f80b6017c184911480bf00b402d8fdb047a3fbc11a8fa9045e3ee4114820b2766170c28c822300b63f6c11a8fa9047a3fbc2e18fe30b5e08bc7dc805f0b9e178c7f283f708121fb43fa84270a3a4f7c7a542138bba19a4110405ba47e3fbc11b8fa9005a08a402d8207041619341188fb9043e096c1529263004e137c1b5405b845200b491f8fef04623ee411182371f52009c02f805b020e358c1888309025e0c74a3b8e990bd204a47f287770efa1dfc3f887ef04263fa40b6855900ee117c2318fe31fce0fdc20284812aea5622109c7812b1e3b5c02f805b020e084a91fc02d045200bc6b192931d3256d47f2845b2b5a3ee41158fa9247e1b5c18e85df280a50bc305523fa47e082c9d9942ea52704bc94955b5ab6a0c441b655b58242563c76b805f00b608a408381290eee1dfc3c087ef2b6a3f8c9df8fe90427149c10995330a9e16047f653bf88c205b4ad08507247e4efc19d94772b6f) (q (ReplayFast.packedGroup 6 0x16c083802f00ba3fa40a987470bce1e042788139096e147421a405d82263b5c08a8f151fda12f400b85051fd5005e2439420801701dca878000800b00040b181131dae008c00d83fb020656647f4807f1fc610fc23284571fde3f9429383f700161fb4002400b805a1fd409e4005800200b420485af0b663ea4097820a8003016c08380270046006c74c8037002e3fbc02e80011fd2114c06081191e2a05dc7a5815d000a3f9c081959900fe3f8c22b8fe5009a4a44a8d848103125622002cf4b02ee030408c8f15002e3fbc0008fe908a6017474c803700b6041c013802d1ac600142f48189031601dc6fa8feb2b2a5534acd84811caa3f8c02391ad0eaa1df43af82a9025100160608f4b02ba05dc00b8fef00023fa4229805d1d32016c08380270046006ca8d8127009a011c002800b0efa3f9472a87670fe203d403f84551fc65604ac9840482ef084c7f280e50182005c7f780011fd2114c02e8e99020e008c00d842b00fe17a40af8fdb0df256440bb442b818210ac1098fe50182046478a80171fde00047f4845300ba3a64013802d08ba3f8c1fb846d1bea54d43fa84eb027b04f421344eb80023fa410995911fc911b607280e727523d2c72a8777036e03743fa84b72b22108a215cd631fce03bc0758f4b1bea553472a42138182046478a805d1d32041c6b1842b024e4ea42f48f4b1bea553422b821288573d2c3be87fb01823fb407280011fd2009c0ae956308ae3f9c07780eb0b2a37d472a9597036e4e6c25b842a8183005c7f780011fd2017474c81071dae0304ad4845302ee1be47ed92e91e9505de09391f50aa104f62e785d32b09030676b8049002e3fbc0008fe908a6017474c803700b600b409e8fe50a4e3d2c0608fe302ee039407d80f502064f3c3a38df51caa3f9c3b787f509764e7c21482ab0ba6569a060c0011fd2005c7f7845300ba3a6401b83f701824a4c7d49117096905de00b8fef00023fa4229805d1d32016c013802f02ee3f9cacc845d02d23f6c37c840b1bea063c7f58499083a15442d78601103d102e24e80b482ef005c7f780011fd2017474c845300b605da09eced7002e3fbc0008fe908a6017474c805b027a115c7f395a902ed0aa620583110b5e16cc1058fa882ef012401b8d631fda16542a7875b102e03bc075878102ed04f676b846d027a3fb40c98023003606640d181a51e963c5472a8fe101ea4a3416982a900fd11b602480171fde00047f4845300ba3a6401b805b0046006c3c38789235a1fbc072807f1fda14947a581691fb61be42a842139fce03ac72a413d9dae00047f4805d020e56a409c400180023d2a02fc0ff2a1500067f6813d1fca017c76b8049002e3fbc1fd8fe708a205ac02e8e99006e016c6b1852b0972000422f8fe307ee108c3fa87eb0e8e50243c480eb02ef37d442a8e550326506a000c4b90a56012402d80230036203403f8df501ca03d4a0480011caa179c0d19554827b017c76b8049002e3fbc1fd8fe708a205ac02e805b0046006c22c880d00fe37d407280f5281239542f380811fda068c25e80c6814306540ba405f82d6017c1098fe480bf005c7f783fb1fce11440b5805d1d32016c08380230036013402f8fe308be17a403f80e52a35017e02681191e2a114401b805b00be37d40c4808301de47ccac0405f82323c540b5803700b6358c07d805f03a655340c98e5501d64f3c3b784f080bb3a640a6805d029e055c7a58ed71fd2046478a80a11bea062404181771fc6084c7f283f7027a3f9c1fdc4630b81084e22c85dc82ef046c6b1845f278e14d42ac413d890a4fe4ac040a19d32055c7f48f4b00ba053400b8fef004e008c016880d08b2117c2318fe51fc63f9c1fb805f2b2e54f41fb954b084a56cc7dc405f89723fb200bce990046005c02f81570141017e00b802300be02867f480a11e95017e00b911b00be3a64083801b024e1df43f881770426120409e8fe308964ff42058fe50b5e43dc8d38f4b055305740b4925284273a6402f911b002e538c0bbc05b020e039407f954f1fcd04f608381270efe1fbc88d805b0046129424e8feb1fce553c227859701ca153c1608f4b02ba56aa00bce9900be446c6fa801704263fa40ab846d020e049c3be86b100b600bc15483fb027a546caa79521088a3f9c7f18fe50b7e10d4279841c827b558c7f4815701de039c7a58fe71caa05740b4813d02ee3f92236c05b020e10fc232942f2a350fee6fa805f1d32005c1098fe90d62008c00d94f70553041c0ab81270efa446c02d802f01ca553ca908fe71fc616fc27d841c8427446c02d81070046006c23385071fc6084c76b814f247e01fc07293ab2a35084e233911b00b6041c011801b02c201fc07282132a3611042ee8fe48427046478a80830036119c011816100fe01740aa8f4b1fb61704ac780f52b423f9c72a851d0a663f941fb9414802f3a646b18017029e055c0aa8ed71fd23f6c9df941c802f37d402f8e99020e008c00d802f024e005c07280ef01ce3d2c7f38e5508ca170403f8fe902ba05a40bb8fe5099e13ac09e41779dae1ddc3c08037020e009c016802f1ac654cc154819324a60fdc06e80db04260b3ca038fe2827b00bc267813d0869005e6fa805f020e3a64093877d0ece1ddc3c58781223616f47d4803700b600b40178d611ac6546c21f86110902) (ReplayFast.packedGroup 6 0x1bbc2f6555784ba555aafcd3dd260157de131821d03d957d6020803d053d57ce10885ecabe300ac0178186a1f7191487d53398dc24ce2af7c6f3240957b6052863f04f557ae03c807305ed4576ae481f922ba4712af4c24d05ed390e76381a31c85579e71e8ec103463dc2af2c18f1edd578e7228ec903463e6aaf0cf611d7e068c71d55df9e063d840cc8ebeabbb39d474781a31c4d576e6f38dc30346373aaecc2fb062d575e12f8305073a0e62960c39d258157561ae83551815574e875807525d157461ed8265072d573e8cb95ce906b0e5c1ca862b1069129e5818215153d125624a84a70c654d5e1ed9356ab9f464c1cc55cdaab202d2ae5c7c510bd5726a8f808d054d571e07e80baab8b0f64ac955c38be607bc2e355c186ba0d5460655bf80aa10c401955bd8d721d04addc6290ac9419e2109066a04304040e84edfa04a3b7c2959020ab73026c04684b0ab6f0a94ab6932aab6b014402781ccab6718a42ae55b1a92a17842e3511fa23e56b68f68540ab57458c11055a987760ef454f519586e60ce2789d1972329081e2e68f13040d569e4239170a3330f142c49198a30b19d48c255a584ca0f641cd55a188de191491e94090961567604680b8ab33191c34c55978f661f2aa19c6b128654af612e92bcab2709948915455830251520a2c11302895646a2f814902b60cdaac7c66905da191c34a82a12b1717cc0f785b6ab131b9c84290d72282185c8e4558788e619148e25585a46221c486b90850d8e18dc94c837d0d52185c8a045b78c6e1b1c2db515b8612456a965c4792389176618285d90306454c96555818db61b043ef87dd0e9642149be870eaaf711fc019557588fa1572a25c6e1289555ae2399142aad30104037803f00da0dcc19947b98f720cd2aaec03300aa4ff2aabc1f903d9471e3879091238d5556323955384be0a82aa7c3b3200d55361aa83bb200d552e12c9231212247228e7c215239e551e2fa91c2aa871c3c43890d707721b9c8e48617253d54f6334825b05da191c16d833d054154d612d86470c6554ce22d8434a2df191c23c916e8b1b197c2c580c30b1a1cca6f6c0a51bd94a7e94f9140aa635094848885aa5cf0bf4973544185fa5102a91c3590dc21bf20d6c58703594c66222931886df1c1c1b7514b8db6452a3d3c4470f4d50b6365942caa4315ac83f525b80aa496a878c58721e150163739404a237114c88d44ff8db613fa00bc0eb002d542e0449552a863044c98946d58daa50c29fec66b27f9154e22985529fd705547f5478b80a21e2aa7dc1552a6116fe25085be800b03ac00254f782a654caa78c0eb2a8d534632394d0a74b039c9d254e382c6479aa55c15309695036118940ca6d708d49b554538b064702940c6dd250149162c09244a76305849d8534384964d0a8f2c24b23c9126e232849a8bb7116c2ed45dd873e17729d9c24b27654e4e0979392a85f03ccab4542188c2555aa0ac2452b594e7e3789324a70308ac9c0486d8cb221b29bcc3a126f127fe073939e8baf1b8c2eb4855829e2152415c709105520a601f88288d5f1abc4ff54098116550a9fdc0f329f54d8e37793faa5b71b5496d464f8c9e4d8a94dc4552535493e22b924ea25f0784897512b88aa44aa88cc0412231501e33a80d905c550161e5945303ad4ff6377929486df16941b791729ac30c246b053f9a53e27929fac74321c54f861da94392a714f16176932c8c0f1f6443e8710882f181c20b53bf8d6252a2999c3a326654ede30686132721475e12691d6a76314d40a353ab81fe02ea2e5c6d30b954d0e23095b6a63300ec026815325260684a90876f0f0e03140069532a52701240a98758a523081c98c8208a47f08c42d981dd03e947d607b80df2a46497216ac26705aa49728f9c2450bc2182a8f2c5c30415469e08581570316049a88dc23d222f05643ac51138c8e1a5a2a9c1590df2154a860c0fd0a0d42be07b928c9fdf202c2764fed8c5618c42704feb862604aa7f4c10303b53f9607f84a1274d3f8e16886329fb7040c9204fb981f2037a42bc24f10ad3ea604d80990c653b5e36983fa8bb7176c2668436881703fc2054d63a2c6088a6b0c3070065207e0f093b0900303e427e47fb8cce11bc3f8c6450c651fb62b2818300651e2e0ae91e48e7719cc1ef873a8eff0d8c918928b25011d7e183830922f91b46322846f247a192e161861181ee4352300c46b091517a622b84368bbf058c0e842e180ee4fd216cc2e10c560b622eed1230da243022e7c88b0e61170644190a7260116fe251808d237655620d4c589035116f60fd81ec8b1b16340d545bb81ea49ca0d4d1c1035216363ca88888a0f023487644ff8d8251ba275d243197911b60ba878b0eed10ae22483f7097255aa204c14f276d1016a3b813287f719042e342a98d621462143c4352aba10e209ec081027900060008f4a8427192c8574001800205de03c94aa827b039c0544117850e18ca060c3f72af501762c9858c80b74f2405a400180023d2a005c45900fd001604495548003000408b8023005e358c0b180051fce002cab1880d1bea016c2288449089e110c7f78fe31fd23f9428394050d79016e08a8f1502263b5c07a8e55032a020c01a80e50092016c02e8fe50976555400b876f1fd61d640a985051fd1017608a8f1502263b5c0ca80350092))) (q (ReplayFast.packedGroup 6 0x17d499d882125015de67cd8e8f031e379ab7dc3012df6488abbbc46309f959563779654aeeb5024890966aaee713cc26b577184960cca39ec73922061cf2bb7c1e7044d548630185c8a9d705c4b1b94eb2a415db603984fcaed7036486f576989ca1802bb3d09124454e8608493a0aecb09641bc576386ba5d863ef83eca52f4a5c38857298de65ca2ae5d5cb06915d7e22994e8aebb41ec3119082aeb720f438a575985da444ababc5f32bdd5d56aba90dd0abd5d4e12e821eaea30ff420e574f8d86593aba6c5f305ff191c33482feae97191c15057498af64aa2ba3c57f219959b6331966ca6fb218442f874b210a4df2950c6d324c6106c2f992a10a254c863339320a9d3054ca7457378dae144c28b84152e6d5d16ab684dcae8707848f2562d8c7658b2ba0c41d0a35548e3629522a117151c845573f8ffa5a32b9ec57f230d5cee1f181caae73117c28d5737826201fa999c65126655cd6272973483eb07740fa57358ad61672b99c35d06955cc612d866905da0b6ab97c53d2e5b1bcc89552dda5ba04a2b95c16f21c11e761e5835d2b124f6a10bc35d07d907d63d0879d042e4a040fa4881aab2220284dc57f21355ca62198540ae4f19742c28732ae4b0c04a61c3cb29855c8e12d82dcae43188c3148694a5734ae43eb571faada0b72337c6f30cde17b2147c27f051e18ca3a9c75304f55c7623f80b4ae37198c2f75719a53617bab8bcab5267e2af2b7ec6f326365bf429c534586b24d12b8ac16f26015c4e33a93288bd7198c37986030bd55c461cc86bb0ff55c3e08d814aae1b191c34a56e18cc65b82b85c16f10555c261088348abe719ac37795f2ae0f1efc18a5705885a1002ad8c6b12b615c0e021803d09654d969b28876ae035a1439556ff88d2472ab7ec30722b610c486e56fb842a1f4c3e48348adf300b40c356f1ade24252ad3d41d02952056ad38814adef55b4151532fa14e1d2c9978378adeb0b64122927eadc31904b7056f3a1d20b6aafed5fd23855bc6379843328b24f542a04277848a0892139c27304ee1872b77c08d2b290f5e1eb9140addb11cc2ba8562add70f3ca205391879a197c12c9390add33ea40c356e781b219d48c2863105bd5b9605e82e2adc756cc97156e18c061a52b6fc62b05495b7632085c4adb7191c151537da6fa1c52abdd5752af61572b6cd08521ae513ab6bc5f50bad5b5632382a490ff095c31e887ea48f491c38856c58d66169c88c83348e771bc439d96c4ab1f096cac756d382e220aab68c55d0c524672b67d6cb1c015b3636685c6ad9702e4ace80910ac55b269d595c70d315b1e37886bcad8b59dc881919cac231bc42ae855f0c5a11fcb084e1b9c361c7c70e54458c865112b61c71f0abd5b06b42929ead7f0d8c36d886ead7b18fc35556bb86421af2b5cc6650e814c3e12a82e7261d5ade8439172ad6b14f40df963dac7a1592b59d3ab29355ac6020803f06751aae32e846b0d555abe31e9542ad5b0d74a6056ab8cca4b8ab54d0d325d5056e173943c828b056c0a256a7a55e5a9643890d724255a8e09a853cad430f0c65b569f8cbe4a7ab4ec65122b21a342e3569b8c861c9ab4cc0d905b158a6b148334ad2f03ec9f755b784b6191c17695b6a033407438f9018ad2b0604ad25693842a45c2b48d0a92c195a3e33384f30d2d530e9db9542a9830ecc0b895f8996f197c8a04cb1996232da2c4d4c10b12530aa60d4c115c55a1632f9684a1fb19a487e568d8fa62214a27568b87862e4ab44c1cd03925a1e04980dead0b19745d546078c0e216a9b9c65f07864dcc8a0518d8cd24632b41c63d253d54d63349534ad030ee4b3fc3b5177d1b463689234acfb19cc8c6567b8752404ab3cc1850306454ab3bc6f10e7959d633990fcace717cc9028cb4ace3434c1f6566fa096398c0d18eeaa8af0f74a2b55a189e65682b36c6030d2d3b463788ed086fb0edc1be51898cca13cc8c4566b89e611bc25756698c7631a2b33d28b2c9d59960b88f04acc721ac3a883ecacc3104496d565f87be54eab2ed38727dd596eadf9294acb30e84966565782d6076293dc3db24f5595633585eaa65319448529328aca70ed41b193dd2a715946378950c90cf219c37d550d8ce65432b27c6e12645593623f80b8ac9737747b584851ed1592637c8f72ac8f199cab6949aac8b078415156438c7a4abc17382552c0621e2998c5a5266142fe85f85c698ef17d463b52eb87764baab20c66907cd58fe12a82e72bd91866aac80b88c1f1c141d983010dda183c30c870eac7b456cb1dc62d0d79456e183915aac73358435e563782e25832b1ac39b072e0c141d744078b66101ab19c1891bc958c613283d9072d58be18295a4ac5b11ac30e562b8cc21872b14c1ef04f1589e02980550be1589631882a2a5f30eec97c5623877a0fb2b10d12109ad587e0f08220ac3b1bc429c561b8ce64b8aa62c135069d0c0e1a5834f0606012ca628216ac330fa47bd561796622cdc99f8b2eac2b0ec49b1481b8b4a206a3e0c7c10a19584e23c8560a42f00bc0189216ac234ee40c3560f88f24612b06c3b326011f063e085b8ac17169432c861cac1319d423c8632ac0f06d40e856058cea135ab01c7ad04f550e6a1c9440ac0317cca2555ff87be4d8a40dc6e91035473610891cd07d557f62f99310aaaf0c1caab55fb8cd6) (q (ReplayFast.packedGroup 6 0xfc19c44f589ea03428cac6d700de010401f806d23295ac636b83052d624572bb9c46f2ee55f1633283e125c55f0e8878224af830edc10b5201a4264804b1145d58dbe108432c85d4af7f0e448cb515da2ba575abded2af21a6432a8a3c6df228d4a563319294a78b191c9e257bb83c609b28aed15d25815ca63498695020a13f22ddc1b30b7519b633684332e5206f4270531fa63e21f2b6bc87910ee211c3fe96d7067e4a022eac5f50ba94e0e1df938328955ee6842917eaf6f15bc96243d78cbe0f5a85dc18121755ed621684d6af670efc855533587864cd2bd8d1310e615eb68bf8bbaa54f1cc43978617254d56b6305869aa66f1c1c32e846b0c3a1f54443933706f1205635895ad0a7114be40a852eab0b0ee4ac2529da53a14ba8e3c257238d5e8e43d874f15795c963739724ad535aa4957579f90564244a5b54678cd243ea98fc75121994b260c095d6a44f19b4a33515d87224572866c35d2c45312e21685409893489c3bb4c4786ba30eeac083ec98630f84abe4c258ce2135a60cc09324e12f5622c8438957b16048664a318b023e6a3ffcc3b2f462af4612857118321ffc5ea8c49184a15c460c863b187628c42b697a3157a199c9648c31212a5e7c62585832f5a166c2ce854309c6526c0498187023214f436c8c470d820f5498f579fa59230c43338bd5189230942b88c1918764b8c1d88c472e6a4c0a964cc250ae2306461d8a3117aa31242b697a3157a15f462393030a8e4b22612d79f18765e8c55e90b30fff30942c08c3b09ca2f54624863b146245943ff882eaf5f024c0c357ad98762f54624863b146215b4bd5c959105d2f562b986cf288a312c6238bd52f462af41ae97a897ab30ecbd18abd0b022f52bd4c3c5210e4d529add35b08115e9e2c59186af4b1b4c8154b978c762e5aabcc4652af15e8e30a8c3aaf430d8c36286fca55b11e4bb546158c2a309486792acaec7151c8464615a55a15ccbcf8615186215e495686cf146215aca228c4b188e45342a392d2a55b312462386c1187618546188547255a593c430874b0e2a18ecbcf52ada55a30eab9ac74b2ec52e5e2b78712907f1b6c395461598762e5c62489fd0c2a312a32ac2fb107d185632a857f0c2a311c36d872b11121d3c5cb8c4922d23064b9a8a30a55b15b45184b97af3e195430a846b09ca4ab462586f12ca22e5c62396b90d824c0c1d8887910ee21f41ae86e110121f243fe87510dfe150cb0e853d083e04d4261834f05620fc2956c6550c2a15fc62386db255a4c0abcfd26d1831310e36985c68cab2f546248c251886312c378957d187619546234c438dce18541df914111061d2c5ea8c49184a42cc9368567269a30625ead0cf18492cde131960892b71b9c99e49598e961c4a3ffc5690ffe1d2c30091b526164b142018b3718864b6c5ea46158c2a2e5c32f866118963094378957d2952311c61d8c490cab425436081c1037e48f460c930310ee1ff4b2785430a79185632a86150c1a25644ad96511896197461280d9247a3064bcf84790aba583ca5e90df2a6a159c2718a3104c62cdc0528633091e190c4018c4910f220ea86fc0d908f2437421690deaf3f5944625865d212a3092bcec6970d36190c3a242bf8482079c15f821eaf37202426355c3878a28da8f1c22b23c54b7604080c4a1830a44860519188be010c02780f723ad40ae36287bf0ffa1434ae195229c030e848c849479c021d144a3501f877a2ac24a5c1632209251e700926d17ca102c5ec836d06ba251c701894b16560294512494b97ca303c31d835d04be52dc809887d0ea228944a58f1d03123a847b283ed291e0ec47d9c30d0735252e1c48387203a0ef41dd8ab12d2a2e2a4a3ce01181e49b41b6835d2f36404c04f8be50c761b044a5894706ba0a4414e8297296e2894ab68fdf1f6621dc43d856f1cbe03a411987fd0f2240aca25964f08a6407c75092dd0321407e2f98fb30a22143c2e3901f0b66301296ec15702164b72bcdc3af202538069368be508162f641b6835d144a51f41d08b2b014a380470193711ec938065128be516560294600871f0ad63d7c9b88e00af331944a2857978c8a5e563a28694af2759c4918578d877a3d5a700ce030e3e3802b67c481014a15acb67571f817256741358398aa3f1654806515984be42941d0864322b2547c153867d2ab15c1e1f39122acf74c5c0f8970710ed2146279866710a14b5e13292d68b6f16dc41e92c488171e741bb86e107660d74b8f87452f2659ec36b978d07da1f843ef87fd214e1d2c90992232392184ca138b7d1796191c205866905da330c34a86c32c0159ee1b6967aaf271e74bc78cbc8dab15dc36a864eaf1319a412d82ed2f115c7eb8f972b2c195c7e1ae83b327b9358e2b984d4999319a412d82ed2e3e0a92205c64121624c4410292db0c063324b7d8bcb0cd2096c1768699054655b420582dd0052358abc8c1bb05b95e3e360835d2f170eccbc5578d8f3a0d741d98a750d825e2ebbe9760800753a4001875aaf135bdc16e57878a42183a85fc6412dc2180c85f57858212546abc1c52106955e062a3964eaeff1b04b2788612efb429c3a591c90c261c3ab62c6bb2d895dee1ee9478880f1134203550b81d2542ab36c6412cd95c9e3729726acd71914b35533b8c724cea41fc639267607c441f48218c72) (ReplayFast.packedGroup 6 0xbb4b7b509994be000461e89e50f5e31b42b78cafaece1c4a3d7c9e514be000461e8397195e2eeca988bfd2ece1eba657c1d714be000461e96750b4e1adc657950d2462426457949e58c76279295dc6d70c5a11fcb1c5253ac761592905c6d70de258f2399c6e30e6546ce37596faa26f510485497268fa31f441bf509990e2435cb1b50198b52169c30541d7800230f40eb86130c1a501465d4fe1af7221c20ebccbb000230f41e581d693cb49b463641d79976000461e89e50c2e197464681d70fb221f4a1187129e371b1caa149e59976000461e87cf1e3621c484289e49e37000461e825716ca509478d8bfc8f9f1f3c7f086a526393f868a0869f0f9d3c6e3d78a5e9e030e5c1bc4c9d876e4b9a3a6c001187a1d3464e8cb91e022ff4999874319760ee444487d706023c6a780c001187a327465c88890fae0bf4780874319760ee478dc6e7289d3c0664e8cb90e9a191c4094e9f85fa513a64eca5f0e9a21ec9188caf193a2ff43d790b10c7631b264ec001187a21ec9188caf0b4e1d343eb9539262a2eec87e8c6c8f5f48c43898caf0ade42c4636474d8fae2d940009213187918461dc92a687ff17c42f683ff2a650e5e00083b318790ae61e39223042a482c15c42bb8dae207c10f82430669086e125820881730c2c134839a80031d3400080b907b23274ad2830506da2ff41aa8f1b04ca0e5c35d86b90d6a086c5b28f5707da1f7c3a590ad1972406452f818d031637ec84c8e9e8173086c5b28bbb05ce02e43088cbb0cbe1ebc1cf82ba8f5f32ec10d8b650e9a4d4465c4611a26e000205ccbbb04362d941738001193a1d3405c83dd072a3f8418295eb236655345fe40b984362d941738cbb0cbe02e415dd3cb17f902e665d865f0dce086c5b282e704aa1d3436b8305287632e431e914110de221c1a987ad2c51000664e80b91e02574495d92c706a60d545fe86d7066a207c0f792e5073218c4317862b0c4a086c5b28bbb05ce0954a078af30e9a0004308824705ee082408293f5197218f413c87a90f5e0aec26e8c8c800300049899252a58f3c0464e821b16ca02e4ae88bbb05ce075496393872bd23d2a963cf012b0d4aee7809374a2870d547aa4f019e022ff41aa836d01720754579874d04362d941d78d2b1eae0f6c1c28bbb05ce3d2433286430c224aea780c0b903aa2bcc64e874d04362d94182839f26ae297c65c8bbb05ce450c7838f011a3a0e1433290fb14be327410d8b6518da571c0528dd2a287086c5b2874d05ce095431e934921960634b0187e281730754579874d04362d9465d92c701722ff41cf8a5f19721d149a8946d1a7e2eec1c28669228643ec63696c9014a37a205cd2c704360c441d7821b16ca0c441b68355258e07543a6864314be3d5c69583e7070a19a48c690fb08fe31b405c80a51bb54b1e64e92c726eb0c145fe836d06aa561a9a8c65f21965ef43ee869f2855450e3208643195e1d148a152bba1f6297c10d86332c9a086c5b2863321f611e46368c8d014a4dd264ecc9d070e297c0c0821b16ca49b4636959d014a07546ee5275a5764c5a64ecc9d197606043a681d51ece51b465c839f17fa0db49a84c9d83022bcc3a6866525c63274603813703aa3b0a8e1c6d706760cdc12492e8a2b3104c28d4cc984ea334a3a6c3bf19760ef489b8af28b1b19643a644c98d421c5220cc47d0801086e8e18cb90742086c6648caf077e4fd465d421b843616341aa8bfc8437470c65c83a10b1a086c1b690068437470c65c83a10436193c636421b8b1a12041b68cc9195e470c65c83a121c619342c68bfd04be561c1ee83d919762eeca9e91590cbe198c301881f2796086c93a95ef2e360b9420c8413086a1324bce546d8e161ca495ac7451efd470ea658af3199232bc2d3858d17fa45bc64691c31976199410d847f06da07541aa92b5077a3d5c1ed8bbaa56b0aac06180e31c75470e6648caf0b4e45bc6468a5f29962bcc2c68bfd256a221c44188470e964c54636956b21fa198c5dd8cb328da470a98ac56f0c764c52a9ecbbb19660854be18fc0a997297c2c68bfd0d921c2c17d913719761b9c0c0836d0e8a0d541df901d1e3a0f64a9e8bbb110a4dcc3df94caa26f26844cf977a999326844cf8cc9074244dc3a297992ef62bcabccccc9074232e4918887d0ea216345fe9555877a431aa9ec3d92f5944de66483a1197218dc2c68bfd0d9626844cf953d15e65dec65d836d0dce0d541df929f1b02197489b553d99722ff41de935f246151363a890c6a6f3425433883870e7d450e65c8cbb078a48c47bf8871070e421495a9095191933268a18cbb26f22bcc1e28cc92f321d141f39036a26f45bc6464cc9a28644dc2d7858d17fa0db41aa944d0ca20bb4aaa833d19914de68a185af0b1a2ff41b68355289a4de45dd83d92a7951363a29012a6f3450c2c68bfd226e1b2c65d858d17fa51340c09378a89b45fc8ac888503de51328a1c5af0b1a2ff41b683552b0e0f74aa6953d177544de89b858d17fa193c3a2836d06aa404a89bc58d17fa097c4d0899f06da0d546b99143226e0e4c1ee958783aa3d528a1c6652285457604680328b1b0e74323858d2b0e26844cf915c8b1b199465d866319661b8c3338c8d0cd22eec96083b12bae05bc0c0858d15e5561e96095d71342267cac356b1873a5ac2be3c6d70082))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec2d386210b5216b435983431a9e088c8748245221e0cd46a28d8b165630146078bd90b625a9a684c64f06aa35ca604c05100a63022663cd1f1a120d0c6904b77a86230224ddc5a90b5a0aac11389bb07c635443278d7506ba2dda4dec35503e2350a4ddd4b10b5216b41558227137635441f381b51a4d26ee66382ab0c9e16a44de8215137605f41f38d75068634bc6888d6582ba4082663c2ab0b52331c4de8215137652c40be83e71a5e3594a4182b119f1331e2d485ad0556089c6a88d4f197f0e1ca584c099a1e0d0c6a74b77998e08545e4464f9b82541c32785a70b56115420e95130b5244ac85295a08f83102c51b464faa0e3704be493850b4e16ac3599395083a544c32787c12e0620149f7832900ea4f6428b47c19b82169c85284030b5232fc5bb86392f32302436581f10f815e662d48dc10b4e16ac20e97c30c9d5c0ebcc8d32aa0f37049c287452e06541aa69c5a70b56534abe6c16922515e6669385d31a79541ebcc8372a4fb11342298d9a9b8349f46e08ff72a0d5f0e663839f08161ffa6e0d3850c42189c126869524fa3704be19532af9316a42d69498a4fb4e1c9f78d2c9b834e1435d86210d66370493e816d06da0dcc12487452f860cec2828726af871c7cbe1527da4fa5f22be5c17d2b4949f69c28d8b270a370493e86b30a32144c194871f075d49f63138621270a093434b82490c5e1acc15185190a2649f4013805eaf931acc1b981650a3126f64de82151261541e3599506af871acc28d832906d935266e08da10b663522a27d44f1a7905f60bc817d22a55ee691a942eaf5b07049294aa1877a2a828a4c62f0d7616b42d5892f12620ecc5ce914907355e660b48d3e865b0cb4876579788ce537a27dc25109f5537e1279018a2231a448884cb18b4e16a4a6f8b7098ef169c2d48cb098e7169c2d48c7718e55e562d385ad271d5e2631685a70c4216aca8984b108395d6e1b193e0ae07189c2d385ab00fa0934bcb841cac9b169c2d482512c995bc6a3a841cac9b11843054bc58c722f2c5e2964d17915b369088912ac9b52dc9459280ac7b334c69482751a4958ee1048327054958e61588d26ac531b743bf4cc999923492b01c68d1b0157461209160ab7b01bc03582f6ab2f357c6a1827519b5561e6a685d31af1559e24e841caa9b16a42d585330871550e31d85690e25361e6c386f91ae554f60ae81d098ef31dc63d55338be6547631086272f29537e5bd85f516ed532e1d883eca8db150c28c5457a43248c2a27d4df1a4950ae317862105460bb417991609987330c0f88b7c8b6b5d6c2da5421a8120b729fac2fd06294ef612291609a0f1adc35d86b3037206d492c4a6f8d761acc19c85a70b5237046a48d811a0e0c4c53753ad8b4e16b4145938f848e08229bbc6b326eb117c28b5365896e0382989c1192a3913ee2329018896715c48a884730c8a12ac25984fb0a0d29be6068c050bea3022534ca7314d217d453752e18c4a18ac34a51db9e2206346f4506fa0de3a428cdc46323b541ce3609372a0df063c6f447b18c7a52da3d5c7ab0f6141ae7bd871f1ecd41969b287149ce7061c014957a929f253c4aa4e71a0de39c425d906a9cdf39bc25f906492bf41cc83684bb1ce5253e4a7932912cd253e4af896322d2253c989895f12c6253c031806920f615cc23c895309fa15fc970495f80aa0144994896726a2150437987ff12be1b04936894f077e466a9a8c06500d21562100c47904014ca603280690ab24c76378911ea363199c02a804f08de46c2989c56b113520fe32e883ea58f19ac3779626a5730104ab3443588b24eb4299802f086947ce37383bf241d47961e19350a26f0604870511f80a201542a04f77877e45ca65dc5f5271d32e635c911e996721f43a89554991b0d74b38909298db16547bb4c3d830256f4a2b4bfd816a02ec323955897770c7ca3b400b80aa002a5b2c2150b1a210c853922295e718c4312970294bf194439349a1814a4ae4420499f879645ca15ec3512b2e0af242ec1bf27a919b623c866d2de12016a7993ee8e9b0ee4a2042b98cb60ae2355c3cd0baf197c3e7436f8cae095c31f836e872f19441d0825f26ee1c9a18cc3b9226d080633884e083af0e5c0eb4001800230f41e581d7a4da000461e820103ae32e45798cbb219e4384646816f0cba2172100cb6517fa075c65c86ab214a190c6368af31976297c3a68805000230f44d0899f04a6184c30b861b04b22eec334932905da582464686cf0ae60804bc482a30422220403b807301fe1a5c2f983192cda32cc246d17322aa175a18cd43523e64ef2100c5730d9e19a4994847f08fa0bb4100833d2e620b7418c979d24a20704870431984965084105851b0a2600b40b38132840315cc32188130d9e07ec100803306321a5c8f2851b025a4414870431983de0bf4271868b2942100c300848d031a063c1bd87d30fb21efc44583190d3e45025b2c6ab03ae358c65c46ab98da2bcc65d8001187a2d9412b863f0d5632340eb90cf1971426630196cc9e03115c21c4af383ae32e44f2c7432565075e0008c3d0602075c5b2863d04ae297c9368c6d0ade1c4c43890d71e011ebe352870e8b1b1ba42c641d783ae297c0008c3d13ca1ebc636856f0e2621c486b909917764b1cb1b8af2a58f096ca8683df0dde5cc4874864723a6) (ReplayFast.packedGroup 6 0x4eec0924b3d9a12354c537ca6f1a612c6621f927d088e2a86aa68d9694df0cfc6c783431a2629a608094ee937b1aec35993ad066e495a4ddc68d1b41251e07483e91a6233ec48acc091b1d0e6e1d481d103760e6a3f3c08b0165193e04f864f0fce06d469848e9a4b6365a3f3c1071a46042c0878d051a2600fc02892548c9f363c2d8c6b70c4e1d041df80d2872716a42d682ab056e089c6a9427b8fce45ca069c0d304f62ddc684951c84f709ec1d886270c5e24541c98aa105c6251c2d8864f0d760ef431c88e915620e6c1aa93131a1a0d1c6a649478c4e18bc027805305c50e4e13d83930b62034c32783b317b20d541d48d728727245413d83b1229216c4069862f0d760e4c5e09211075d24561dd827a8b6309ec1dd85b104f60ec48a48aa08b6309ec1d886270c5e16a42d890e905b60bb4bca45b18c9e1aec13d83b10c4e18bc35983390b624b041d9896705da0b7c63994b08b63193c35d86b306720cd4069827b0762189c31785b100a6342416f8c7307360eaa2d8c64f0d761acc19c833501a609ec1d886270c5e0b6c171804f0b6118e61de83b31585034e069827b0c720cfc1f48d5d1a1235ba31cc0d30c9e3602069d0a504f60ec432786bb0b4e16a431c8947122a5f1c1cf87ff188a2cf41de83bb15862e744dd89bd275a034a4dec62f0b5226f4684868d280e35fcac3912b299926f6313862f1a220b7a4ddc639214a251c48a839f06ba313a48ad0a5122a09ec1dd8a68922b18e413d864f0d7624546648bd91782407a48ac5ad214a169c1068639137618bc35d827b07620e6c32783bd14de26f448a8a8d122605f2537c5a713622f0457f49bb8c9e169c62289bd1679251e13d83b10c9e18bc35d85a70b5a0e4c6228b3d07762e744a3820d137a2f624a3c6270c5e1aec35996c5066a5e5416d4639876609ea2d8cc7324120eaa283d4af296109ee13d8947137618e213dc5b104f626ec58c85069377251c2838d090b624eb44dd864f196236045378d5d06ba00fc1a18b8b179132c64a385071a1216c49d689bb0c9e1aec35994df00e236046ae835d2b820d0c5e483391717346c5e09430928f141c2d882e504f626ec32785a7197e2e2c6608d7507d60f643ef874b0c9e4eb46a185a70d1a0bb46bf8cb11a1e251c8568cc29a1f4eb432786bb0d660ce409890211a5533062d3827b0a0e0b941ae83ef0fbe1d2c6659231198134262d485ad0482088a5e0cd0f00a6189c31783d923ba343a5c5c2e517822f2c5c59456997f26ec65f8b9d08162f2265fc5b10a0e09ec58cc2ed0755141e35b86270c5e1aec35985071a122c6465f83e51a3e5eb416e4d1f8b5216b41118b7700ea01e40ed8d3c997f16c42838d09197e2c62688d4092b2d343e35d97ca9a1309eca994cc9af8e2522663c0f50bbd034e317862724961aec2d485ad0b5643a419782dd05b60f9406981c303824e2a639c03f0b5a16ac049811500652f161c383a89633189c31782db16ee364a283c9bb0a0e09ec58c8b8b86ba2f2258ccb190b4e2f042d48bc494d32c642d38bc10c9e16b410689bd1715141e28389bb0b5216b411385b10c9e09bc1ce8b8b06aa35d46af8d4d07ce0e1c1168d2114d2343469581bb19ee03a4a8591f105d529a60dc8d2a8a0f26ec13d8bcb0b4e2f0431b86c70d6e1aec3598b9d06024a640b7925284f729a42d88507073e42944dd86270b4e18842d485ad04f61c7c1ae8bc91982313c5bd8a7303ae529c1728d090d2e331c11190e900ea01e40ed8d391a7a3324a27856b093a31ca663c64f0c4e18bc16d82dd07ca50240e081c30376334c663818d1a71342617286270c5e169c2d6821b16ee0b6c16e83e5281206ec664427b94d216c428389bb04f518e61f18d9484f70e7c85286270c5e0d745e48c4f16f629cc12b92130faa1eb46878b7704f60b6c68482dc84f7169c66086390c5a1884172868f29be09ecaf68461013e12bc63d4d0f8b4e330431386210d2a1a4c9d691111a9129a62d88507073e193c31385a70c4235d46888a691a1e35fc34a8693275a4444a668c4508163302687cd1114d20e7c5bb83e30c9e189c316862f1a1233dc16e868f29be35ec22d84db1af212ec6158c778816325a534c39f07c60f94852864f0c4e18bc2d385ad0e3e29a46bf821b16ee1a346874a698c9e35f435d97c70d6e18b42d385a90d6629a463b856b1a5631cca4481bb03b606d40dc924100ca04c4a3a92589a230e7c8528c05967a102c5bd4507a14a169cae089470a0e2dc43658c050be62decb31944a9a1334fc604c1bb03a93016852864f196235fa283c5a7214a193c2d6820d2b82350c4dd8947180a35d42d889bd1a12141c17282cb19ee30241ec94391889141e32790a50c4e18b431095970d2a1a5c07f871f0a0e158a684c5a70b5a4294106864f0c4e18bc5bb8d091a1f5084acb4d098c9e580a604c64f0b4e0f9457f83871a4206546958d651a1930165e081f11631251e4a38c0c96ef16a42d68b2b848a088a2d8c64f1ae6360c2d88b2b0d66429432786270c5e1aec1f283e32b820cd4b6297952f2234b2595c64f1ae62cacae045b18c9e35cc2d883550c9e2cac35d862f073235cc60486270c5a18844a491c496571aec31783991ae630242d486b32f8e0cd419b817d21d22dda2d8c5b11a1e0f940dc8d2c8b6334243278d730c5e)) (q (ReplayFast.packedGroup 6 0x16a42d5816303aa076c0c9807701ea52cc67d84dd1a4612f421b80bf1b2e1504689852b18fd00366cc8d9d001234142ca800c817f36646ce80091a0a00fc313862d00a24c4c0d88cfb09ba12f456b400d8a0a366a004cd3103ee359c05f8d770416002466f80fb03ee359c05f8d7702aa16a42d681d5032606d40dc81bb1a46344c67d8d9d0216311409c878703b61dc403c82232a16354a004c00d001206246918d31072606d40ea4393817e07dc6b38d7704170fa46c741f7817e2cf46bb400d817e35dc0908239046a359c4de8d468013002405f8d7702aa003468981090416337c1c981250b6207da1c9c0bf1aee169c2d683110626351c6c282970419082e0068d13021200246cc80bf1aee05542d380ef03ee049418883131a8e0cf41a18d5283ef012405f8d7702aa00dc3be91ad2a120d0c5bb8d52801b00246cc80bf1aee055401b805103ee082c3be85bf072633ec02387550f2e00346a3831329f604946918107002607cc2fb8cdf04ea2cf46b345f78b5a16ac01e915c801b00246cc85bf006e07dc05f8d7702aa0e4c67d80470eaa1d8c105877d00a2048431385a70c4216b42d58041137a17dc1888125020e003408580331a46023466f80a704de086c34b45f7817e04844de8d67008e35dc0aa80370b4e16b419e820d1aa609bc90a4393801236642df820b0efa07dc02880bf1aee055401b85a70b5a17dc6b3864f1a8e01049898d2302160494188833d29ae08346c28d531b3e09bc14b8b8b19be1d8c1c9464f84161df42fb8d67001236642df81f700a202fc6bb8155006e0c4ca7d81251a46001c00993130eaa00f43cb8cdf04ea07ca2fbc051017e35dc0aa8121137a351c18994fb024a348c08387e7262516fe05f8d7701ca03c407580ef1ace33ec66f8d3114de022c0db8d53058e036a105c0090b62082a19bc241058e4582105c037001236640fb80bf1aee05548d6804b1aa602fc6bb85a704160cf46a38313112d082e09086bb0b521acc874833883ef10fc22784431542366a004c0bf1aee055409080370d761acc65883371a46042c0048311067204944de877d1ace07dc67d804701d246b4698810303b605ac0ae88e883ef02fc09086bb0d66002419c89bd1ace35dc1f489151a61002669880bf1aee2cf43278d47066e348c08580bf1aee055410581250efa1d9c6b3800919be09d41c940098206189c00493ab0b7e43b2004cd670c9e351c19b8d23021602fc6bb8155041604943be879b0ef232c42d4826f03ee4e049b58d530012287c2fb8b771b3d17de05f8d7702aa00dc2fb89470ea9193e19b8d23021602fc6bb8155041604943be87670242169c2d689bd041a359c137839319be0a5c6c24393810603b4053420b866e348c05f8d771962055409080370d6e1aec2d385a90b5a16ac35983131a8e361402089bd0416535c91c820d067a0a5c6b3807d1b3e09bc6a98cdf01da012ca8a87650eb24f3c58c8d9729c2496219bc0bf1aee169c2d68d3102060cdc18883131a8e082c03c81da866f02fc09086bb0d660cdc19c8cbf1aee2cf46a38cdf0c5e18846b382a304ea279a19bcd31197e337c66080bf1aee32c40aa80370b4e16a42d6833729ae083419e8d9f04de354c9d7804b0eaa287c2fb8a1c866f34c465f8cdf198202fc6bb8155198633ec19b81b51b1e0e4c3274337817e1aec09086b3066e26f46988d771992344c1a08c089993040ca9e4cc3817e1aec09086b3066e26f40208d311aee055402781b3262636746898c4527420694604cc091b1d330605f8d7701da039c6b38cfb14de06cc6a982c7290532fe09086b31fca146a658c23d0472367c3478d6698130e1c02086270c5e16a48748d530686344c028931305ba0f8205fc0bf1a612a5615183a4817f02fc08193ee8fcf01b40de81428f470b2caa440bf817e34c2213c71f075502fe9f787a31ace5f246a984271b1e0abc313862f05b602fc2d8876300d6018c07d80f519be33ec3f38081014e062469194bd19f63664313862d1b3a13740d384bd1529109e090842700d6018c07d80f51a0e0752213c1692f92354c3d18d67045a16c40258427006e581c0e88d23037206ec6898cfb029e4c1ca8549bb82d2581a3f3c5a70b5a09bc13a91af1a8d16c66cc80f101d603bc6b38cfb19be1f9c6c24427887e32c205fd7c90f0600dc6a9804b0b62344c0a789bb19821d5405f8cbf1b3102fe2138d530b62344c0a789bb006e012c3c18cc10eaa03940848c09055603943c187f708c6115c2328d9b1b2e367ca7b85270ba6064c05f842926ca33ea213cd530b62344c0a789bb006e012c3c18cc10eaa039465f84271b3132fe0788d670f475f3469844278f0616c46608d131aa61e8c3fb8c0908c6115c2328d9b1b2e367c293940d0ba600542134c098b62344c3c181090d6e1aec2d486b3197e366ca6e925b1b2e53dc0c98c08997f16c46898783197e05b442a819303a634c2660cd130b5216ac21f8cb109f6367c2238d97086e10e4267851d1b3a33ec0d1885491d310fc35b86bb0b521acc6cd844529ba23a2658c5a70b5232c265fcc451b3916c665f85b11b1e057ca768d30997f057c03a83729963557ca8445b1876216c24ddc22d0462359c4dd8d9e988b14742d485ab0a4a14ac6cd8bd51b2d30268758d309717012c11887548c9f33ec0c9864f25ba) (q (ReplayFast.packedGroup 6 0x24064816b1fd21d823b9c4cf22551d8628085091992010c31686210ec212c2066c0cd00651d8607d816b0b5a16ac680804f011600cc0e980cd8d7606dc0d9811e8193002406486b30ec2118406640c9819200243598761a9a6082c28b45d381920336313862129be1a62064c6270c421a4a02bc00900ae032400480cd0b5212dc89587e68b6b1adc35d86b300c603ec92c44db8f3a284a214c89b0f3a22ba066c0090416534c08180cb8d66490428b40c98b5212dc8958d33097e34ea02bc9470012015c0648d331962169c2d58d3308aa107424086b329a62cf46698d3b274a068c0c98d0b2a9a50c428b40c98012169c2d580c908ba534c0818b3d083a12040658ce119c64e92065c5a70b56117420e85a909e644aa064c0bd0012189c31685a918e602f4313862d0b4e136c523862d0c4e02f426d85a70b5600240648461083a032c06685711889033600484610b4e22842d5841d0be618b4160880d29125e242b385b4819702f4313862f049e09146b48d5505ba0ac450140c9817a189c3168c8109b636ac2d385a90191015e4a380bd0012189c31685a70b52107c2e984290196015c26d8daf0193292452385f51495015e2d385ab0d661174a698103083a120402b93a503260324b2b85168193058c02b85a70b56117420e8481274a064c8f34057967a011c05e8ce9088e015c66c80e904760324066813d82ba040c44b40cd967a333c0668ccd029e5e12066cb3d199e107c313862d0a123394a6e852709c2290a064c0e908ba2cf40218cd10192333c0ca95510ede1dec3c288e881933344044823b01d2111c0818047017a01443c5815d24aa041c0898ccd2a36055466d91070492335c66a82b103ba0324a0687a10ee5015e59e845d017a010c3b08cd1011204f40668057018e1dbc3bd878511d2333c02892551096044c66d81551999033659e8103019a0aacae88cd7056e3374a778cd1027a02246678ce70a564e723b0cb3d083e1adc313862d1a0a06c4667854109c2339c2958a42819b2cf405e804319a204f404480cd0ede1dec3c288e9199e014492a81070226049c666413d833a339a065c41f0196039c0748cc1167a1a3c66c40cb8b4e16ac230841d0902107c3b087650ede04f466094d302062cf43478cd919be032c671c1931985337e15582b1277a335a660c5a70b56118420e80bd0c4e18b466047618b4e16ac230841d0902107c05e86270c5a1d840c993a519be330626d8ce3094a3114450880d049e09146608d6b0562355a66fcb3d0d1633aa474c409021e3334a7b8cde8ec3107c05e876111d233ec0408cc11a0b534c0818cc299f702f420f88e90ec2169c2d58461083a12042d480c90eda1d8c0548cc10206076403c860a99bf14246724cc3988a074a660c5a70b56118420e86270c5a18bc26d8ce3094a22846228a0319822032474c46129bd1d8623082ab277a1d846ab82b129be35aa3b0c2ab277a2cf43478761006a335c1588cd88ec323a408182ab277a011c6a58b191a9a08e43b096571ab12c6608190ea91d3040c02382b10d1e23a48758d5e91d308bc3b096571ad91d8622291168853169c2d58d3508ba534c59e841d19a6120401a808101ce02a49d287650ec2064c2f380c9055610a49de8d2705621a3c69444298ef61fa40238d3d088e23a469b85091a06102468584291a56055411e875888535f2469e8447083e5c0c214851d28bd23a622380470d66150c88d85171a5654046928237252650c468545d3883e251c05e86270c5a138c26d88e90ba6002469c841f0b4e16ac5238b190be61184a8985b58b6a293258cc5a91492189c31097031a121a5a2e9c0090ba652b43168b190ac9174e004894711d218b420f8627017a138c26d94b10ba6140435b853916ee330a2e9c62d0c4212c466485d31b7133262d385ab0d664dd420e4cc39812290a660c24505b932fe31b86c722ed32c605e8c80990701940ed4c818c4e18b42d48c7389ba44aa622c0430b4e16ac03d807900ca01cc0b58c450839251e4a394b0988b5cdc35984150a2e058cab18132967b169c2d5845d2acd251e4a38b3d188a00243168b190ab93116004862d0b4e18842d586b3188a4ddc20e85171fb612c2622c0bd0012189c31685a929a613748958c450fcf1f9c6d684bb1b51311600485010b5244ac35b853916ee30242d38c81190631fc62285f51909311600485010d6e16a489585390b4e3204a6985670b5631142309513190e16d636385b4988b36f46d785951b6916d631b85b49813346460485230a4a3452604cda50a56345a5bbc15d26952cf64a380bd00121adc313862d0b5234ec6818aa109ba34d489584bd1a6652b42808d3729f214e42918c7e9633169c2d5808d094a4bdcacd4aa18b4e16ac22e94d3083a34e424e818f19a529be07d81d2943b169c2d586b308c25bc24a3c009122b143ca5645d38c5a143c05e86270b52137489587e70a121adc2d4912b0a72045402185a70c4216b42d58db11b4e148c641897f22a656e420e807d08c236ec2e982231ab523a63169138912f06c40e947e7897a12fc6d1464fa746029a2fbd47302e916fe0b385b188c615621c9c7ff18661084613400d89424eaa004c62d0aba0024682800d1a62082e0b18fe883ef013c63940bf8b5216ac780400d9a6200346cc8d9d0012341435b86270c5a) (ReplayFast.packedGroup 6 0x1e7c3f387f300da01bc1ba857307523d523f9c35d06aa25023f3c1930f3e006c00c81870abd1e8e01f80430dae146a3d0c6b10a351e7e036803f008601c4992877f8d621bc43b9c5590a311d9678393671d851d862be94608ebb3a34b198f0c8eaf15e483346f78de214f20fac22b03e917b64c38359126d16d64a28359137d154e04080e70c9e4b7227dc1f1014a37aa258d28b0e05101e029804f0c6218a417140ab81da09d491f879f0f321fcc3b28407002202aa22ac4552ea110560bc830d2b490e6e07c8457099e54a421b4337806a011ca734245878a0edc5ce41f78a161af20eeca330da628bc0fb824503ba28da160c283257d091651986cf146a1afc3698a2f0c6e1c3c43b87fd289628cc12286cf146a1b5c50983630da628bc35f86370e1e21dc3fe92810ffe1f2433286b10be61bdc2f6821126c60ec490742458d9e28d451986d3145e1afc31b820dacce1c3a0fbc6cf1469077636b8a130db60d8c35f86b10efe48c43ff88770f921ff437e85f3240a08448f9412d85220eba095c525021e0664a7441258012100ca8240cd87ee108a057c229047608f411b80af1abd032e22391ac815f18bc2d386210b5a3504b1d94be815b03dc3d14057889e13b48ef854e80130024a56400f8f3a28aa004c00f00ae02b400486b70c4e169c2d593e72a261d140ea81bb0e81015e0048057001e02bc06594d30a02245402185a70b561acc9f3841d28ea033467c812502ba05a4677834119ed0496313862103b6040434b40cb922a032c2d385ab00ee1f9a057c00f0012169c2d58461083a02bc28787612a1d032608794e8815f002402b80ad001e02bc064868d2c9a33dc02186270c5e28740668cf905be4ef419f8cf4819b07540dc81b51a0e16d464140c988c259342d585a7083a16a4284850127be33b43b08cfd0c1614741228cc3019206e40da8cef19e24ed467f40c999ea33dc19f8cf8815f02b400484610b4e16ac20e800f008618b431080f5015e0324092850102d612c406681d8824b0024056800f015e032423085a70b56107435985710a2d032607a804f08c21a342d385ab083a010c316862f0d7618842d6816303ee143c16084b12812092c04590a5054200cc097839a815f1a2c056400f815a015c00486b319e6003c057868d2c9a0324a6984fb0a2d032600480ad00ae33cc057800f08c240646958d29047234d40788d0302aa00dc2d585a708c2107402780430c5a18842d682450496349c69294b90096032469b85010962022c019810702521df48d6910d0686553468540c9809634a40788d03006e150c2278a1d112e478a057c5a70b56003c230841d009e010c31686210b5a143c05784b101e6022c0198113025a342c1608251048a34ac1a18d26815f1a2c007c0c90d22117407c8b3d29a602bc69286b32c7a049468185171542003a092d4d30c5a07dc2b140c9819204942848d371a6a34f42878d390b2e04ac69586f903ad04ae092804f0b5616b40218d35025603bc669808b0066044c68585091a6e143c69c8597066e03dc35b85a9049a447422a8d332e0614fc2938c9a825702bc19b8d2701ee04940fb804f008616b42d5812b19a6022c01981131a160d0ca7f8d2a8257349c02585091a6e34f469a84511a4a08dc01c820d235a20740958d2b0a1e154c2cb8d38825734f42288d25046e349c0258039041a1d5c3d0809f03ba18bc126911d08aa34ccb81940d02560aac7fb948d05ed08362848d3702b234ac126911d08aa5c0c20a812b9a3a16a42878d39090e063451e41259a7a34d42288d03024a334c07780c9025605540ab8d2b232234da095c0af1a4a0cdc693804b1a7a08dc01c80430eaa1de409593a91a3904ae19b8d2701ee013c9898d0b068e1e8c69741259a06189c310812502aa055c6958d3723221a5a092c04f0b5616b4021808b0066041c0798d031a6a34f40578d25046e1acc09580f11a520cdc69381dd041a0aac1658773262634744748837024a1ddc3be875d0f3650340f98d3304de1154aa6947526d120de1888837297123a60c5959b1a711dce69783371a4e0d1c685420d866e349c02785ab0b5a010c045803301e61aec9fd80db041a342c08f9549068e34ba106c6270c5a16a40a09620825755b469e80af1a4a08dc01c8d3508a204ac3aa8779009e16ac2d68043011600cc0838d03094a536c09494b923220322095c5a70b561acc02680491a66342c22a954d2de102be69e80af01924eb469640c98c4e188434b40af809e010c2d385ab08ba534c07c841d015e0924a5f807f02da5cda057c5a90ee634cc2238b3d19a600d42d385ad1a5602bc1379795041a446469483111a4e03b4696832f1a062a840aa812b0ef22e2a057cd2b047a16a43b98d33088e01342d385ab08ba10742408b3d19a602bc2848d03137a2a840aa8d2901da43ca057c5a70b56117420e94d30d66145c0fb9150815b015c0648d3e801f142468185a70b5610742408cd3008623a43be87670f3602bc05680ed001e34a49b591911a5523a6681804f0c5e18842d484091fd6342c695954d02c25324883970313e913ee59e845d0d1e225c6698d2901da169c2d5841d0902142427d8d031a562a840aa80af0eca1dec095831129ae52e244bc5a70b5a09bc10d963c8fcf10743b0c62d0c42521a066c5ad0b56013c04580cc8193)))) (q (q (ReplayFast.packedGroup 6 0x1dce7f092308baf0c14be383530002175c49186ab877e5e4a2ebc3052f8e0d4c1b885d7120622a443780a50d3e590a2ebc3c30cbe0c14be3835306e218ec3638cbf28ae4a7c17386e5121251dc47c43d7807e01041eb86d70bae0e7486245d787ae010c96d83710c7600042eb891912ae197c1e186c727f1175e02192db06e218ec000921d09663c6c49143d78bae0f5c32f83bf06e218ec9fc45d78d8e1b242db43d7877e0dc431d8001122e1b2445a8923246245dc4388925210a435c2d483d72282197448f8e9f22de24621ebc0010db6249a1b8c00107ae175c1b8879f123a24d447983c3116a25bc31b8001123a197c01e80412a62253412f82a305ca4f2a2ebc3d700020104021837127fe175c48e896f11e60f0c36386372ad20e749cb894c8baf1b5c021803f0ae2146a259c2590bad0f5e1eb88b504de000435583052f8e0d4c259891d12de0b9c1e194568d5709bc35584b312991aae31e82570d561dca3bfc3cd0f9d1dce000803d0086247490e966b0f9e197448f45ed9246246436396ae8967010c25943d787ae49b449a43d78d9242b4438908500021e7c4ba891d12d61b6c43f83d711822534462909712d116de45a893c8b6b190402080432a4113ee10a91f286e3191432388f2855315ac2cd40018f3e0dc44b5800111920aa43ce894d104224d44ac897909f615b444e44fb85f60d64361967b242223ca1b8c959119200042db85f50be617b41b884fb055220843ce87fe89f71b5c036803f008601c499f877286e316dc2f988c9000217d42f688a500da01ac01e8041008601bc0388371242213ec477893f267e22542ac8939014a151c70985b31bdd13ee00088a5119216dc15486db260621dc3df85f50be61b0c27d933f121207c41ac82fb062913ee98188770ffa1b0c27d908b11f113ee1ac85690d860becb3d4371919201b401e804100de2514908890f11620dc42da84fa8bdb232400085b7114a1e7c035807109fa1dfc90885ec8eff000445282a90dae1dfc2b388ad260621c484288c110421e744a848ad807e010c4c5857f28da23a22f6c2a900da010403788df0bda243c4c581f109ca0dc42da8fae8bdb0aa4981887910ee21c48fe87bf210a230445690a10bda0beca5d48df926e251432ac8c122624c0a2dbc8a50552000436d88c92422237c32a88c111ea25644c5856911ca16dc36b81f1126d208618291948cab01b401f804300e2256485985671042195436b85190ab219b633690948cab256485985671042229446480010d8623f448789450b6a195247ec2a90db64c0c47288770a061ff4a2c91470dfa0d6449c48219192000415486db114a237c361893b11fa20848b9493b85521b5c4729383136d208647e96d72606243c2da8821128923f64db8909127e07c42db48df930e256446f890e914b232400086c305521b6c01f804312b2268c4c090b30ace499443b87fd114a1bec2a185190dae548c49d48a5919200044c088a500da00fc01e8041008601bc03889850ab2484428c88fd0dae029449d837103e20d646f5498192b2268c4c089bd11061d2c4c649bd855219744d3c6db26792636bdb88a4930f1b0c01f8043110a220c3fe874b0df64b142a185670a2926162f985f5267e26724bdc6cf0a3123a684d90b9107d237e443888523fa1ff4361803f00864cec37d85430a321b5c3678944915b484447a40018f3e25d41548001115a13944c384e3119225644df8569258a21c4842960f28a6237a456c2a90e5225643a2879f2422242c4ba803d008222b44748df0915b0aa43cf88c900022564908890b137e25d42b492c510f61d3c2d7806d007e00f4021806f00e207c44a086d712f616cc28c91ff115a15642c1857f014a237c4c38e25255a10cc305497b807a010c70a88e9814a22b2464c8c9116a26b2464c8c9116a2662464c8b51191239636d803f00861b0498188770ffa51b437d48d390ee1ff4a2548c98f3e25bc036806b007a484448188c9135e1b3c3bf88a903b602946f4871f1bb92326154930310e221f4842875111920b94466c3bf06ba0faa464c2a911822614464858311ae1e74899895691930aa43ce91c112ae44cc46b48c18afe20fa45ec57f0cba51ba3cfc03d008659ac035803d008601c42b884732a4a12b23bfc03f0086146a154c2a90cd2034c3bf879f12f522d602080430da6173632085cc8f3f15c457990fa8eff0aa44ac89c705525b344e189a7260621ec3c88879100615a43bf898d236a22d23bfd09502de41fc45a42a98f3e0aa43bf965f11be00fc02188c10a2a159c3cf82a90efe597c46985190d7e1b5c36986cf117a235c47286370e2a21dc3fe88c9211e2332464d65f00da006c94148c185521dfcb2f879f00da01c42a18559273e2304bbf94a911c91dfe036803f008601c43bf48b98a8e1b7c37f488d875655a2154c95911d21e7c01f8043137a145415485190ace15c446488d30d7e2234462926510f2200c8da9211117126f603680710a861564b28961b11be0f6cbbf88c092b300fc02186cf0ae6146a474c79f00da01c447296510ab20aa601f80430552543240ec56912b11f9e7458de303123c2a3cfc19300da01ac0e887e7103a1e7c4744947833a065476549159c8e066471548e9aad248441d547e78ae61f9a44bc3b71ecd20de18083bd0d824cbc3ef97c0903b) (q (ReplayFast.packedGroup 6 0x1b84b9949038d9259ea472c6c927e918e61df863887ff18a41ff44f588de13d22dac6cd11c911ee07c85b4819b1104066404388f6010a396c7430e5923f607392dc91f31b5c97243358dae0cd219dc6d7067523d60d9948291e71b5c9d948f18dd6473a477c6d72b2123b6379922691d31c14b1646078d92181a472d69d269d237e362933891af58647a748d3877e56223d3c2310f4d23260008467049e47a2462c1b1286122d60d1814f021214ac00894f4807f165401f48b19efe3e840d38e4a915b1d2c85382fd284a184c1bc48a59fc2499244ec6e5298522360009679237521fe379962690431e744a947f38ade49923f8c7f103b3019403181d88fe301540278f911c8e12ec7c345978b2e3e423d1c2ed28111b464289235049e13cc333846f09ae1b4422d90188ea70464a2d928c86731b5c19c4615a9e60762302cab9156615a456045cb8c0a44d22e4d25101c2037427e80950cd21fc22dbc0012af100463b887f9018e004421145b5899e03722d7c30528ed10ce00086750de610cc2f8976b043a45f40a0854089df00dc01a8dc686e31ff43e486e106b2548c1a485f32be508861108cbd0ad629d2110c5690ade298a06dc0010d6a5d542ae83070616188c1d28726813b0bec1ac879e80e33dfc1f48f6480df03e49e1406d80021ae488f9705006501ae0a981388087099c06b809c808338ec79c82b11e9100fe0ab85250346153c8fb8854803b095c3a992228033488c84890928003000400c84ef00320004493803f0d8e000400c806f003a087c0208919113a5df4430944a80330eec03680410086006403588f125b6255c01f895d06ba5e4a036c03f00320ed403686c1232a0be4bb287d910fa1c442b387a280db01b4021801925b626b4aa5803e80db010400c8959111901ae1dd88b505ce00fc020806b12ae515c1ae895c80d722d412a82e7007e18f403594b7246226b2035c01910e221f486b875106f20fac17c83532f8d01064108018807f0064410895912c20004495825906e2271c45a89af239226fc3e9835d0d86231201ec3ef0fbe429c8e4401f87ba30f200dc7ff0be657ea00cc0191282256400c89450d82006c469801912b2251491885b6803700644a080190be6006c49e83711292000400e806f0bea21fc49f401992b20dc4000806d00d601bc0388375003224bc4e389c306c600f42f9801b13662294918891310e2191c86b953912ca007c17283bb28ad00f61b889c3007a22d44d8403d92b20dc44e386c911a648c200fc03d008248ba00dc0410086172a00cc0410086006c2e5806f00da0dd42e48019003622c44da801d000208844938fc31359006e037806d06ea172400c85f3003e26b43f9801a803f000449385b5113226d200dc0010032249c01e804100de01c42d788a50c16242c323923110e2435ca9c895d04be0a8c34692b0803301bc0388363003216bc918887d0ea2006c305961507d9006e1b18019246221dc3fe928110e2435c036806b00360764901401b86c61994000806d00e222c44ce89252a72185476885591326533c2a38f5c80330104021803f0b9600fc1b18665000201b400e801f00de01c44cc8019116208844d586dd003610e42ac89910a8e3f14813401b8002248c7688957076a5bea00cc00100da01ac00d801901b6076446b81432bc100fe036806b00de01c401f88b5133500fe000803f09df22d4491403f8d9217cc036807109de156445a803f0086264428a91471153159c9c444ef8d920d8c2f9866509de3b4445a89572a724b54a9144ef800201b4035803d0032010c06d81d9115216d446b83c11eb23d946ed97bd1c761a2c06184ef1eb522a60378071116a182a2e4c95900020104021892b115226bc32085b50b9226dc2f98898915325644df83630d8a01bc0368375000224ac452890f115222b44b095390fa623163fe8959250226dcb0088b18dde000400e806f043e4812456c959000224ac452890f0c8e00f4020804304be0a8c456868d299e3d8a456c959000224ac00e806f043e3f0c95889b69153191c4ac8001125601b401e80411152258412f82a322523cca454c2fd2a72539418a48a58002010413782e703e256f47d3489d86e2000449785f30bea57ec4924893876646ca43fc21f2bf51f3e390865107490ae612c82b88f3f1b2c993477f8e3e3d7a3b9c2150b191cb632186650d2917b60c48f1689670bf49c8437189660dc41e186e70baf5a84445875121950dc625983710bae17b432195690e5a1dccafa951705ca097c4ae89330db60f0c1b191d92d411dce2eb8371096617b4ab4803f008623bc48586db2d4222143fe908d0a8625ea396c5d7096655a439688ef12160bf436d93908e5b175cafa95690e5a1e744a0472d85ca12cc2eb95690fe64f822f6c90f137e57d432382e52a2e55a412f89452eb625822ebc37112b2243c4df864709660dc401e80410db6175c4b0825f073a0a8c4a283c32d420b941b191d88baf1b6c259865f06e20f3412c93910e5a0be417e89452f8e0d4c1f644b380020dc44ac892a87af0f342594371916a175c1eb8371000217b448b88ed124607c400088ed0e1600f40208893075e37b22f6c3d70bda1dcc48145ed8bae1dcc2db8fe12159175e1eb8001116a175c3bf85ed11d91dfe1eb8371116a175c31d865f0ee6240c4ab82550efd) (ReplayFast.packedGroup 6 0x588c4e84cc384c224da4a6c89b0ace2532660c2ab07c10af610a858708420af2640c6b92d712736b288a37113615fc514896592ca4252296c3050766320435c83bb077e1abca868a368793196429643c787920f1c4e64c8187660c141de89d0883310640194c45863e44025b8cf9d03163a423d7c2570c7a1ebc1bc4b6f947a23022dbc169020616da5b6c25b0b4e19343194b6b8dae5aea5b0c25728091f2e2aa851886a31d0c99942bd818619841a882bd0f96186cbcd4001809e00025abc44f01912d46140829305991da6049809905bd118607f845d2b05109622083f7097653c421287eb0ed10b260f082c900a611842e19119051e11c4a1a489d85fa1b2444e4b458dae4b621e7c3cf25cd2cf609b8b54966b390479f82b11e992c9603d8133136929262b98c811025280e524889314052c4e0c48e8695e751fc0e781c901ea01fa542c1eb04da009c18749f39c9a09d46e2484981b252923cac7952cfe31023cac3cb2d151c4e87281ec8b131b9c1a445458b0215f464441ad83562b8457b857915d906ae2c485830afe15ec56a41a985a2494431940db96c22bcc5b788490e2606a4441874b01b645449a68b4481b7036c1d88713035222243ca89f30a8a2cd40c08a8502de06ac05e8af316de1d3c8b284e3109206b45b8926d168a5d1c5a889078cce526a389c7130a8a2cd40d68b71120e160c4ab818115091c4e4248af316de151459a80db035a2dc41c39151168a18ec3898871210a06a42bf856508f22d420d4c0db076206b40d48b7095e7151459a80db28fa2a861c390e0947b22243a79746933f11f423f8032920b0c1c104454983d618ca06dc549164a0d540d68b7101b62d8454285832f522db22a4c549035a2dc41df890528762dba4c3c39f28a124160d689070e1624fc0ea92b48a9306b42a48b70835b2d840d6874324da151459a8907128a2a145b78849168a18ec389887d0ea243345b6484993e615ac59e454596da0d7406d854515091f369ee9358835b06b459a8b6d06ba4ac45b589430f9a2a141ef889316251f361ae8545a98227ca0d6c1ad16a219c48fd873f16ae0f74542909526f204dc6038eea835b46a458981ad003e2a120d6c3bb16da0d749588b6b042a1b74a248b570b1a04dc3e6884883534d545b640db920e06a43678573035a2d5c8b6855d01b62cd431696c70a8a2dc20d4cb6f120a2dc44c385670ae22d145b0863b03521c4c5ab887110f642143a7974716a24254336818116d6267c59a4987920a2dc45b7855d08e62d1455088d322da2cd2482cb6f0e0a007c9368b35168a18ec48290b30aba157c5a8846902de27cc1d5856f1b120eccb0690330faa0f7c58982592c5524165b7926d168a18ec00f8b350ace2db4389887d0ea20d74480c3b307d906b62b986cf035a51145b841ad96c2433c5a8914d11121d3c2b981ad0a93151459a41ada17606b44f9856b168915163ce8b6c835b42ecba38b44835306a4542854511061d2c0d687128a8b15ecbd941ad8dca183431d8987168a453c59a41a98af61b944808905078a1cbc44288831112222c38d874b0e9e1e543a881a916de28f42cd859d0a8a15241f783ed0e261c4407882390c761a8c0d6880e83531b942bd83c50e5e22243a781a925522db20d4c6e50af60f1439788850f9233041e286e503522bcc592839f188a2cd2660c567035205bc658d0831903188c2b14c738dae0e7cb4d4c4582e227ca61ec5831f4125d623e8974978315a44694b8baf56167259ed26d16892bce09b9346954315bc4f94a478d7a144c2018008947b15b44f94179861a05e41ca4a1d8cb65a4a4e3c3590dc21bfa469c3bf0dce0c0446993b710e21c4a4e1d119136e43a24dfc24b04a20ce24ded763199526de30196dc936b5ce428b49b38772450485493588b7b09742de49b184b65d4a4d7c24d04920a7a4d6c10105164ada02dd55900b526ae01a80ed2359268e1df90872f6526763118629092e5564aca40a1821e02824cdc1210a2d266623c90b31fca5d124c9c2470669200622b84cf10011cce32b8732932308fcb0f40d189f2034205bd559016d17862f090e884fb18fc3d68803014a09f24c6c16f2129262e0fe9436930f0ee48a08883214e1d2c38886a5216916e631b85b9258926161ee894290170f4c40549818e86204a41ec64d04be0e74aeb8205216257222dcc83d007200ec36385b8800300048cd497b80022f020bec00102f925e6000920a92eb000495d400b8002002a4b7c0011e2525ae0008e7292d30004baa49658002437a4b0c00126412576000965a92b30004b7e49578002573a4a8c00121b92536000957a92930004b5a494580025dea4a0c0012b7d24fe0009478927b00048ad493b80024b2a49cc0012ab9176600085d88f1700043c5475f80021d7a49bc0011ac11fb600087ec926b00048eb48578002215a499c001297924be00094c8925700048c9492780024712492c00124b1212e000884a924700048be4471800211c248fc00121ed00ce000803280ff000403f491d8002191ca144919973e0b9c5a0480b842a202a48bc2a504c2097c0c349139c1e09d47da490f8cca5902485c001061a0c2c12f9320901716348aa97268f9b1f341a747158c26185cbd8871489db12f42c981a309da202cab9403f889e00fa30ac1690c29175636185d49213))) (q (ReplayFast.packedGroup 6 0x1e744f44db18de254ec0e185409b5f3fd476c83411fbd36b66e7818f1ce90c3e18783e29b57370c0c78e269b530d0c73f407180e23d4a050c08901411d9e07787669adf35bc8764da78c6207b44914da5865e345a167c2cf22150a1e1438fed03d910a621488b69b47347c7b04da1a7365464ab6940908de5c4a69dcd3b2836367e7cd8f0f031a379a6cecf9b1e1e062c7474d6b903e089c18383348947128c6b5499f933e158a0e2d49d03891d763ae8d9d1ba6063c73c4d9d831a062c6e34d9b9e223b340cc8fa09b3303e49464d39a3b63e724b5cd3912d535e60da8f749aef35dc830495f9af23e6a489c9131cde257a6cbc3ab07520a5c19c4d9581d603c472c4d93a74e071a6c7d06f1f3936267cf8e49097e3e224d5c447135536167668fa10346392a6c1c1a921a936061c383e09aff35fc0b691149aff4454944833a9afb007c1d447cf8f9e1b3c1d447cf8f9e0ea2677c1c124f1337e66f8cee9af7578caed818f2bb935e67c284bf1c8935de25f8e6c9aeb3cac75881891c4135ce77d8fd50686408a68ecd1b03f634721e8c30b00650af61e882bc9adf194c14486329adb053c0aa8ee09ad755648764d698b7e14242564cf3ac7233ca5b8cb711e21359e0c48e0e936326c440f82a2861f528c18781eb05b91c0e165913e8a17142c3814d65816a0a74aac4d618522571a6afd6350755357676481a11c89356e84894269ab30c14b8f4d5784a24f620f4c5f127fa07a487a490587d23d2a238c9052229103e238840f1a29241648283329aab0e1c1d54d538a0a157a6a8c9372229045e88a83330d76045a6a7c307067134c61188adb0eb11e5eaac8d3083e70a4c91040138ef21e5c0948013021207cc75c470383ee0c8c3814d4d8b263dba6a5cec11eaa35261a18f3a9a8f3a0c6ed818f1ebd34867a78d211d01351619782a29a8755d49369740852b4544b8e856285070a0c14a86329a83188431782a49a7300840c34d378c3e5b7a69acddd2bca3a12699c3dd039934c623980b49a4b34947444d2f88b210ea14cc2850531349e22f841c9a4b3c240c48de08e07059c8964701a6c619ccb79442580125c0c6798d351a661094669469f8e021a7c3814d23aade0732690c18f1bb1347e7a883e91ef9347636991590065346e369940a9a3319cc16e429b9db6401c1a38fc0822f0a6c08b4d178c46589268ac4010065344e0b0956e80973e4472084bf1f01011e026804b008e3942682d4a1224a341267dccfb1cea05447414d1188723092687c04b00923aea678ccf101e203b46f04039806e00e401a8dc89a1b0d740eb4d0ba02a3bbc1a18fce9a030d041a38f3899bb0b64121894681e716ac90b408b81e6022c66e939a99ff012467f4adb8092340256ccadf15b62b74553962915b1251e9b1867324fd1d963b289471c66068475a4d09867e3aea683c73507070e0c35e4d058b5a1af2680c04d00963b4a67fc04b008e38b2120c053048201fa67ec42f27f933ee0aa814f1d7d27feab989ff032633023b3c77d0ece55fa053ce4b1bd202040534ced81ca33b4027807e99f308bc79b4cf780a601fa67ad1031fc60f82678cdd901de3d32677ce3901ce3762676cced01de03ac6e14ced9bc2039c7204ceb87be0732674c247049a0ce2053cde91d22029c7664ce78372150249cc66b1f5224e2672c26724ba0b72671c2490675338637990e899bf03a40768dc28c9f193cab945538566154a66ed50d01bd336e0af956e99b3055c0a78ec699af16b431086bb25220ce2065c04d019533560df8c0699a31944aca82a2999f156428e8ccd90aa4db42044cc981ea076a257c6210c5a12ba661c4bb000a505c0664cb9837e50c2192c6d7064a1af2118ccb9046208ec1168fc6846332e47db82311fb932e6117823d04723ef265bcfc9045a3f7a645c30d197132064ef80a5151112c63608363096252da517d21b1d09251e3b2819b032e38aa45ac4bf116924565178947122928be7198eb503463c3a4e6cc8b1846224c5d5494d888612e445a40a7a6b6029a244c489129a38842418e14929b1214243905e8913416c70c848920e1244e4af84bd097239aa429c9131fe117b62f68df68a7f19c4bda441186ba480200dc305003628d435c853f082252a451b453f860a006c51a864306425142208c3051466006c51a835d145a1b8429683070d720be42088887110a211c3e487fd12120d2409a8211129a150c2a38a2b0a7e107c4298a2f0d864a04a2597570ffd214e3219099227a1ffc2f98852929b0d74370964f0e021b0c2f9913d145d006e182801b1459103e207803280370c14183852d003628dc20888830e9622143fe8309129a20ec96289e9145e4c442f98a330d82512a208c6e7196e42aca2986af0af627444e68a2a8037320466683df0d5e0c141848307145a333c4a68737113614b435d82f914661b041ae801b199221dc4f49267258a191c5138a2f08e24b6c3198411198533361828309060e32045168ccd1452253435d86b913a20f840ea858114661b041ae8cc91ec227a418d831d05da096cba54ccf8d724692666c30506120c1c640894d0ce2226c3af852d0d760be451986c106ba33244f495350c8e1abc31982610066006c43b9265258a289cb308a2e80370d7437087c90ffa0d24a258211042a006a664c83b2d5221f4357875107be) (q (ReplayFast.packedGroup 6 0xa565248573052a43ca68ec74507560ea490f8b712b321b5c14b850118d3173477d49b582ce141485485628b871b6c7f544898302170ca3e84888b8706042e14813843a1bd22e1c5c318d2190c36782e126a24fcc2b9893302f605fc409868d1b1e26d46a18d691a3a0e926c7c5092916059c19783230a16135400582f7083257dc37a4d69936a25a46a181fd07f5170e63482e126a2190c36790cf0ae649b483d89691bde5ddc3188629215241bc75d816d02ce350c28d85c305460e94710833898d30604244d3e922021d149fb87451eea191c3a293f307521b5c2448d6921624304887851b093a3bec34c44898e8a05bc17093a71b1e16fc284848925b631c460a8c6f2b0a31a2887c5bf0a12059c85484aaa2034fa43a293f70ae24d44499855b2a6a05bc0eb9101197a31046388bbf0c765e7a880d3511266156ca9a874527d24404886c3e31efd442ea458d34a1771b0436d90bb253d35a66b48d8e911b2234885501fa4da407a885cd390f2e158a883c2f91ca14406b40968aa1ef19a41769598a1e71d7438f8a2ea1bf3174b1f8bb09bbf1ae4a0f4a5f8742297a589cf071626377a86ec3a907560c1c0fc8338a1571adc85550c59d06376c0c48f02a1770ec449f50b9aef21c7c7b850b5a12a40ca751cc2d1d463102691cd2303953eee80d8fbb1de537be9368deea1571aec4999252a153567c8374fbb86863f4a78fc2b3056e3eea78cc6230c521a4a751c58518453a760bf817b12d2140420c4e059e3e3a8c0c48e04996315cc6584d659bf23a740c48f18895312a46b280ba895312a46b747978c4618a43cb505b9e0a06647604fcf9f9e3df2762c5250a463b1275ad05b1e0e069475a50a199b23a2a84dc22f04723efa817c6d72b4d12be0048403095d3f9e7f3902f07d240326a0cd41064a0a7a6e5c037006a372a84cc3b314f5424659c85471661422e1aa829aa0e326bc14f832b06e9417e82f8f988cff078c9c7464ba4a21a2433f864aa0df188c3148696a0cf145422e92ee9a6f34dc14f93c50c8e5c34a97833d03c25b84ad54287a2160a1a832d1570e893d66a9a8f589f1311147c450618c4a18ac34b505f9f4216547c9505b8332067c76149059ece24147aa40a1814251ccaa840b781fa0a0c05b428784da5eec01882868c9f02043274fc7a86a3f1a819ca6314a216145225027822a25aa7bdc1ab19422bdc2c38c909abb35747bd50218c6e59a280fcc150f3a31c280acf0903ad3fae36f8ca09fc708846384fdd8d921f4617e87d09f13114c7c444a381fe128c9d54fd59eba3b1c1a18f409f9f3c3c0cb8eca9f8f115475c4fb7a2a25b2a1e3c3c71f6d003e0078a549f6f3edc3574b6d8cea2db2043c0ff274d021604380850c393f16bdd826d03d60cd2725c63d1c953c4e60e879d18f13ac651a8f1314e1098e1318eb09f87189416e4f339e662c127ded43f296a1a5a7b1c5971ec53ede1e183c113c53ebe9368c149f4f15ac6324f519ea23e727cfcb430ade27c27cac74520951ebe44190a70e961eba7c8d0e903c60b641364f639f2a3e6c2ca8f8e8b2f3d8c2cb4f8d80f65db27acc67b1eb13e1612e80329f030454b7445978b2e3e5a7a8cf511f413d8e2c885931f193d6634280ff016d3d462c88f98913b294450d8a2d113a298a788cf11187d3d3e4ed89df0bea27727a6c0f92eed3b5633d8ed49e932b848da8a8c898713942614f3f8c8e45ea79cc6230c521a62799c79d1581339e67387409e5b5024b594f2b86ba268a793c57f25a62302759cf2d1c4606247594f1b881631022f5c33d0bd643a2256d39b0b9212b2789c79d14e93c463ce8cbc9e1b0f0c84396a09e1731c40528b689bcf3a3c6f381891e1d3c265318e978f3a28b2714ce2905623a5a77dc6631df5235e46b8f5e9df73adcad64eef8db60ee417e973f2119172607c85c88927124c76ac6850c653b4e22a966d22553b4633496f50d293aee23384630d2d38c671882b11da93ae633384e084330b64334821d043249fa75bc46708c61a6a758c21905b93a7e1db88ad0fbe5552748c62d126615922e7c7d90b9d0bc60c3876485df0bbc178807e9d1b0c1c184826d12c10bce17982f500fd3a1e2b6930a971718ec2b484e517153a061dc83c3152139ce0e68387038d033e33480cf265539be31d83d69cdb42148c34e6b8c8a5a3a728c3b52ec939361aa89a29c9718dc06d4e4980525be2720c65d0c7e095ca2093370fb21a9c9304e39876a28da161d24d058538d60c083a887070e0c1d44e2d86c62aaa712c19d1c7d38861858307074917b62f68e9a832b06547108197033638c2710ce3503423ada0cace671dee0654793494192821502527ca4f14961e745144e15a2a237ba266ce2b05623aea036c4cd0a9201b2709c19303a937c642a80110f0d37be9d380b51bdb02442b24de185f2006c296837a9bb303ecb2b4dd3a862363a6e7c9d5149e160c5224d6b93be278c3ce89d092171aec4854999a5fa35aa2a2c5830a89034633380d0859f266484a4095812a0b3a25ac14f096914fe23b853e9b93058c5374dc58cce5dca3a9c1bd0ea525e698e89789b8711dcb824dc1871e4bd26dec26f2d9d000e0a980029b771b24832495d8de625724a4c6d71291176636b85d892b31b5c4ac4245878209126b7d5591add36e61db95c29b6b0e1c1f149e993ee) (ReplayFast.packedGroup 6 0xffa1bdc3b30c1e0c04bbf852112110c9636b86ef258e54349b18325212a43d40bf81c1126e10bc10043258dde4d8c1d886d70d824b1c2d4897521ea15942ae82f9060e05bc2b392950e224a6c43b8871136e14643fe90d7063e0c94191837b06ba30e48048fad0b66512a1ffc1d70d820954377950d26c60ec4446870f0e2218f42b390b30aba49b41ff90211f3e207c3018d1a911b21dc43890d706e2267c5e9437185f60dc2409c813184521364cd83168e0304bc08f45c3911a2f4a20acc3f177a224c65a425584aa105438086430b86261c50d45c38b861c02405c39f0f530c14a2a4415882a1c04182825514c2298c45381812d2a575c50389f10cbe18f485d81d68e03095480a441584aa286c20a85c384aa298c1aa90972066268a20ac255113a298212ac255229e1c0212ac4150e02007412a85c316d23c2c3d49471073e3564ae28e09177e075c1738df52bd61a3470686f929fa37e23d4c70104aa06045248cb1003a1c0420a8ca104aa170c7858c0103021c7c38c81d72c260d8c2898fb7253641941b68dfd293a37442938dfe8b871c0412a84c98c860e84a284255882a1c042e18cbd16d231c431d87051fc6060484a8c9108d6202c1829695177e0954b1f86610f521eb442688790991202e5b48cbd18020ebc98a963110f22efc3d6963e8b8710546388701197a060420395d7177e30041dd935f26291056380818122a2105438086e7060a0604b4a95d70b860e7c65845c383024254405888711061eb43a5858517e220ec8f2856f174116165b38b431f3e4d3220ac701229e1052275c0a5098b388c70f871f1c15105626286430e02060427580b992f610541ec80b9231913ae38084c5212e13ac00e85851756159c0eb85c31016221c44287ad0f7e075c1ae86cf0a2e04845918bdf17d22e1a591cb2317d31b14aec4bab803a2eac5aa90df176231fc1e18e6d0f512eae372880b110e200c3d68baa97bf58fcb5f8bde97572fa45888ba1175618fc052846b0922100c36785730a252fa6b428be92c7e0b9c9e58bde97d33934591458583024254373880b17d2221c2c287ad21be2d525f4c6e7169e2fa45d58bfb86aa21ba275c70103022fec262c701098a06043739151075e0604b1890951016221c441888b0f5a1d2c3a88d6117e213ac41d4bf198de58fc5de44c58e0206048a884c490175a145dc9140898b1c040c090bd098913ae2b78bdf077e431a262c40717e2101c84b86e709d61312203c18112f610541ec9535017302e420344c5ad0a5c044438885110620243e4874b1b1e2ffc6378c8f177a4f2c8f9880b08d60b941588cb5098a198c27187452b31363e9a6930b17bd13ae2c284eb127e0f6462a8be91ad22eaa5f8cc9f17e231745d88d698d9222926b0cb6716463e7c9854d1d81d63fbc2784c6987b224fa203c47f08fa101c0194bfb874232c25dcc3b1127f0604a3f893e936b411c775852520951eaeb1f87ab261d267e9118b868e0349b44cf87011882433c75186cf003a15cc289851702424a6c6118c2d182a190ca2881d7107e22143df89b517a6358c1948b332d960294a4b835d1ba237fc2938dfc936b1b141b195d8933f102c0eb49458c8a48f4bba8dc4911b2e1c4498bfa9027488c5d547018e02310461f83bf188e075a181c52506051c062b184948ba72d0c8e982ed04b60814b7b45bd96aa0844b9845638f3a075a255c63d0c7618dc5888ba121622ee224acf1b03ad0a2e2b7901e838b147c307416192a2425200ed351038a25140e289e5003a28b40eb85432efe298200ec01d0d9e07142b99444817702ec87684a32822125432280910955007600e81c505c24d449f993e9003e42548a8855f0aca37bcbbb85050c6211fc23e8a2f0ac60f7c06f93d907560ea40e389370672058414590a88ac7071417093e90396037c2448d5e803b07149a889450039142e1dd8b92803b075c37081c503ae0b846f7926d26a24fa42b1850b07be16f461f8b6718de2ef431f80a505ce00722dec3ab0ba63dd2285c56307564fcc9ec81d70a1630fc1ae954e8a1749b40eb85430d82142c7cf856f2d4e30522b1c1c51a26150c0eb82e11bde05bc9f4856307620f7c2de8c3f177a58341ae83010fa6224c3e487fd196a0d2410895fb0be61a7a2dec1c50a864fa40eb82e126a237bc689856307be19949f985d325621ce411286b90b7a1c0485945bd8c8e49b4170935127e65ddc3498d2f08ce182c2de8e9c8ba7150c39a85d30aba1c062b3850a8ba7156c4ba83a92215158e9b184892d1242cc2b3850b187e32d45de835d1125142e360935d10ee1ff499144898c8e0bb412d8701054507160eb8543038a298c2858643091242d47849451073e286c362914a8a17071453181d70a8629843608489216a452a244c1d7038a060478441c589124fa40e28cb1052b1d147ba41c58912454417093f327d2174c6b081c5111a0e841cf829505ee059c20a8132838b12248a885d31ac24254170935127e64fa44468a490ae60a5433e91bb0a16158c17683e30389158e35c85630c620e9417b832f025e267c40981ec838b190c17683a323ea0712446c745243e141469c45d38912454417090952eee4d449f993e9136a0a5468e8745111a3adc90f85030a02174c05d829718d22ff268ed3e905c212248a890952eee26d414a93f31a39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc12a831903024254726857f0af625fc4094319a4da0e5c20383af04aa0c642b6930b10e2435c726857f0af612bc84a816f06fe2cc41dc935886330c642bd92430f9e2d7484a816f06fd0c6618c87cf18ca30d45ae83b906fe39040b79095190d0c66372831912020bf41dc84b32db21cbc3ee882d11060fbc1f6859b0b3a429c3a680f106c20d7c227890d12221e92480cc1d167628f40528c29212a567470543198ad6508c60e8b4906323162257cc210e9a2d32203c4af072e09540c0914f212a101c726857f0af6490c6298ba90f9e35a2257c397075209543a28d8d1eea49b448084792466412ca9a93ef0af6404c1b184ae92033e542bf857b190a3154610486981a206cc920948f260a3ae23e7c56d1f4d18462b58a3c872f095489b83968baf018c6414415abd644a21cbc397082a2f642058c0c882b0e5c2eb8415186d175e8b48397219e175c6278c1f18561b7c2b5857910d1175e1cb85d70af231da2ebc3970bae18442b584e50b3a20e43a895c1120118462058c7a8baf325c62d86df17e10e5e63586110f9e190c05c9097072e2f745fa8c3b17cd0e5e0c086e5072e31fc5e7854707863c9c5c143978ace15ac1cb8b810bae2c723e7c7cf0c212f3e372857b0e5e22243a792a9219e31fa308d16918d618442bd8bd108162fd2308c6111e562fd2308cc71219e31fc2a392a91e4e20bc4168bcf214e42143084c7f97c228f45f54c718ad63cac5f04c6b98d6190c05c90971c9a15fc2bd8c85175231be1b186db1e1902e60c080b898d739342bd857f18d6433c6104c6b98aa433c6424c558db60d8c17e83b92db24f6a51eca3d229930ee2b58b6e97ff0eec1f645d78786175a3e7c1812dd91c962b987cf0e492fc62b58869aec621a49544be987660d54afc4bdf83123ca25d8c2151fb1173e0f78ed6879b0f342e79764891f095c0528fdd2dfe123a5d5c56d0a412a1613283d9080e58d24e3d2c70ce211e4319825d0aca33f44a8493387ba51ac35c9658850f11e4503893302fe0f7c39a81c10402241c22b8ed50d162a1414348458d8a271a3ebcd792ac90dee1bd8c1286ff2eac17e825706fe1f5c3ec879110fa064442280a518c92eae6098c35014a49d23e8ce190e3e385a3d5cc4f16f6095c3d544af986632a46318e6f176505f627991b10cce097c8b5817d095e0a44b8847ab98f6332c3d58c4f0c761f425c3c0d923a52d0e0c091969647148c524c52b1dcd281e02780551d7126de7af89b71e0527367818f5f03163a0a4dbc18d1bb5267e0db84dc91bf0d7446f499b8cce502491e8f2c92f700c421c48df87760faa44ec6c10d922fd2446c6c12d5122061dd865b261d211698a93171681206e41d935d269a2d1a409c181125651523d5cc0d0d92332a384c79d168d174e3ce8b528b8317048a045c3a92e14622dec35d077e30ea1d6c2a3075916ce0fd83fa8b0b1e7462b4521907e142e898935c898f0b94b8642db8d820c0416d977e895740fc81e85251dc912263ce8c92882b102c655437b8f3a318a16dc3b30c1e5df429087c71211095612a801f003a294412a8a2d06f629744f281d714c21b04384926d14760c041d9835d21260b6c43b437b84aa1bbca54801d04aa2944530837b07620f7c503830124461f4c3e481d70d825dfcbc3890886f74d8c12a434587761eaa192c3bb0cb61eaa00ec25513ca0072067c2ed23a65cc4a9a956d21d2345a05fc16f2c19007612a801f017e0c9464f8255003a30fc65a86e903ae0d741d9830124da10541ef80cf0f920d2c1a482112e620eac81885252069033ea8686b707be0ecc0eb835d0cca1f4c3f0887724260fac2c282e50c8e033c440848885b71ba43e487fd10360d2c29086fe817f095400f80be838b59ac8908dc4817f095405f81d70d821ac4192801d038a42cc84a856702de1c4443b88710ffa435c93682db113a583461642dba12a05fc0b7847903ae1adc16d80d92c1e54d41d583df0d6e54d44a186911daa33747c8943285b758343ff835d182a142c5c9865b28964a043d585f318724c4459941c584aa02fc0eb86c10db21ac41928665003a0b6c0e28c2d06ba5df41d983012d4e22343e385bd06910b6e1ef8844838b075c936889d05b621e443b85b3038a202442387c9068a308c3ff8c150b4a108432c858d08d623a410884c704a65b921a2c6c106f50b6e360870f21261ec431a9021182a31ac62a85d316ca12aa0e2c6c10e0a21e443b887d108e1ff43a885b3038a308c3ff835d182a169432c858d2c9e23a4108851f04a60b6c99882e5068a0faa0e2c6c1038a593a2d9c87121ae21e44238877102616cc1d985c2913b075c1d4836d06ba403c80885250a463b6c805949d22421462091c6d32db902fe12a8325003a007ca8681d72d72048c422847901a21b5c33287392a1a007c84a8def02fe0704100949b00aa02fc89086910d0a1af428c8e8d06463502422c3b10dc20d744e6888d0b861f841f645c386ba1b043e488450ffa170c37f488d985a326c4498bb08b8716cc18097830c1d16ce3ff87731725048e19286e1003a0ea41ae836d201e35c480885c307621b04382819302461f8486341238f7e1f243fe88df02464d1cbd0851f2ebd0c9612a81d7064a0d74377801f2a1a4d8c61f8bbd07624f7491143ff8c825e92192c255003e007412a81d7064a) (ReplayFast.packedGroup 6 0x1af23a6c74d1aed20e61aa8868900b3d0c76483431ebd1d3625c84bd1cd11c967658f6106863d12389ccd92142054c73a4549a65644bc16c45418de62502166c0df04da0b3228fc71305450c4e1df86e710b2256a152d3fb2e75083e74281571ed9070e0eb8c010f3a2f4a079cd091d7d022e1598e4e80db034437891830e865ae41d4836d00da157c0da874c80db03443a1931d1d22199437896b923065944036820f01e603448c186f10b2e0db41d496b90aca0a9423f8f55011628bc43481c300be1c92152c0d10aca18c4311926d0de2165c2b3931d1d22460cb5c866506da0ea40bb93e7037606e46738397133a1bdc4318d65120e150c98485032cda21a428f82a52d8e4494aea881b10f61d3c68685a109ca12f44f98b1c80db4c7474886f12d72199484a8479037e07040bd817f09c2137437b86850a061404036420f81a21d0c936918307521bc4b5c820f06bd03ce0df817b0a821bdc22c85032d8e03cca518437240a1a042a4420f81a21bc42cb931d1d2219941b693e7036a06e4673839710c6159437b86230c6226749848d650d2e0a94b3690d9041e3a4c1898e7706863a523a6cf552baa219468647259ed63dc425e8e3c80db01b4b6345498b523ea49dc86bd12ba156c2a44597a93a123e282853c88ef113c3ad435f86da450a045c1c7011628ba18cc3e91a8d0a1e2ca8f6a81a30c641af80d1003e0a1c392845187523dd2143c943256206d42b2909508e641f4143437f9d7213646d38477124607eca5a4287928606e40dd93e9100a0e5c4898be710d2123c76f40d186321d0c18c8d7d24da09541af83190cca0db400f837f1a5a3dc47aa890d0af221a484a847901a22ff422883df037e0a1c76086471e7e271cbb78d4888a3377401a84791eaa19949b189050d221a34b078f6b293630947b990e501de06f4890823d08a2343c760964b02a2203a1bfc35f04aa49b418c836d0cca4fa42cb81b503662ddc4a593630e821ac428c912104020e5c3a6837f107224323a6c36d202240fc4de890c8b2f0d7c12a926d0632199484a874d0e6a0db42af85650c5a26742cb8d65121a241c41cc57910d11d3612a839727d20db41af831926c61d043a6855f0d6e1594311907d133a240441c8d65020224340ed815d095626f42ca8a48937b41142938ee89223524c72a490d86ba2fd2483cf231d4e062470549019fce3a94790810103125734703486986ba2faa2cbc5110b2d0b0607e82c1282120e66b2851f07d238123ebcf6106c216447ae47ab86da3d523bfc20b02c644a434c474da93a058c66481ce8c233a8478e81891c0512ce2598f248c1f40dc80983e91fe1165e0b1912c86bf49b41af451f9d3237d40c48f148967359c754435f86be0c6400f872506321d0c1af44af8966165c25744b389c63d8c38f8f710b2a3db2257cf8f0e3e3daa247c943205a06e42928ee086ff547c80743618efe3d521afc35f04aa0c641b0801f07520db4aea8f5520220dfc6328c8709ca40341cbcf8d1fd10dfe2bc8c29192a423c1d9966286c30c641af82550ada4c2c364887910ee21f440187fd0ea2007c1d4836d06c2431c1d983bb07622e446198c1318420f5cb2791b521210d868478355218e0ecc8088579184d0d7e18c836d06be575400f909508f20ea40688f5503b606d40d98b7700f601e49b1820121f2422a1afc31906da12dc12a8729032615b4985887710f621f43fe87910ea2007c84a83a902de1f5c0c8835f06c6423c8088f550b1e06cc4138e5b0ee255ca1afc17b02de007c1d4847906da101c1af965f07be4614bb586b10dde13dc348843910d224121afcbe917310c66936839704aa0c641af8c0f17f22f941b0839704aa0c641af8c0f0ada2f949a6887121ae0dfc5ec80bf817e42521bfc39704aa0c641af8bf924da303c5f28181212a0d865f7857917150d7e18c839704aa0d7c656856d261621f43a88361072e095418c835f195a15b4985887b0f2221c486b80d3075230dca9c8bb724da0dfc6338479212a05bc83f953516bd0dfe6448cad0ada4c2c43c880324da319c31d84e5091e43445af809f27890d7e12a837f0ada4c2c43e875106be0d8649f83b1218d0d7e1cb825506be15e41bf856d261621f43a8887b0e9e1b2418c836108f249b484a816f095e199c25985a10a3e183c86383bb173912ce1d484e309ba06cc14a44af88f2034cb0784e30b42151ca9a87aa86c34c2c43e875106c230aa1ebc6692b6d0d7e1cb825506fe0c641af8181212a15b4985887d0ea2453c1eb84af1716101c5d344af8ada4c2c43e8751175e101e1dd90c686ff0c641cb825506fe15e464c8319072e42540b7909717d231421bfc319072e0954936837e87af0604542437f98fa15ac1bf9097193213942ce88310ffa1bb44de437f98fa0ea4628837f193242547b8904b2dde06cc0da8e0b120e40d433380a50d2247ac9958b7c86ff314463e856b09ca167441c875106c30ecc8634319863209541b08181212a0dfc2bf857b17cd0dfe1cb825524da0d840c0909506320dfc5fb8bdd17162f9a1bfc181212a0dfc2b683d7147a14845f043d797b64d3443890852f650dfe5f1861117d90d869368319072e09541af857f0af62f9c5fb8bdd0f9e2f4423c90950c760ee40b783d72b0a26845c28bf316da2c821afc39707523e5218cc397080e)) (q (ReplayFast.packedGroup 6 0x34fc38f86210c4e086c34b83ad0c5e0a8c35b86bb0d661d141d596b9070e494a1d6c0ff1bdd086e6968d3f0e3e18b42d385a904361594092818508ce4064aaf824b0759086e61285a70b5a086a612c6bb270a0ce4607c6b71a7e1c7c3a296b90d761acc49acbc524a5041608284631269249600484030c5e1aec1d78d5f19d2249466b43ad8c5e1aec31083ac924b093435b86bb0d664e349bf8924980306dca184bf9a18252c25fbc24d1fed16ae35985aa875b0ce41d642498012100c35b85a70d6609241938d048fdb34a40768cd2852f06ac6df421b852e086a2d5d0ab03a9061631685ad0b5606143f64bf5a92e28ba5f9c23919f12fc614692b696e72dcc56e4bed81fe12845fe47238c861c8a14ad69b05292fa6898883a97cb01a4033901897c750c419c4bdf9c3a2f7c7574405844a087c016840497b7207c6a7821e97b3529476845b98cca16e25e9d2cf0a2d2f46a4b921e979f50c490f4baf8a8e3e625c1d36d09692dce55a879d15c12dc63208645278252d434d4b5f8dae377a5a8c62b0c4a3e020f2c62503c92c760b693f306e52a5684d8cb692c325847ab46f98df23a0a542c6db20e529261aa835d1559081e320820692c3340475f49118dc21b9c58348e391c615ac2b68ad091c72b242b78af48343235491b81a11b5a357246acdab1c89218e7ab83431e7920e60148021004e09844b047a388ae177a33ec6470cca573407f94d48c1f19f40f945df8942531a2dcc69b28021a620f2c1e703c912ce7898c7c891b1a6434d86630c15114646a85b911c510de08085de85273204567408b81162442119c6db288e1bfa0bed56d1b2501b61b6806c80e30e1c1d2406d80da4acc038412d806e00ec75640d18d361a6422d8663086d01c609680d10c1e01c40be83af052201b409680d1293a20e20bec0d100a2204c096c06d01a204b40d8807102020ea4a4e8051046612ca096c06d08a10346068806d289201c4149848d075204b40c0806d1d6605f4308448d8f46034403694492096404c0be81b509191e8e149806d00e21e8c1d483af052220e60c0921e852701c4a8880d100e21e8c1d483af1ce60bb48b682930a0a165c29d86b716a246048fa460f837224fa1cdcf251d52062c824417d9a1a57042bf9095107101c60be83a9030205f41d4893f00e24f9c0be83a900da03440dc9151212e179443195611e7101c60be806d07362f14038439b82fa0ea4036839b243e2dc452489b0873701b4068949d039239cc1ec860f1a72165c28286f30a760e6c4d8cf390ac9183ebdc956c82fb1e8c0be81b501a201b4a249013091b123481b417d81a201b43d1851d032626c48098d8d1fe2412c792860f037206ec7758e6302a2043c074808902721e1c3b880c7096e12f425f90432082082c0be84b2936326c4307c06d0c1d26c603687a3202606e477583431f9a34dc4afc0fb1bdd1e8e0368f7485371e8c14d8ee306863f2a434c45708ba14e435887ca8947128c7fe4549a94a15222e5ccf31a5117060068b708b672ce458a82b916e512be778901706863f42251cffb1cb23fe46618f1683cb079410f430f8c4a4832160c6470b8226c40f2c5cb044d05f622b80ff094643b43318868827f1114225905880db0db40f280d1027e01b498481b112962c745c2406d80da04fc58e817d0582522cbbc8d472b8234342bf90b310710b06068806d027e2c7418781e50d1a38d438c9157293a441429d851324da01948b6896908aa16cc1d2417d963a04fc0f280fd231e4e9a09fc55f01a207940be8101261205dc2eb93e700fe04fc431417d895e01b40be90f30e8905f603681e502fa0144343867d1d2203f4160417da18607240be81c6895f079403685050d221d1438f84af0f2b075c1ae8f5482fb1e54a04956d02fa0f8a3d1c29b06820cfc76747958f464fea160c2c12b9917060f39644861f5d743a2421d8c862e0a0f2cb1d00da0344542864322d242cc2ae855f22da18c4314847f02f608742eb817727ce0e5c4b490832f3a1c641d28cd103ca07ec98d860a843b08740688b1d0abe2ebc1b6806d061e351c91b848d877e5702187c21d01a22c74542855f175e45b4859916906da01b4b65956d010e474c367851723f2235c1878f571ec22edc3ca430f96be343210ec0d1163a157c0bd855d0c5218c48b68a8522d2190c03683b1036a07040df83e3061e0b74925821112d208740f0848d152a420a246c36d02de11fc31686292aea42ccb6580b5010e4f3403b979d0e3210dc2f986bd0a761b642a1895f0b823d845db81d703863c6c2468eef0ffd1706ae08839091a19742e087fe92bf0db47af895f1071291e52385132e5a14ea5dbc5931eb52ebe8c790b3293a4414a458f8d0a76241c7698512974f097cb6a4b85920e145a5c1c67b00b703fc02d4b818cf6128a5bece91166e25925b6d5c10afe20e25afc3e32b8220e41df857f20a1015e2428056963b15cc54248638a76218c29e4a8580da1d12431c6f310c51e5e0c083e281170abc04542338aca3a443cb422d846608e41168fa4949337b402f42879eda0a1c7b847e78b2a1f9a055d64b1e763cd40558ddc947b3cbc79b822b1e610a26144829d0c6527ce62580329283165423b49078d6214f2480c0eb097a13c2434c02b086d152612d85490545000e024800286330c6469048598a62) (q (ReplayFast.packedGroup 6 0x317451c85670f9e1b3ca224d21a0d63dfa687c1b52bad2466631866505561d0c3218d0f1a42304c1da965317ba0d4448c8415147219f40ea877f1fea06d42f64d219a1e1d0ca38829706da0eec80e83dd03a9343e631874306ba343c609889325623182687cc6306ba1d0ca38909e996f304c5cf8c6318bf09648e490d70fba0ed410b4a118e86284400f8c129423319462f8b9f0ce60f7c1d98a1098bf319436083b506ba1b84180977d2a96224c3e38c5f18c20d2430195f294231b041ae86e12d4e0c04bbe8b410f8e1f7c12d91cd0691283663183bd03263d9c1ae95d3200d038e9618cb701c51abe3578a0f14221e745064d0786465272507cd07141e4acc5024d079a0e283e35783b30602428c4fe8a0d141e5df4bbf87c70a86242409a86f69a131f1c2a196a31211341e3a18a049a0b409c28b4d0387de1f7c3ee90a7210a4a9a427c3bb109d33f62b6883a99f32d143e04cf58aba188c2af948b022a2d144b54ca1832632846ce4cf39b3e4414bbc4439a6c655f421c484f877e213a673c2611f0912ee7478e27033a39e2008c0eb09760042672c6c128d1337633483e5195a39248d0876900662cac379890c996332c46cd4cd99d6e16e266bc3bf1c722842669c3b3146d1ee636b87b899a3191c359484f87662e72350c6a1109d332e5fb925123a51876a4b911484e309c430e45e98a7217a48e8853c997b1b849a24cb7812e18ca316c62d144d1c263848b2c8cfb199433e96c8996b3774ae38f4a964729ac5198a4b16ca2952502ca0f141a281416d86ae937b277c16d89d6895712ac59189bc8a0f0ea428383aa99634a346c24cadabe216a2650c14512290b5e90382d70351169e7b385a71ee120e609a8908800f001c41c4bed800e2fb202dc00700b519f6003867c96a3001c5a84b5f800e2d7a307c0070c1d21660038858859b001c1664289800e0a2210ec00704392e060038b80938f001c4e344a9800e12a205dc0070175033e00380ce816f001c05b4c9b800e3d62325c0070c953266003902e966f001c59b4c95800e519a141c0070505324e0038ed49923001c8d14c8f800e3cfa256c0070959322600396e88707001c1c14493800e124a643c0071add320e00395cc9903001c6c141f3800e07ca30cc0070c310a66003829898ff001c6834939800e24e25b5c00716d531f60038cf498ef001c67241a9800e06a2164c00705912676003899c98e3001cad74c6b800e4b5a147c007051d172600385c898b7001cb6341f7800e07da5fec00717f93166003918c98a3001c87e4c4b800e3ea261bc0072cf930960039674981f001c9f14c09800e58225fcc00721f52fde003953497cb001c8b74a09800e55aa16ac00705a91fee00387fa926b001c504492f800e5562492c0072a81243600393b8863b001c18e490b800e520229bc0070a6d23be003934090d3001ca0e47ed800e506a33cc0070cf11ba600393c68d7b001c9e446bb800e435235bc00721111ace00391088c67001c319467f800e1af2327c2151e8d173636b81fd0b99142e28592aa8c5f1904815462d8f3a28fa06ec14b0292009c03980dc8c4f069475f4621800e37022e5c40b158516b633497588b57104c10445a988fa15922d3c1a51d810eb61d68f668b2f11e4b0240af8d5a02ba297c6470a5d0d9e36e83670bf61bf2297d2c1121e5ac2283c64704b60bb46a293c489db0b6c50944c38dbe0d7409b929d069d116e1de8908889b04dc6038eca85871ad435c85970a3103de00380f7058510de06e8914884b390c7cb43ad875a3dc21e6ceb51f9d0eb60d38e3c83370eb40cd819f034e38ca0cdc3ad1e1e066c72343ad9efa389478342bf925624f41d4429786aa243213fc65f0799092691e8fc6843711ac261403b890e00ea0f2d70f11dd061615f81e4824b118c434410581ce193a077c6471215034e13f867e815f1ba4297403b81de13b2004ce9703ad001e316855d0012175c0034009800e2f9402a805300a21adc2d4911f26a23024b818994800f002400395111a7e002434880d3015e00ec004800729f2075ca7f8d871b15034e00480072a2200241248009000e2fdc057803b0d6e189ca7c81d71b6e1c7c3a2874101a63554a5840d38012001c5fb80af0d6e189c01d94f903ae36dc38f87450e821acc10d82ed073a42ac1f040af8076002400386270c5a1acc346868f29be116c26b80af29f242ac21b40af8d6e14e4313873901a6095414b403b8a0a001a004c5730b5634b400386271a7e1adc35d86b30e8a1d04004832f1269002635b86270e8200ec310862f0d761acc15180088077141c003c5ab1a5a001c9d686bb00760ce409283a5030a52c201dc007024a00ec05786270c420eb438f81050d250eb60578925030a0eaa092c007275a1aec0928339015e086c124c6911a7d086e85286b70c4e18b431086930e8a15945e296b8824b001c05793ad043604160828124843709bc01d80070c5a18bc31086b305da0bd4a1590ab0aca0494857892f08b2109201dc03b1a5902bebcb812480772fe4003cd2d1a7e1c7c35b86bb0d661d14b5c8007001335549294007981e0c4410d85a7049218843138697075a1acc13781ff296242ac3f686210c4e1a5c004803b1a7a11340578d291a0634ac0aa85ad0f4a0bac00387b70ef604a22d6c5a90556587c6cc85ca8b4f) (ReplayFast.packedGroup 6 0x21c443e87bf0f921ff4842875102222bbc109809d15560d741df964f28965ecc466836908a617fc1748cbf11a22bc42d7830315c5084e54186c11fc24aba088ca8300e22bd40eb86c1255e21c4842811122fe2a62088c641150627640388af503ae1b0439492af10ee1ff443c88030c7a158c55c8c5908d21d140ba96011e32048c93184e30806122c564407183ae158c55c8a830c861b3c088822b15320994334823700e22b248f7857724c6106c20b82130ff612b4346949505b901c60eb8e2d1506276424080a50c320adc0eb8e2d03aa1ca44ec836d077e380c6fd952b00e226da15bc36d1bf108de2b1943b157108ae36d89d92d7e5a8455588870daa1eb4b1f8ac882232bbc2b18ab90c862a0c4c386c30b461b6c3838aab285a17f404e869d077e1eec3e190850f8a21ac9aa9345211a14a408894e8840f100c0f7827d159105d693688e282a3075c57a87b110ee1efc04e83ff15dd02f636980330826081a054c25513b100067a9800103a90286041939c807f5064278400180023d4a00bc3230cfd002e3c6817480030004801400580da1aba000c4871db212740c9803f1ffe05ac0028e59009e03d4000800b00fe3ff47fd845f0a563fe421587e90fd620943c489a310aa4f44800400581523c5c01f8fff02d6121c76c849d000a14742958ffb00aa116400584df01ca040c12a8ffd0b2615e480080a10a0a17b2002c0bd015200fc7ff8193000a118c22f8459094500162438ed901523c5c01f8fff02d612740c9800500fe137c7ed80e51bee3ff425e84f1002e1dbc800878510aa4f42002c0a9090e3b6478b810f032601540318ffb097e00143c3815127de3f7a002c7710ff255cc00280cd1bee3ff42308ff8815300fc7ff816b090e3b6424e81b31cb202a47fe84bd04563a6c28290010a121ccc2c98ff904aa112428e8555007654fc6fb8ffb00aa2032115c1b31cb202a47fe84bd1b2a06d47fa803f1ffe05ac2438ed9093a064c0a78109129a3fec02a84590016137c6fb95730ede1dec1a08fdf066253ca054c1b51fea00fc7ff816b090e3b6424e810308c633dc1a38fbe807f121c76c81930a4a08dc78b81b3036a3964115816302d23a6c42a803f0f061e1c7fe87630ee202a42ce8df681533fd476c849d03260204073957311fa0d1c25b82ab1f7e3e3424080a917b601b2115d3e70bae08dc78b84871db214940a98049093a0adc11581db101a082c0728df71ffa00d44a04237890e3b642928193046e3ff42438ed9021e01ac3c1877902de4f9c105852308123a6a11bc5250b2a2d5a115c1b5090e36bc15b894b036a06cc24e8829188a3eac11b822b200a3efc02985b71ffa165412a8bbb17b2101215bc1b51fea06cc72c84871db214942a1849d1d36042401f8ffd02060fdc03f8cf716923efc16c82b712412d1e1888b8282a3121c76c8151032604e429590029347064c02e8ffb0972400a24ec1771ea5118623086670939148e78b8e9b031617b42ef900087ef3a6c21f846308ba115c7ff8ff91ff6055c1fb84bf0a46108c3fb8779024e04a44bbc31100d925ce50d85831449121e0ae81d503b6121c74d81b11e2e042c80180fb020617b44b98ffc890f121c6838ff0890f231478b815d090e4004282850f1ffe50c47fc8193036e400c2258e5903b6082c07d8ffd1bee12f424285951a39121e4628f17022605744bb86d725be525c0ed820b032606dc29b900301f63ff472c8ffb122637dc2c98487088634724bbc11302ba04ca4b9c193036e39646ca8089097a17de2fb80c68e6712042438732819708f4065491f821654b2416c11903624b7a399d6ef1bed127607f849d17f9167603d85df0b3a40022efc05f001a177c003c647000d1676709815d0242159c76c8543200616442928b8504aa2b8a274c5712ddd139e128891e820b380c0828e5e879f190c62c435b879e0d6c2bd837a879f0ee418086e72f66220c853874b24262d1c51f83cf276e509c6b18c7886b70d6c2bf8c57212a19b40b78c7507965a448b9435b86b6220c1e5873318ea19b48c38c5686b725dc4b990a706020f2c37392131a06488c98096d9134608e40b7882d06b6157c84a856718ae167427384e90f490f3e5f0806d079e2b3a19ec33d2e452f7607e8bf088cf119c03f82512ee12ec643491ec86d30da41f64b9fa5aa5e825c1cb8310a92d26028924896831b3c62d4723a77e1c8a51cc3b9109928463019205292a0fea506cb49168e0b6c596491992ea1592426ceef0a860bf4b4687bf0d8a0d8c42647cf87aa1b9c36487cf0e1e18348a0944d11151f3e1ea935e8a1716048b243c387a61b9cb4f437b98c6317451c891918ce0dec1e18ac70b060f14955888311161d2c3a8909d17ba142c6398c650f9e4d72285cc5d18ce2b1c2c185670a1615cc63243c39232319c1bd86db147201b45088a0d073e57145cf83c32d42222c3a890cb25922d02506c567147201b41828a0c942301b462e8c730f9e01b41828c67141b1b6c63286c126e65a545cf4919923234a45068a111f3a05dc95893e518c208945d88b9e941b0754563891918ba3e6c2c090b318a5246651c8567141a2b1c0ea8918941b284400f93e5196d24665068d2b18ca24645cf835d077a53047bf83db182528365068c651a571b0498f8710941b246438f8b9f141a0f6cb568c129a53)))) (q (q (ReplayFast.packedGroup 6 0x18c41338f9129324fcc64d8fb104ea37fa16cd53b0db21ae4ab29363003e19c4180921307661f4c86b87c90fba085c5e380d905b2086410894990692121caea40198032127490987d910fa14fea11883a893b006417384bb003e0b9424e8529a6c61ffca9d86b12afa19c45c88c3301b20b7ca5282d9128e0d747f69163083e32ec617449daa761ac49b1957d0ce214a45cc80d9128e01e424e45298ffe0d7436087b110ee1ff4a2592812c9e17cc2a38b931872036416f94a50b8e099c7c84019897655f4251801f017e006459c8b311666134e36084ad8a8e12b205fca0d06f500661d98301097654ec36c957d05ca02fc1ae80190d820b6cbbe8b0f0f8e0364b8482d8817f155440d887121ae02fa25dc4a3003e0ec41ef84bb09a614a4506853f06020b6c83c83790fb221f440d85558ad2075a29fcc8d167114a626984bb07be0ec400f84b70a522ce45988b0d165a1b841ae86c121261bc443b87c90ffa593ca2585430be6585c29e8215298914a626984bb07be14a41bd8b5b00322c3a294c4d309760f7c1d886f10a46488c3ec887d2846206a291c301162a1b04bbf84dfaefa3422269c4bb07be007c31e82e709a6137c90987d910fa52dc5d181d70ad220ea26fc1611721134e17384bb07be0ec400f84d317320d74b3887b089a7147490987d910fa1abc67e825489770f7c251801f09760b9c5d28161212a56740da8a05098f0eac84044bb87be128c00f8b3b162e2de41ae8893085e2dd2256d66724cd128e17286710e86190c39686990ce21cfc1ee846527ca47ec9588479212a05fc33c84d312f609b20f4c6ef03d112760bb8d228507140429e41c5a47a11bc33888510e7e48d48fd824f26fe0a0c0e2448b973e54e2181c30325b5121e06c91d308f2583c84a869119260eac3b48f9106691186456976082c35944357806d0de223bc183911f2afa42cc4a481610a02370a217d36325621bbc23c9095038205ec93782010d161a14649842f240a079c49c445f8dae24dc33f442baece509a00dc01b11dd106e2b686ae882f287c8478a5288271b04bc044098b5210f2202c66517f10fde29f842d1b3208020d7ca21081206bc60683f710e2104c6058573080a2884036915e835f28840368aad081206bc4388413181615cc07b90cf03aa28c45f541af944210240d7841710f6104c4c08c0a8813075c2b58408882f435c51081d724da2f840368aad0f221d3c0d78abd17d611e484a867102de18cc83f825316520df43598bd687ef288420283f688272884209926d269a2f82209c56f081349b45f043f780da42141fb4405944201b48bc43f7a3822ab21b4c53b120e5cbc28943318afa467a189c36303aa0db47b043038826339a021c92f00850ba604995e68467095407b4003a56651f43a18a6300125b0c07b82550a3a064c38c839f07420e2450d89f105f60d545a08a63077e075c362867f0de6297432b938327960c4c11985fb0bf20ba400142b78db628e2138cd3b194108de1cf937a83872454a1884ba82eb4b7c9b781518de221a2088cbb10a6a4bfa07bc0710d9e15cc07b8d631c0205d4936855f022225ac2a1890d03860544b0882e1274d070e36c81d703860d8c84687fd0fa61f8464e83ed078a31020bac07101ee15cc7008d630d9e075c50d8a2d076e279453186db109903de2b986cf288a03dc4f8807124da28ec31f85730aba11e4522947d08d25b2c2af81d714c61c1c2c5883f0cba221c441888b214e1d440ba8a1b2dd628b41c383c506c636441f582711c2105d607b947d073e405207bc07128fa07542b9855d08f218c4311926d2d96157c3678175046e0e7c088896b19ea008c08c97791af63dec93c80f71e9a33748374237a8fa0e940ba947d03aa15cc2ae847924da5b2c2af86cf071208dc7bd8d0d06da351ca459431148d08de03885730abe51f495981d50aba11e493696cb217233cca18955b00e64934103cd0d2bc105d603892b328fa07542b9855d08f249b4b65855f0d9e05441cf86211a1a0db4b718d47180e4414af0807324e505460ea85730aba11e42af86cf02225844aa282e119ea49346bd41118d9e15cc68290e080e327640388af702222a0c0eb835d0dc208dc55c82b715ea05d40a887b10d822aac43c88772d521b5c3fe8a990dfa0f6c2f9936315e217d457783fb0246498c10342b780e2279457b423780e22bdc0eb81111506484c3ec887d0f62279457a411180e22bdc33289d902221d041d8864713022bd40ba81d704571b04b9a8710822301c457b86471302044457a89d902ea075c360871110f2211c93686ef0de21cd40678af115c60b6c54c8ab90ee62f9456b411195ea27640ba81d70d821c4443e875110ee1ff40388af70cca250c1d8835d28960fac2f984c680e301c40eb81110f3a2ae2088c111107a2aac4ec822b15ea075c36281750e2221dc3fe86db0e521d1454297a12e9a2a62115c1d7022220f455586c504be1b6c32383a10b6a07bc115886111065e84b5085f3153219a4176932d00b6444a115c7bd0a19084e31b94b682232bbc08884c915e904460eb89d90e16044454c917f110e220c423874b2a8e4b1457888e30cc62822088c70b03ae1ca4918887910ee47f43fe81111556548c2f9874505fd0446385839d0e8a563a038ca830ac62ae40eb86db00e22bd436092af10ee) (q (ReplayFast.packedGroup 6 0x26221f7c1d7287a23fa13dc1d90ad625f413d897086eb07642eb806500d2156400e8f6307de41ea196c6650c65068602780510342175c0c081c6834350ec032806300ce01a41f881a12a060cb42ba83a1228906861f88065004604cc03181d100a6014403392b306ea0684524896083430764027805103421c7c1d643f180ce01941ba802303b204cc03181d10c86013c028890f07e2245452490c51eaa2734a818497190d0fc63218391070e18cc2ad908287df018c034847908e613f21e8c9630f3a2702160c04f00a20b021d3c25b05da19a4925438180aa01448278ef30a4e414a1bfc92d123624a416d8920868b0154029834486a3151c672434b934a265c2a389c0868b180cb8d4329925a08544dc42f1842a2652166d2c700aa0b3446e931d119e15e4210906309ca49b446342cd8b021fc2160c1c7122a233a0ecc5d703b20b04a3e88b283b30b34178889b058222cc032806300ce01a41a28891074622541aa832903b24b1c1ef88ab11261aba1a2c2cd05e2226c0ec92130faa1ecc19492c707be22ac44086ae86530b3421482f183b20b04459806500c6019c03483dd07b20e841cf88b70d5e224444a96bf115d0b360ec8023004243bc028888f009e24520ecc06500c6076c0ec80230042013c02895b505e2223a0ecc1d9127e223a0ecc2c111660194031804f00a2019c034819303b21d9416685dd112a22bc1ba83632f190b3616088b300c6015402780690ab615d450388a7113e2284025c4fd09ca012a160c2c10e16013c02885d7059a223c16cc7451b090b362eb82c1116e229c0278051059a071cada88ab02de0ec437186572282220c853874b10ea060444d42cd858222dc02a80532e36198c2f885f3085222bc43f86b90d82228c8a3885f2d2a42148bf86ae85830b0498e88a300ca018c0ed804f00a234cc45782db11350b0698e88a300ca018c0ed88a7258e22ac02a804f111e15f410088a108423e1a15cc65d16c10a3e5e78d9a8507593c9808abe84334fac28b85150a721b4c22a41eb8dd62872082c11d07a2061a06dc74d1ce1035646b8da30b26518a058c3bb07662e6204ac01907be2e1a01ed3e5007a007c936809501621abc51f8a711466155431d8cae816319c400c803d003e4f9404a873f076247ec936825501622f1c5d18b990ada4d3443884790aca435cb8a40b1816231d466287ff0c7610aa058c21508f2159464881b5030a3d1a04ac03d003e4f94338873f0e721ae435891fb24da006406d835d012a191c9198c83016203547b2877f036a184206dc03d003e4f94338873f0e721ae4358801923f649b41ae86af012a191c9198c83076202c406a80db112608545138a3502c20b941608fc881b7294c53682db0ffd0356a6892fd06520dcc9ec80650a3211e42b2817b224207041bf40b1a026191ca6893950f720814aaf869508f20a3a04ac36d07520714809403d80321d0c499835125624f9403686af038a00f45358893146500f633880190e861c8c4998351256247ec9f294a90db200f403686af038a49b4323923319061cfc1d8836d04de025417290e700063f241f582150fc21ff420b4095832612dc34c84cb020900f603686af038a0db464781f3030a4b842f9803d1f92085450f848b0ffd00f60d7889914d50066338801908de13d48c4923d09e619143fd8dc501aa036c3a1801f012a0b340f580b1007a0e9c0e28f550376267c14d41c586ba0d540d740b18032462491e80d50ce213d46e2864501b6007c16680312bd24e540588e6a81b7006495881c4816310e48d580b0807b5eec1d583348033006401e874327c9006606d803d003219c43a192b10e7e0f743ff821914660d743ff800121ce57aca7e8fc9042a1aba10cc28306ba0862141cb3918360c945cc40db80320ddc06d86ef0506529c2d94283807a00641ae87430433000420a95eb29fa3d9206dd4a9007902fe3a191fa807b00f4378965101b60ecc00f8019017e086414187d921ae21f43ee83eb06ba14fc2d942838766484c9118522843319b401e40bf807a594406d80190cda02fca1e8bc70572331206cc2b914d502fe58b82b916e900f606c80db07660c0400f8019007a0d74a1e80bf02c20fac58b87df214e394201ec0d901b60ecc00c90790079036606d83b3003e0064338965f07be036436c94a7017e08641ae8b790aaa0fbc869934c84330ecc18083f10fc21f7c3e490a706960d2409a8211039e0b8c0b7838082c30fac869909281b7086400f80db1672306c2aa8161183628cc12a8cfd10f642543c8816f20fd058600f96510cda2e643ff865b068a28ca06dc219003219c41ae86c105b247ecabe86f1216642541d881c1037e0584a4d853d0506515cb54868b0d0a140c2e280da85b3086400f842f05b20952217c6c106ba007c59896a917220f7c9f2960f0d2214a216cc6c10a8e593c430874b0f62424c05f4219803e00643388c1d189a2cec61f82192afa30d42a38f2d146a0eac0528df51c124c2465a4219803e2cec1ef801f1736307421787ff0cb60d1451a401989764d8cabe84a3003e0b9400c82d916762de45ae8b7516ce0ecc1ae85470432224c58b4219a6c655f406c9699128e0864a4c93f3202d0b6600c84bb2aca4d8cabe84a3003e0b9433882e705b230fc61a8b9b189a151c06c82df2d32251cb73835d0432) (ReplayFast.packedGroup 6 0x274403386af020a277c4f289e1139e1b244e8835907661b8416d977f2efa275c2a187c70a7a04d49a2435993ca278437889bc820b30944e989df0dae27944f0909310e2435c08289d70de225e433f816f1bc104164f282db13c1019e4e88c5f13bd018e031856700cd018e031806526b9019e031807106b2019c082435980e24c0c032c87d0ea2101a031c07100ca018c033c56d13a5018e0328a9300e20bec1ac935d10ee1efc3fe88452a46423c2a185f3158e019c1ac86f30cde0844031410580e24d7443b87fd211e2b1ca9185f3108a150c1ac82fb0d8a1efc18b812127d6018c10895ef00cd0086010810486070084181442b8042117a214c02108cd02f601080bc884b008448c44198042339a20bc0210a5d0afe01082be881f00842db43f980422df21f8c02113e50fbe010881285df008417742f380420bca1ecc0211aa10f460108d14874f0084207438180421062077c02101dd0dfe010843286eb008448e4373804223221a8c02112e90d2e010896e868b00844b4432980425ac2191c02112c90bc6010895885b300844ab42cd80422542160c02112910a56010893c84f7008449d4273804217620fac0210ebd077e010893683b30084406410d8042215a079c0211255036e0108926810b0084425407f8042248a019c021006501a6010807e80cb01c498188770ffa21142a38065152e02140348ae4810b01c498188770ffa548c2f988450a8e15a417d835912064a045408ae70cd2191c17f82ed0e8a1a5c1b883b119950196038930310ee1ff4a9185f3108a150c3df85690c760bec1ac86c501b636ec18a812103de019499f808512064a0454d8a870cea191c12d82ed0d2e0a8c09285df04310216038930310ee1ff4a9185f3267e18ec3628af9010a1bc49128afe810b01c498188770ffa548c2f9933f15f221142a1835910e242143e4856900c617444ad8aff2afa14f41d8813519790196038856905f60d6431d80db1b76048498188770f7e1b1418a84510ffa21142a1952310f2200c382831101e62b6423590d12ed2100ca5d851911b22be435885a526621964b058065021a0fe4139808503be07d43a440f380e24c0c43b87fd2a4617cc1ac85690de6019410895ee81b701c4034c6d3260618bc43b40678d8a2b3494083150b9e2b2a032c0630a862114430874b26b9018e36282fb0dc21c4443b87c92d460d3202ad7bf17f1014e0298d0110c5014e0798ec280a33d841a08eca809f0d7452a404b860a011636b8c5a804b11fc31940218bae011401085670aba07640128045004215bc2b6847312d9011602a804f0047199c23c84e0804300840258053004601142bf88cb13120604410404580e2075c0c0879d12a9008e0348063004249b427e804b00a60114012870b00aa013c01187451225008e0b788cb13120604ada86c112a60ec438a92468043012c029804f00a2578c2ad8a070042160c2c589828043008c0108193030e013c0288f71070e5212025c04513520764032806700c601a406d88eb00a649b44be80250ada015402780510096578a06dc04524da25f44d4805300c60154027806901b6012e2ad8a070096263a06dd5b507620114029818112ce076403686d7004a49b44be863b135215b40b7870b138a1b0492f8931074e355414a405380a6036c0278051122a01c2029c0db008a00940ec806500c6013c028806700d215b413d80530762245447588e122e61b043ce88830e1a230c3a5863d1d0e22ecaeb88be80a7036c02780510eca0194033806300d20114475805511c21e74461805319162802029c8e100ca014c0288069119e15642bd854707023bf41a38fd684f70764012856d01b60114032806300aa014c027805100ce01a413d876511d62374b8d83450cc621fc37388e10be6236c467863706a109ee0ec80250ada036c022806500c60154029804f00a2019c03483b1122a244447588dd11c25c6c331887f0d8217cc467937d228d036e0278051038d0116032806303b64ca45a492c700aa013c0288045038e2454160807111ba23842a387570402232a022d3291692076402a804f0402036c00e804511c2233c46585470af23e5a022c051009e34cc675802526522d24963870b00aa014c1bf80451f160bc47a34045804a1c2c9948b49009e01446758d3306fe019c032837301b60154100804503b2009400e856d00c6014c028806909fa15c44024045ab6a0ec40ec802526522d2406d801d0ada45d439a806700ca19941b9806d0dae0c44028804f1a661c2c031805500a6011403482871f063d8c1d5855b0cfe12a414c860f064633b401c8a3d1faa2cd438987550b2a004c747401d803a01c206dc055009e08049948b490cca019403180230042014403380690326061c1b995e12bce0e2c5fc84fd1a1a064c02a804f04020144166876112fd00960278051004a175c06d88e704f64ca498e834b084909ee06d80510bae013c01282d911cd036e01280db1392013c2eb8051038e56d43cb83d907a106862a1853a81b700942eb8053009e01449638ceb26522d24194834b1e81009601181a1004200940c390e0804b15cc0ec806d0dae0684321806300aa014c0118021004a013c02880690e4e1354a2285d72b6a071c1d883750a76463c859855d129e13f46da86310c52150416e82e507de09ec06d88f7287a))) (q (ReplayFast.packedGroup 6 0x47c019430d85da096cb6d427987d209e2167c1cf039203d406f4283861a19fa119c6e717f5052e204848b092e30d416782330296119c2a382831852025456081d50ec24bfc7cb42838296104c2458409092e30d411984670a8e0b3c272828308b61ffcaff8ac08827122c11984090825116e1ae85470dda04dc2cf88310f921ff422d86a50dfd125e167840902965944233835d03aa3d841b6804506363dc2167c48b046610243398481092e30d4b288ac10b0230a4167847917ee075451a84c71675125e2be857915820254614448b8e86052a243c35120f5119e3a18c4c882715ac51a401b8036284a119c409187e08ccb2880f6881310242098c2d2ca201c4233841b1459119e20981d681af035ca4d441388ce4c0c43e875108261bc4b5c82178762085a233c467090e309c2c08b8a890f15a423c909517ee05bc59c883b10f61e4483f8a3288cf104cb288481157e4c0c43b87c90ffa594455f86c10de21c2cb5c83b12c9e018c2a18aa311de14f417c8838882710242338413156d119e2048c33263e4c0a209c40918664c0c43b87fd0d82512c2f9835d10f2200c2b4863b07be02549b18c210ffe139430092810806048c6174409881215a49a688770ffa119c2be8579082602542698c268827104c55f4467829610242b4934d10f61d3c5c592a9184e025423c90b303aa3dc45fb8426881328b40eb851d0727106c00e4331877a04dc22d86ad0985052e9f2814a8507139426088070b31052e198828302964acc1c9835d0a3a30fc97d92f30a8e4ba48144393958204dc61f851d0a8e3e6497f8ecc85070a0c198c14b0662309c28e867327ca1ce455f86ef026e161c1c98eff20da301c20443318a3a025484a8abf180e0cc40eb4283890e0a0a20dc6c108cd0a0e0a5851d27ca0a0c6118071212a04dc60381d51d990a0e93483b127ca1b040a585470ad24c0c20d887710e221ec84a87fd21ae1d3c0b7859b0afa0a0a243c14b090e12dc28e86730e721bbc3ff842120da10ec69793ed272a41da243c14b08be161c9f2807088bf1b042a3845e88cf4c7c3f9414b8e76052c9598c34829749ac61986c102961fcc515414ba4d64f9455b931f186505160a292ff0296052428b8515005e01ec976441ba60621ec3a786c10ad2151c20d845f8af2475220dcab50afa166a122c09922a1084e20d8b9117322e4c36f8213173a15ec22f8b7f211e217c842872f000a091222fcb9308362e441098b9d0af62e642a3845f17361b048a5445f9726106c5c88213173a15ec6b18573161a1abc9368b8d2d9615ac275421388ce1abc22f821313ca2e6a109cb931732106c5c885470dbe1b04a2e821288cf00145c98a9108362e442be8b990a8e119c978446f8d825174957446797262a4420d8b910afa4bcc22f8b1d1ec1118689892aa84272e6436092af161a084c3f98b9521622e3220dc461173a106c5cd8467168211bc03683070ae60d12237c41b173611845ce846b8d9e1bc42b9809a88cf11845078b9c88c311845c9857f1e562e62230cb8f0836433c5cd44518be6180c9c187fe88372e4c20d8b9d0cca4b8c1d8845110fa1d441f6845f86ba2e62228cb9926062e345cc918f0ace4d7220dcb990db61b04228888511061ff43a59303171a15c4950841a88a32e6439488c1171e19b43ff884f22e5106e5ca841b258910e646a81a72ef110ce51089b31465070e69d8d9d0242070a122c2451d0110be12d8c0887a753f4a1943cf9eba3d6c2ca8f6086b301b45c4433d81f2320217ec0f1101d07ee36081fa85bb0edc230427f980e1d8203fc6692b260c1436b82650c8e334417693c52aa64af403f942f0cfe338416e4237a6a648a4849421d8d9218ec94f41fb86ba5df43ef962283e318ac31280f90d7504160f889e1020a21c4842806713c65ecc0f889e1020a21c4842806713c608740fd89dd00ce278c33689d70af601c210ec9d50cba269c4ef41fb83e227840828871210a019c7bb89e283e3019c4f18237139e01c40f886af03f627542bf827f13a2087426489ca84ff0bf413f41fb83f6277a10ec06713c607c4357865f046e273c17393ca83f7019c4f181f10d5e197c10e807107a61cc444287fd046e273c36d97a1211e17cc4eb933f03f50876038806713c615ec4eb866d03f7019c4f189dd03e21abc11b89cf07a645cc44287c909f507c60f880671ad507c60f889cb067a0e8487182650cd20f3c17693c50b6a08746d081fb20de59b45959722867b07c44e583a1046e19a41e782ed278a4f346d0833c83e3099411b89cf00ce278c21789db0d9607c428687bb0c8642144ad865d06b110be4ef86490d9a08dc4e7807100ce278c132902b110a23041accc0913a908de11b8d63139508de0338d6b00ce278c3738643168a08dc4ef835d10de156c1e786ae820b49b44e9909313bd026eaba855f0aba19fc04d802080cf27944f0806713960414b5c83b113be1ec443890d706b2283c99289d104ae0de6180837886b3019c4e589e513c2277c3d8887d0ea20b9c46f410580e2019c4e589e513c21bc44ef89d70d82151cb3392ae80cf019c082834da4da105a082c9df00ce097c4e7834d05f604121a6c9e513c2424c20289d2820b273c1b189e513c21b2443b87bf0f921ff418b831503de01c48478ccd289617cc68d8f4f2bf60844370834c80cf) (q (ReplayFast.packedGroup 6 0x110c25c8027032606dc7318cc3002240ec413805d0a024122013d04b010614cc82090430972110c416804d0a6a14748f681112862046c36b8ea9006e04e4534800101e21ba481d80cd0fd61854809802702aa018209cd04b2082410c25c8f25206e59dc1ca819f027255dc26c413995c20f2c55a408382ba051c97f8b771e4a04e4707808302263aa46b381072096064c0db81b902f2398c0738170832b412c25b84bf086a41020b8c00300ce15e42fb413981f605740ed4027a02608bc11c823d046a04347e68ff1209a3ed4013903a821f20b4792410da02608d40868fb4819755b47078035099e4104825852b09a20124087819902721e1c0b89013032e192c000819501da40dc065833d0d0641320cbc1bb068240da0cac3e9000105c62078085209a000411d89aa821b404c1178239047a3f347f8904d2e860b24184812f2229009e0f0952f048e04041b99047021a3aa4013901302d2449c27390372082178448688691e4a3bac2938197168e0daa086c373208e040412381630226045495c810d1dd63c94a32904120860b1c16285271cc60654661402786e6411c0ac8353004e00bc1ec9495051a05c4347904282e3383c754952f090a05c479285e1121905c63b393a882c33f5c77e83432049051601885aa81ff311433f40fd87fa176c24d94150bc6079c9278632807f12fc01f40efa036068c72e40c3a43e000a020c0a901860aac020957d212a360406182ab01520104abe81d50de203ba020c6f10152030c15581d52d720104077c3e1126a0db43ca4041808202a400186f12d7207540a2816101860aac1f08935070e0db468690c4808302a437896b901860aac1f080ef015237bc07f80fd270e49b4ab680f70de25ae40ea8145018624d41c383af070634342b2829d0a0618a4b0e869721b20102077c0a91bde4e1c039926d2ada075403880ef05b234348db95e081df02a437880ef2d710586a18848e828b02a493680c305561bc4b7196d1216615742af835124f2086404d86b503ee1b4c2ae83510c62188c39b926d000603dc03881d5178a34d45fe80872d9601d49c382f522260a84a6c952f11e617c40169413040d03be66080c381de030c05486f100064c9403881d70d824c7c3f994b70c263ebc0b8837d21ae1f7486640ef818602a4038800303ae49b420d8ba0818702a403886f1000603bc0618d0d298103bea548bbc818702a4378932501ee30fa054c0a92ca21bc4a54918303ae2ef4b5c8b930d825dfc1d8830109bd02a6001806d0de2007c05494a903ae23bc17c91070fa61f243fe83b506ba1b844848893069204d4108853d0a865dfcb39869e8153000c03686d72ca21bc41dd94a90cca075c61f86c106ba23bcb5482f906120c1c599864701522dac06187ff12ba312c4bc40c391e24c3461c85f307f502a61ae83bb0dae1bc405487ff133223c410a930d1f8230e42f9831d07f502a6323835d0cca1b5c0f4895d08620984497863306ea11d417281611829002623087b08007002425d8003145a0edc0618a63015227c415c8b61148a195c52e866d14a21ebc8cc40a98012030c53184bb01521abc12d8c51192228ec522863b01dd030e25d8003145a02a435780090186314451d81d7028a20da061c9f1097618f40018a2d0012075c36091c6800702a435780090326000c13280c308f22f94635864114b608341ed939f2c6a46a49b18a5103ae301c3408a5d077a3bd2106c0a90d5e030c23c8c6b0c82296c00484bb14c60f1465f923114ba21c4336908523322942061c4bb01521abc1328c95147618ec0048a450186298c077c65d0b1613fc0eb40c3948a030c05486af0cd200240c981d507b64b8c5288587231646f493993871b45030e05486af04ca19a400484bb01860f6c97191d305c629440eb89f10422161c3d8887910ee211c3e4871b0b1a297437783308187002425d8a63078a5e9c441874b018627c43d881d6818702a43578265192a19a400484bb0c8e0ca410640a98012064c00184bb05560f040548a2d01de298c32f81d70e8a1b0436d968313e22f9452280c3043a49e41f38e66843b12ecaeb91511436087451d420d8f9e286a077c665015228b400484bb03ae1b040778a5106ba5aa44f8820d143608dc5048a3a841b00240c9834c81df075c0548a2d0de224d450d836309761b0433280090556064c1b696a913e2191c10680ef11da316c52e86d32c52296a106c2ab0012064c0ea8a4501c6030c71d40a998be075a004c0a900e2075c0048a630de2460ca868a2d18be1aba004c4bb00e249b451d863b03ae1b0436d8009212e24fc63483b12d8105162b78567090208342a182bd0dae144c8598a4503ae0c5c52e912b2c3a095452880a9028a04dc16d8421077a28b47768ef90e6a24d218bc6ef06a2157215ec56f0ace08342a181d70902286c84988770f7e1ff41b186c105f6548c18b85f30242145c28a86d314b61154b14965514b908360eb86c10c760832057c2bd026e161c21080ae898f007c08240f3830203ca261c1d70afe292a25dc00314c112a61ae8a72894749b4520449d8326122e2be90b680cf122c52b800f14b228ac52a86c118be07ecb538a0f00ce27bc24bd50d07be49b437780ce8917190c007898114b1119e1dc82572d79116e0ea8c3c84330da4a4e821888275e8494590928813) (ReplayFast.packedGroup 6 0x1c5c35786bf102a288c001841f24ce20440f540c18366075205dc13f20ba110483440ab81c2199c35d40a9899a3af2050cfd31fe60ac4732408d87ee4252045c9c70031020e33d84928087312c021408181520952030c1bd1831017620180aa80b3097428f405782ca41c2026c289022d00fe49a873c80774afc05d4037828605440a4402789a206a40f88924802b1d14b5c86f1028d004607a81b72a79002e7ba8015006e398c0748ff101ce383c075904300b2009c823800b1dd600447548109029e412c4da966f00d61e243f7803b2092003414697cd24562e0a01dc5910a9d00de00a8059004e411c0058eeb00223aa4084803718e21fb4ab68f250326412c4da806b0f061de48d390490942410c2ca80c8806f009c0058eeb00223aa40a78e0f136a07540c981b31e4a359c0504015804e411c02b8015007e410a00ac0151cc6015c013904700163bac0088ea90212053c01b804d2082412c4da966f0b2201ac7ba90490f0e1e2408187a30fde33345c18e0f00761544188833706ca01b48759012809b00547318027208e002c77580111d52111445a904a806f00547318027208e002c77580111d5212dc01d80372082149cb378df0806f12dc00a8e6300ae009c823800b1dd60044754810908ae412c4da966f0b2201ac82487870ee255cc2ef8e0e802b015c0139047209616548218081002a10fc222804d0b910056013904700ae412c2ca9043010203e42c890491eea002c4da8eeb00223aa4084814f006e012404184b7099e410402e8423019a0fd481d845d09320184a5a80cb0e8e19047928781002a01aa02ec027001626d48238eeb00223aa4084814f006e01243fb87f50fd61de440b878902521544035805d20260d943a3408380223aa40058eeb0b764e6c7928d6703323332040c027208e002c4da8eeb00223aa4084814f032601ac3c18779295625dc093406188ba08a4086816900d1015e013800b136a009c823800b1dd600447548109029e00ec02b80610452153c40c877902520c445058f7480bb3dd4005805d1dd5018601d8027208e002c77580111d52053c01b80490eb50176825966f0332069407a8f25137640da02bc03b004e411c0058eeb00223aa40a7803700921d6c8098027208e002c77580111d52053c2a788190ef20d5ca55403b804e411c227844b08a61114821903b209a41047ba840f2026002c775834301fa3f32013c00b1dd600447548109029e009c79280571eea00ec0938dd91acd00ee825800b1dd6009c79281991eea05ac0088ea90eee1e0401d885480af002c775904b004e3c940cc80111d523dd40b5805700da00ec666405782d6002c775904b004e3c940cc80111d520c445c1803b8a3a14ac82084590ab1009e825803b20860044754800b1dd6015c0c98f7502d606cc73180eb129a410422c802700da0c445c1851d0ab1009e0088ea900163bac01d904300ae412c7ba81b31cc603ac4a6904108b205ac01340579eea55dc825803b2086002c77580111d5204240a78e632cde03ac25e80710b263dd4824816b14de595c70792fb02020204ab9876f0eda14043bd8763207604a4a788449090a0c44a01885280773f6c7ba40278326333a00ac19300163bac2dd88f509a2412c0d481a5206d00467ba8027002a41247ba801102c6002c825859300ae00ec4da8ae303a603d4b37403b9eea015c4af8e0f20960054824800b1dd6142481d8449007655dc7314057802a412482585930022095200ac0110a0a411c00a8255007f165482540158a0a002c4da8f750a1e40ec6e48e0f090a00442b8837a80233dd40ea8f75007e0054008894b0dae144c2748e0f00163bac8238153207614740d9904b1cc6009c0738595097a015a01fc01520760044823844b00163bac792904b02560044823904b1eea165401340119eea00fc79280111cc603d40d99656802314148248015207600fc792805d2086120c2248f751296412c28e800b1dd612f401d953f1c1e4104046801080bb082c7ba403f82de354a013c20b20850056284850f001642cc1b440118a6255d4215400b9eea412c0059043004e004425e8c011cc500460139431004e231479281130022411c0059043089e412c2ca80150a3a064c0db8e6301d613c43b787750fd21dac3ed805d20921444a47850f2076153c06081592082404c18f8536804f3aa4013803f03623c946b380fb1c2900fe0138ea902ba074407d8d67021d009e00880150a3a411c0059043089e412c2ca8ea9105a247c792400b8416005409e8f250022411c754812502ae042c013803f024e1dec005404d899e4102005c13d1e4a05748f38193036e002c731403f8bbe359a013d4431e4900569b78b771e4a00448238193036e398c04494971d5200540138d67133a1592013cea90216411c0ab8089032611b4093400b8112002a00acf251d52042c824839b08da469a008c15d0106004400a814123cd005600884630f1620b479280830a6614740ae904b028606dc0dc8e63206e065400a8d531d51005673180890326040c23190410242009c00082b301d2031400a876f088e1dec826840f0852092c809806d29f63ed2013c24d0482404c19f8fcc802b00dc731808904520134063803f0ede00543ac8155202609441268243209a022c3d38fcc802320b479280830a66410428e904b2086))))) (q (q (q (ReplayFast.packedGroup 6 0x2794a3e916900e208240e9839f020a433c10c856b158a2a942bf8e4c8433075406a8aa11a4108260e9839f1562003c58341d38412074c106c40b160d08260ea807101aa08242bf83e51ef908268678b7283a701c48678ac3156a15fc0e98a7b0746393455141d381aa433c55a865d00e215fc3988887100604148da916915650356a3e907b0d9e188c1d890cf04120e7c1a581d501ee0db42ad87210e8603547b187d70d222db468f40d58c460ec4104834b0ab61c841cf8743071219fc1b680f703aa11cc1d0959d030611f431490cf2762522c106885901aa3d343488c0303a50356a45836d03aa0ec410c85eb01aa1a341fd8d270a3508661d88052841b11f431486230dea55c45928d432b62180c2f742098c520ec431c87430e7d081e0ea9237022a3d9c38e8c888403079420c41f787660eec1094121ad561d1208bc1172c5e04820f5d0a70e9639443528710831743fc377818a801f27940f5913703ee0c440f5806d0f8215cc0f590cf0d9e0c4403686db056e28a42bf883f110a1ff4847908d001e150c8b4821883ef0c440f5806d000507ae07b831106da07ac1b181d50e863d920e1c1d50386075436781f72c2211320fbc6cf24da58441bd41eb862207ac0fb81d50402081c2b386cf2d3608242c8836d2b823d747b28bb702221c7405595e084130c44189420783aa0c441b18208840307ac100820703ed08261b683611ec9081e36781d50ae649b452f96cb15a62a342b5922c840307dc18881d5020a0d8c1b68f5521c20e1cbc641f786220db40f5820103aa07dc1b18f611eca3d542c0871f216630aa0fbc20106c65cac0fb420183d6172a0fbc3b70f9907ae1b181eb0b065ea20f5c1eb06c6041418881d504de07dc1b68f651ec20d843eb871f176e2e046a3948b136d07de0ea87aa83d731540f58a7b0ca20414637821304b631446048ab318762ad20f5c3630622075463781eb07421eaa0f5c10514ee099464a864314fa30242b58b6f14fd07a61d2800a81d703ac7aa414f829e1ee20f3c1c507d90796486856483c349b456741d386320f1a0e8cfa1034a3b3201ac035014a1e920dbc14b042506ce36b961082b30d7457440a182b202820d8d287060a2f8a0d4ce3b033a3d820ccc6bd010d005e36b8016832f1b5c18d867e832b32241c8818d8ab618ca0c5d1fb0ce211e484a8cad01e2526c780820082f3159c2b5856d231e12ca0b8c1d705163c420b2c5a90aca11fc019415796be1872021c675008505561918849166d054e2b692a910e64d720a2ce8f0b2a3a2a09ec6770d0218ca07cc33504a21ee2037c06f027a3dd2055d25101f23164055406f8d0a01bc0ab413d860a03f6081820b27de4452049c145006501be49a806f00ff1cd4005406f80fe24d400f830524f601bc37781e513323b0479d83471ecd01fe00f830529c6470a037c3050dae316c0b887a900fe01bc1828165073204f48db947702a901fe0b2890b060a0e64891813d00de243c1f391b70c66024c07e815300fe1ee20b8c165060a0e643428c930dae459c3a241658c4a514409541599e3e394c1578e56828b0514948413d82b204f40b48f74827b056409e88f88127024c23d853a80ff0c141cc91230dae0b140f090e92dc21bcc104890d00fd05663428157a8a21d120aad24f0a7501be182806f1afd05460a2840080df0c140b386d700de18c4135826902a204bc28483d082a3118c42c855880df0c140b384630dae01bc62d855880df01bcb83830524f605420a9c243047e0cd20a8c5050dae5a6c095406f83023f6cae283050732503c318826b1afe07dc097850927620f4403781c6829f09344c94147a0be095209fc033028e14dc200413d82c63dd209cc0fb190504ae3a2800a82530eac0054121877e334a08bc3bb0d5d044e93689f90ad227aa087c06d017d04365c18977199904261338c7705aa0b7a080c18d0316373207ec61f1f8503c694692791b3201dc68840efa7b20cca075d6491ed903a67bc8c6d1ef9039e3168a4081c303bc76e40cb8c8e0a9a063c41f03d502fe06390b3000606bc06486c1017e289436d8567019628642a3857b019b4a942cd40cb818e19b450f8003019206bc23c80bf144a15c450a930310e242148df8973020a179426d40c99446433c063c1af018b031c50a8a17017e2894001857f118222243a784e5018a28642a3859e818b03145118a17018e285405f8a25000615cc46088890e9e13942bf82190a86167a063c0c522d2288a062d26d035e285405f8a25142e195400140bf835e031c0018743144602fc50c80c9142e15e4360854723aa0312064c0c70e8603241d780cc819303240828be5019503360648105017e286424580028197031c0018743017e28641d4849c8193031c3a18a23017e286400f84ec807b43fc377803c818f031c05f8a19130a4f949588a130d5e287c01e8b65142d031e0d78105017e286409b835d06da031c50b85872059031e05f9095180e3b8205fd449000602fc50b80c7020a07542c08743144606bc0648a150ad25e8c98140c98cca4b8c8a88bc51ee1031e00f8a132ca21abc62f81ae817f02fc062d26d142902fe05f80c5142642cc2b3909502de11e4abe83b114464d3443890d71082031c4f38bf70d5d031e4158a12818b19b450f909523f655f433886f128d609ec9cf86210306) (ReplayFast.packedGroup 6 0x64415740218dde1bc43588021113a0a5c01a810f003e04145748ae700c615b438896290ca621dc8158ae4821f043c55440358de200d214bc19300420db4378829703230ef40ea804f9eca1cd47ab40218dde1bc435c819124f626641a0804f2582008439a82ef14a60754327404f86821ae40c8927b0de249b41bd856906a620ec43e8751009d0d4e37889ee86831bbc35c819124f62664378807f00160d0439a8b5925f22c3a0c8c6f1073a00d601a926d06f615a440d887d0ea2013c1a98b5b161e0d745ff404f85de27bc02792ea806b49b435c86f106f615a440d887d0ea221ec3c888770ffa4d5c0b782ab0dde0d5c1a9819116b62d6447d80a30d820d74b27836707e615342a5803486af1bc41bd8569103621f43a8804f2c46131a1a9c6f10ada33f443d87910682462c0b7926d20fe0dea1a0ccfd10fa1d4443c87ad10061bc4936837b2c7e46d45d48bb30032433454b433fa4da0dea03fd2c1073a01fa19bc6690c8e096c87b805b06190cd695782e7243108e617f80b88457306c19a8c1706ba08ac60f86ab04710cd660d8239066e2cb431e83350dae08ac60f86c10dce0efc95791772d0621e43ff86170f5a0adc85f4337866a08e4360822b183e11449884335979a08e419a8b2d215a0ffc43b43358c9a2f341158c1f04721b04369902b10ee2214387860d12b50ca61848700864715fc5d542798cc6190436996dd1886207caf79718815f085432d80ae845708e460d822b06f60c8c5598c150afa09e2115c2390cca305460d92e30762289c2b6822a8647289c11c8323182a15b4b28821318360eec115425d8de200640038c91212a55f412e817b037e0fc2191c23906f6306c3608c150646151c00c8c9104ba0d14454964e8647304411c837b183630542bc827982a6289a0fac6f111de10ac0fa842d1b62138212bc2570c7a09e4472431b9a1e4b02080c1011ae9068e0d18e3e82e305c400140b78c4a18ac05b9060863334943f38de6862f0acc1434121a0b63dc2007c00f0241044e00781128257003c0954015801e0052031c00f00c50c4e0078eb085eb003c28342ef801e281215fc00f057d0ba600788e285cb003c86e42e3801e3c4216fc00f1e650b5e0078d9685ab003c6af42c9801e3552163c00f17890b1600786048443003c11042bd801e56a215cc00f23c10ade00787448567003c1d542b1801e2f0a157c00f15d50aa60078bb4854f003c56f42a1801e2a7a14ec00f14e10a460078ca8851b003c582428b801e27e213dc00f14ad09c60078a3484d7003c5364269801e2932133c00f1611098e0078a7484c3003c64f4251801e2b02126c00f1605092e0078bc6848f003c5e54241801e329a11fc00f155d08f60078ad08473003c60e4237801e2d7211ac00f151508760078afc840f003c65241d3801e299a0e1c00f0751063e30796da830f2434174818682f33dc47b3819f1e0905c60c9821c8167003c0bc8170811f003c0598291011e357a0a7ccb1020904a60f0800f03ae0eec582856922e9049e00784a68217003c1d74101820239ec0c78dd481cf4b04aeb839d1af103560a7829e819324540cd87351931031633482ef04c502e600781288137042c6248126804f009c16b402187ba4b32007c0c501360084867800f06ee0ee406a806d1ac649b483d90e106a205bc36c80b90af61cbc4418889214e1d3c42080e7167e2d4c2a382a8817315cc06a864328a249b4010806d1ac65b2c06290cf038602e41bd80c9169902e601080d500da41ec1a8846924da358c007809b0772433c37985850172174a0e1c0d521c205bc936802100da358c062800f01360ee41bb857f230e220c44490a70e9e2104073c0f70e11035606a85730136003c1bb87290042433c2af8a4f0dce05bc32e8467136627a46b1810e81ab003c04d83770e5249b407340b986de1222007c0d5038650ec05f800f0042190c05c86af0136433c261933511161d442b98e0113ee071497541c381aa031404d90cf145228cc2bf8f2a81ef15acba340d5804201b4062809b219e0efc37380d522e64504bd9865d0af650ec61087ff0de6121a06ac88b0ea2221c401809b077e0314010806d0c861ca486785731ac62d1493683ed06ba08d459c91b5184d031604d90cf01aa0314611865d077e075c1ae908712b503162b1809b8042026c040809b01aa031462040d58042000c405806c818b026c1bb84948137026c4f290cf0ae6190c539800f19f2031204dc9e5013503262b580a5098a37949f3839727be1f442ca8e1a813715cc010806d0c862d146b18c050abe05bc93696cb0136313c60f835d0ad602946de965d1bc9026e20583b3046a15ac4d040218136075406a80c91efa15ccaba855f0aba11fc01086cf28fa316c96840c9813603dc0e990cf0b02160c06489fd192d03260e980f70b06160404d8207219e003c2358bee813703dc10381d3219e026c2be858117ce003c642409b83aa081c06a90cf0e163df40e180c9001e292c3678573013651f495990e10db21cd40b7838714e6197421941c3840e075407b947d01aa3df40e983590e3e09c47cd83870ad6070c9684235983608be1ad8c7a840f074c959874301ee075406a90cf21c215cc936947d1ac641ec9688c732d9618a47be8207043b16046e742198a8a3dea104c66903cb0794644856483a7)) (q (ReplayFast.packedGroup 6 0x19f4005800121ee0bd46f4833d1f1a03b401b80a6848300c424b815a8413056c01880d90e6a006c1ef8bf7020a32b423f842b021302fc0e282dc81b300c4323866501b20bb45fb8c51021211f41eb80cf03861bbc21541eb8816006a0adc01b0d5e0ed412c978f06f21f6443e926d2a8628fa06cc6af0cca4b8c018801b26c603642b390b32f1e2c8a06cc3b50c0e02fc0f588432f1e552c53595fd14c900c606c80310cca082412040d9856604aa018c2b30256006c10486af07c200640ad978f13ee0b9c01880d88483006c15980030482006c35783b505660064971806726c640d42bc8b2306ba280a104c23701720acc00183df0e6a04140ea8f710b02041400d8e9f03f602fc4fb8a4b0dae5a9c23c82090d8e190453242378566006c11b8241820a075444b4237ac36019c15980030036025411b90350af209a416d8a4a846f0ecc00d420783aa3dba0adc207053a056c1454207a4461f6443e8e4b2a9652dc5324155a15a21e443b88710f5a1efc86b82572881033619b958b05fd006e0018a3300360554138926d095a289a00dc0cd146e006c033825d019a28dc00d8c3103bb55f40a5822b09e61fec168923a82ab09c43608a32803728cc51480cd146e077413886c124da289c31d93030ad2117c43c887700ce200c3fe86f12ed2100cb27801b0a86316c18882c30a2503361388a33019a28a49368655144d033651982710e5249b4513930310e2421406685830af60414033866d0ffe45cc1d88cd708f246141fc868902a9033651986db0e524d5439591bf0cbe1ffc357823700ce081c51985470db609c43608569019908de1bf8db90209081e936822a82eb586c3574159a15a06ba0a9c6d7022104fe52a812982a609540a9813f0252007c0a9412982a601b4619825502b22eccbb3812882b3054c12a8c3300da04fc094887121ae054c909849716b5054e0eb8ae9040e2ecc0ba8c850b02054c61996370fb221f485b81290385054e1038bb30446054c0ac8882840f0cfc1488ae90c7608dc6198207190a139492288091066142a11bcd5b2da5081e0ba8bb315d20a440eb856d17ca4d245ad417582ea081c655822380424c92103c29103ae15b40ba82650e5232440a98be916b505d65748c3303ae05d45ad8c0f06f60a4431d8d5b2c6d05d6a75833e82b31d2c148926d2a860dea0a9cae928a632aa09fc2910ada32ac09f88d3186504fe03682910ada04fc441874b258a20ec651883d16b504fe1828cab22fe5a545d94129852215b441d92c5269a2d6c65190b106f501463698a108063180c13c402f80a21cfc0388741001e1ac435c8021005e0abc5748159156e317c1d9977f0d822a5c80d85432d4e574c5408ccb01d100be038802f051a09441ae83b30a8e414c58e901a805f04049b18071005e2afc0a98104805f0b6c58083b30842413c21e929b087641f4015802f006201ec03e9395027e088c7dd410195ba0a9c0808ad480a31cfc0388741001e0084028857915ba0a9c080c2db156901461578ae902b22adc360978a809f0c2418381df07fa0e9a010c05103ae0084378800304aa007409b81d506ba0ef4027945f1d9a1cd4761407f951204a454e4051803e0144010807f0a8e05d2028c02100fe040402881918ada4e24bc041758de20754082817525fe1d8203fd26d00a209dc03f823703221cd408085670e2221ec3c880210de2007c1a581d502de09fc13041918cca159c8d4800b128649b41d883dd070e15940ea86230c32090203fc2770ace040402886ef040e064438881d500fe21f41b681af038a1d442038f652c461cd454e8571019d081e01086f1003e075408282070afa0d2c39a8fa084ef0084378827704f6007c103855e84f701442b6819103aa01fc1b681c51ebd09de02882370ada040401086f10e2221ec3c8801f0abe15740ea827f02de11cc130ca8920fe2b3a11bc10100a2008437786f10d7229ac4fb92af10f21ecc44086af26ae007c103410180a2008437786c104c208dc936810114d628fc2b4934d10f2202485984c11495040602886c124da098411b80210de215b4080959d003e075413f82931bc9053ea4b8d130a2d040608087350695040613082370de246a4936894307ba07547a893d71eea0b8497f93ab0b7e0e1c080814e84c3014436086c900fe06ba11bc56700a21b0435c86b10cca49b400f81d5046e4d5c16c834b0aca31fc1d886232d9209044fb91750d5d09061478a8922ea2a7211bc0510d8249b400f81d50d8e008437786f10ab6081c13f8acf16022a2457d83250c8230dc54e420783aa09fc082405180421bbc37880510afa15e400f81d5020a0a34153835d0a8e2f9411a8945133608f40528ddb163a378a028c0210de2081c39a801f03aa3df411b85471f2e2c7497f8050846f0ef4146420792860f745c441758d6204142be81371dfa05d47cb419187ba4b04036410f84ee4394b904035855e2a5c57481591119008601086f124da0dec00182610726075a010c6ef0de20084148824106ba00d400f82af077a07540279395021e08dc41e92c1040e557c39a85f51f45043e3788021052200d400f82af077a0d7437781d5009e2c7412086b90d62588c3f187e10f661ff444092810552081c1ed927b25460c9c074868b07f500d63788021006a01b413d403586da1bc4010829106ba) (q (ReplayFast.packedGroup 6 0x5e60d281a282eb4e7c0ee40c580fa0312047d0c1011d023612e808c828b0b7c0114137833a2402086c193021904a69648416824f005c6a041118a06044208cc65d21b504060a28e8881b7036c0e4866525c61d04a4b86b90202057c9c3836d272a338c03441018cca1d0435c80db03924b8ca4b8835222a056a06dc17900e2250c06d800f25fe517c48280e98d220a1a06dd09502f2072406bc665005d02b637893f2810f02b45d34057843206b200ec01d003624141b680571ece5244ac9830505763b041a38f3a8047008c1334057803a3d9c482808700ae14b41b640879ece3d2c48280871bba007408c80db0aa6035c71e8647037a245a06dc9051e9637740af827525123cd206bc5531c7a06f404ac0370469021e0c9928702f1015e1ca801a803b24141b6800b120a003c00e8cdb17e900764828f4b00160adc0078b1d1eda5ae40108f710622377476085a70a4a00745c18e850656015c79a827503a5008e0118021051a24d411f83630dc20bec11182bd213a1f843e48371024e0d22011d26d020a021c2a18023051a0754174823d04a201c4332809509c61a14348868b0b4220c441787fd214e035c0e182b326225d3c10e40d79ede14145f68e851bba42040c4823510564cb41504095810e150c14681d505d208f403880951ede3dac28084e52c96591c053409584a20acc1ae83b307da1f843ef87fd214e1a7c91185f30b5a0a82043c023051a07541288071010e0a1c0e1835d07660f3c0748735032d021e03882e9004607541468087195a08f4332868b17da02547b680eb2102151c11a82af135e4e3437b40958d161a440e182b30dae4c44a5a851927260cbc20c8d17031d021e65681d5040e3d8c2af855d03860acc3489067010e3692011c665233a0abc038802303aa2ebc1464023a34a19948ce86ef128632b45ea8095031611e4011859704720b4433c409585c208f403880a72eee139404a40a781ae2b740538aa7054e49b403140a781b60a9c36b830518b6029a06bc0db01ae008456e82a715aa036c03889350251035e57083bf01ad036e06d810082532a9c84788610e9649b48498ac481b72ad41d980db15c21bc455a82a702522a9c47782f9036625e456e856702de1b0494b4129854e22b43ef909d15b9036e1538ab500e249b45e08ac481af01c41538ad503561b94936872f158a220c31d881c814f16f4570409583aa3e4a020c1d11efd00de0ea80950082029c01b4041812a01049368b4b16f6424c43e8751219a2dea01bc095006e2da41e281d72b024332063c2b3126a042a04ac037151a0efc04a40af821604aa04acc47151100de01b80418082025400d856d015e031c9ae8a88818f0254057909910fa1d441f6835d151102be0208095056607547b88cad0036219405c8581077a3d9c88183e10e6a02bc36b835103ca18d4a13887121ae58dc0a58b2f0456127c06b842a815f02bc58d81fb035d02be6598e86812b075404a831102160d7a04ac021012a24d453c40958082075405780d90216025458f40af80820754010867108f254ec111909503060e1c06d838f1ee218d42be8273017e2c2c590942718b619b443c8815164e211c0634041826e010415983e102e9010609b8021008201c40ea8b3d015e54ec84a8387025102be0388b1100822d540108b4f21e202bc2c3879316c61f2438d866b0662075a0bacb1100e207541e08f66826f01c40ea804104462d5409b83bd00062ccc1598f672cca04a666a8ec0806f020400f815b006e006400f82b3003619940ba874126c6074c094943302ae43a414d415782ba055a0e9c2b32cba2c747b38f6d076642420bac01f017200dc00d82b300321cd40ba965d163a4e1c9ca831724da13f20bac129036a1092094cf711eaa0d74094857916a500de00f803705661bc41a8855d12f20c4428e81932d720b040da81bf0a0a3a145c18ec0806f007c036803682b701b400d41098216002a076c1d51f3903660108934814f1ca415b8c3c8117088425140678c8e1a1418b401b806e022c13480d9053a006c0018109017e070c1b1815b00ce029c07696510d5e216c44987d306e209aa0adc57928f50426084803701b20a7400d815b00ce029c37886d70cfe25e417c811d060e0d441ae86470cca0cb45fb8c4b06061abc4ae81d311e209aa0adc003021200dc045826901b20a7400d85470dbe15e40ad826b02ea074c36181eb0be657ec108830107660d74ae5978083d700dc14e800302ea074c36185470dbe1bec084808b01b209a42bc815b04d61bbc0f5801a8403191c100832c83d72184853835117ee1abcb85856482eb00dc14e808b04d204242a3857902b609ac301931082b71b7c2ea81d3262217cc43683c9108e1a8c43341098212036401b828b053a006ca1e82e70d5e0f7c11b410980060acc01b808b04d203b608281d5012b16047b8408b81b200dc14e801b01160a2c00c84110209022e06c8037053a006c076810506ba025435786470116224c13540ed81da096c64840ed80360edc0c980d9006e0a7400181d507c20d74abe8f5700ce2c742a38f7881b300dc18940a787620ed40ba40378006006c01b81eb14e6029c35782590cbe5012053c03703d6006c539803118a22f0411740378062056c176825b0cca191c137801b048204140ea81090dae2fe4648820901b2) (ReplayFast.packedGroup 6 0x1e00c800703e90186342806109964e6463e40638f6e1ed43cc80131cfe4e0473e4061963a0adc39a836d0dae1a14a9384f70492425407f851880af0f340e4800e8097056c0ea804a80ab003c1d680610b4d0146007809905a249c4af3404b86da070c0e28f54806b1a0c0134031a46e5de401881a500c236b47644031887248da017c1991fca56ca011c179034e38aa007c0230062015c0078035035e01c40178ab1020a0c8c025402f80e200c401a81af004607140178a8f077604142b683ed21a64d7201ac05700a2008401a8023020a5ae41d880711d0e434c84e405180620db41aa8050806b00c41b68355006a1ca4028c2b703aa3d9201ac00f00ae008c5838665005e2a7401a863b14122b3a01ac03100460624032870e805f088c02b400f8062008c0c4809502b221dc3df800f035e01541aa82fb0a1a1e7c0f78afb0c063b5a007c063001e00bc0118031012a05644389085006a029c02888c100e1014604a802f00c6003c03f80230062056443b87bf15da0274379805115fd00d6011803102b221dc3fe89112f4217cc99f803500ff008c018815910ee1ff4847807080c700bc01180310b7a2ac2017c02f012a015c01880230312018c06b83b107b602945474063812a003c04f818300ad00be011809500e200c40ac887700fe00bc007809f2afa00d602b8023006a09943fd8062813f008c0188159013e21da017c031004606240178aa902ea55f454783b1014b071419a407f8ffa00c40118189038a22e202bc031005e008c5518abf06c6032c55b86df00ae0254237854700e1015e0178057158601fc15580a4819700bc02b8ac300fe0aac0528023005e2afc02b8ac300fe052c115928f26ba21dc0188aa3001e586c04fc3b106e101fe0178057158619940188aa3157e0d8c0118189042601c403f80950f620cd443b83b10ffa423c9718ab680ff49b4038807f0be600bc109803115462afc1b18023031208ac162863b2606104c258887910ee1a9c35486df0dba150c40187bf062a2adc3ff81ef28b2029c33090d111d2027c12981c3019501fe01780710426015c561803115462afc1b18023031201fc43c887710fa20243df87fd0ea2423c55b81231576168cb1487ff2e2e5954330841f24da08ac474821b055a0ad41f5407f805e2afc011923126ba2aec93182c480af00c4394818a80972f9405340318096008c0178031157e16f4561404b806200bc55f804b0cca008ca5b887d0ea2015c10b812880af012c01194b710ee1ff43608071005e00c4bc08ab6809700c401780230c6e18ec31e8abb045642c404a4031a4da0364018810505d200fe15b80ec80631b5c0118057007e0c14025931b02560e7402a926d0b7a008c2b38095107621e4401810500e22b4c7a48479006100fe01f82b700ae159c378802f00462afc9ae835d0cca21f43a08751299500fe02b807f0de200fa03fc3e50c724a8a02bc02f00ae2adc0388105004601fc55f40a5836e084c612822a80ff1b040c8405781b2015c1ce812a80af008c2b38095107621ec3a781d500e2041415b8fa100ae11e44cd86d11bd200c405282932e920dea018c0230ace20ec43d8791020a01fc569402f804600bc0aa83b32efa1f7c0f3402f82aa00c404a8023005e193496d82052622041420185f32efa2184a2580cd028a2e5a066d0b1159d00be0aa80232e4a0834011819d0de200bc57d82db15c900be011815506020ecc31b929902de4254011923110f247f4018809506ee19940178735019a0f820cec1050046055418083b306a201c42b691cb252d0556011818900461b043638031012a2bec01186c1216204140aa8b97159d055696d8403040a193401186c1159e051643890d72392184c2b7887d0ea221c486b887910060ecc8e482530c36124404f91b9054504a6abe802e80ff472c83f4031804600c42b396a5107500c6038826f06ee008c01882b303aa219202ac071004602545808055157e5a9441d856903c1015604a802300e201fc583810519fa21c48428f76801f003c0948023012a1b2402a807f844601fa094c311015d0156b538abe801f003c0118095215a21dc3df83ff013a2be2007c0950622003c0f48023215a21dc3fe86dd2f4217cc1b1846f2c5221c486b87bf0d9201c415b85470cca01540918abb28820ec497141239dae1b4c0f78c5b05f20c5202ac023156e2b942e78154801f008c04a90ad10ee1ff436e97a10be60d8c237962910f2003c038854715ca048c9318ed708060dec0f7856904fa0412007c3110212008c15b800f0e6e015403140f7ab46448493b4023a4da03dc11f835500460efc03896b71c9a09342bd857f033903de082823d028a008c03882e9025208d40d0874f0f2203dc83f898d014d068601183bf0fca0fb41ae828c826b195c1ae88850ffa1f244438847077e1b9c2c4834f22e21a9409a841f0342593a0cec0a70cda0aba0c7c66517ee3344be241898d8206220c5c1c30255062636481ae82b31ec40ac4005800a1abc0c4801f17922efc360856d0e2221f43a88217127d06265dc81890d5e062c58a81d7000a33f443890852e7a425c5d6418b8b7a00120c4c6af259201b2002c005003e092c154824704aa15ec2a382b720ea4fa47d04005800a092c1ae9183048e0efc18286d726365adc158418380425ae2089c1130005)))) (q (q (ReplayFast.packedGroup 6 0xc2400387410aba14148d28017009a020402480e9002e049c7f28286809b199464497af16a20f843438d1880934694332831700ce324c6258c892a1a3f12023c007008e1b5c33f8309060e0d4449a83110cca146c28c85710e82469442e804905c24fcc9d3804d04de191c5fb832d032a552410f80811a960a14307804f1ec238ec7418ebf0326043425a85790eee1df42f3879b2ae637ac9c08df2809f013c1a18e7f021a12d43bb85e70e4a375c71b857913fd013e75e8cdf19f608b4054806305d5013621384708093199449a83510dae19fc023851b0a321d048d2885d000e1f2c2ab8049084e0ccc7aa8ec113863522024c6650a3a0c1c18487410dae0c443238bf704020134179818f065a312c4ae913b011a33bc66f826f19f601245f98d4b050a018c0278ebd01520baa027c10d1b510126741810d1d7d001e02386d70cfe0d4449a8665032e0c7418f851b0a3215c4b2e816d0aca1d0442e8d5701de4e1ca7e8243274e001c7b48f4b00ba3dca003c0072eed011e1a8856506a219940238049027a1ce2024c66506a2011c31986d70cfe013c22a91a519260d4402b80490aba1404b0e405783aa06d4b5c40498c8e031c49a86d70cfe013cace868706a233c4b5c855d19aa143c2808dcb041e3b047b98f4b1ed6019c7b684ab009208ec23b40478dae19fc027845506120c1c3328625013200cc2068057008e43fcb94404780e21b5c33f8309060e0264019840d0c4a013c1a889350622199464496b90aba064ca8681c1010206d40df850f0a02089c136853d008e3f9405b40479fda1994394807f0d2213f49c38cdf046209bc38980471faa3e2427787251d8a34c43aa813f104a03ac2c782851b12004c37c407fa0c207cc14340578dae19fc027845500e20c241838099006610343128351126a0c443328b2b00ae09b413791a50d1a1a2c9a1955f0c1601d403c822903b6320c64496b90aba049c67881c1010206fc2808cfb0072011c0808f8300261d5202bc6d70cfe0c2449a866500ad01c631286d70cfe0c2418389350cca4ff402bd50d1911013e02782450809010e02b802d0aca24fc23f847d00960ca4019807100f605a40b1804280e300b40e78cc900ad00de01b828a80d700440844065856643dc1f040458d6a1b5c0228398805b159403581d5005a01c403286f7056d019603881d5005a01940258979056d01c60ea802d08f2003c038806501ba012c0cd80c907c901c60ea802d08f218a431185a9001e015c48a87ed0e06038c1698121057e01c49ab82b680e311fc318862300960acc1519557065e1022035c47f08f201fc035800f05c24bcc21b406b80e225e40ea82b7005b00b4035807f80ca054c025406b9b36003a016c00f1b363dd403f8065023600b4239847f286201ac05a938705ad01ae82f80c2805b11e4928802c80cb157c088847908e618a4311800f05b201ac1ce80d903aa54ac30c828f00060194016905e80ff16a423f803328624a140a191ed00f6010c038c04b00d70b64022c0110215010e23f86d703be0ce44c58518805b11cc0078f8d23ce24540a184731f1a003c8f3891500860524a18812509fa01d42af802d02360444035868b056e1bc402285e9009657bc111821e808711cc7c681490c4618c4314805b08e63e348f394310eba28bc038952b057e1bc40228043018d01c6147800e80d7003c2398f8d23ce24543148149233a05c47d0406586961c0c2b292511e7101863158631258607c426b40438022012a011c02302f23b0a01ac1f71a161654257402f87be1522008c011005e24fa008c02f006a0db40e28061001e00440ea80428023097c0308035038a0db40178065001e0044035819f1e061d4c111807080d7097c0308035038a0db4017806500223d5a032c00f00ca01ac7ab81a71c7501ae4168fb325bd019607081a7034a38ba021c6271ead00be01a836d038a00bca4e8065001e01ac66380432bbd01ae032800f006a00bca4e836d038a0754af04065806a00bca4e836d038a01841bb819300da007c043807f036a058c0998107056e3c7472f8ee1011205cc3c6878f0f0a1dc409b90231fb640a4292806a805f01940178087837601fe00f803506da0714038c2b71ec901be04b84cb1f7100be032806f005e00d41b681c5003e064c1bb82b71e3a3a8472f80891eca06e46b6809a80cb00bc01a836d038a003c0ea8065006a0db40e2825f03aa3d9415b890f0c8e0cb4111847901c500be01781c1008500be01a82c700de0fbc0078035058e0db40e2825f00060754af093d5079e00bc5d386911ec901be01a836d038a01b40ea806f058e3d52037c00f218a1fb4032c1a91e0501860308065003e0ada032c03506da0714816406183aa00d41b681c51ec1010e1c387ed010d00d6964834c804f191c2464007800e009c007803d07c6010c01a8683085d010e0038027001e00f411c83e2806b001c05c4027800e064c58c8d85032600d40c98b19000e366c0c984f9000e4a3417f82c90015001e15b873509f21a14348867b09e60db400392e9004e003c15b836d0e6a065c1b692e900320c740be829e804f1b5c0c98027122a2434644838700dd001e1b682b70d0a001c037801f070e05dc00780ab1229001e03c836d0dae0adc39a86850cf60184003800f07c2009c02180c507e22c6448a811d18b5) (q (ReplayFast.packedGroup 6 0x1ff44528213056e512c2f982388033417c28293d6802758bc17a4009980e4d82001c009000e098c001800f07aa000c01680070006008415b81d500324a8a001c01b0012001c1318013060a5a54357909700420a2c00182690afe4cd4445875105ce233414e40138042042c05f80130d5e0604b1840138012001c131802104660a2a004c0090036008c0018011002615ec00e811313ee425c29089ec803b18f400e86c10006008c009857b0dce006c84b926d149628fc2b48118803b000c01180130af6006c39482b7002e0c1437396950d5e197ca3740138046000c009801b00221b9c09f89ef0d8218f445e90971485004e00980090036008c0c08c69168603cc3578045263645fc00889f513ee085409a401380461b9c1df863d0012006c2f28c6908d21abc35083c28013006c00880370046003c1e287290026000c09592a3003a160c1c283e7001232545258b8b147d008e0118007004a022c01f40258046001c00785671a5629ca011c0130036261401186c114e5008e00d89850046039c4fd830503025a5408b86af09520cd2011c01b0022001c05740218022006a00ed09708b6003a00cc2c91ee9005e035804a802b33a44df869a80270adc003c665000e008437886ef00261cd4936801507be00f40258255002e02b417093e92eee33649eb82f70a02191c96d94d90d25005e00386f1002a0954010804b00261cd401e83df24da1bbc35c801700f601e47c681310b72417c8e18085135a0ce200bc00700421bc400a801b00261cd401e83df24da1bbc00b85650c4619f400c93e702ee0e5c89485b88033051c0378bd1038d005e00980070e6a00543788255002e0084025803d07be49b43778cd50ab605fc0da817b028e3f9400c8023003a26444cc81852db60b22011c6b10d1e53f448586890b8a034ca19828105910076332801d08ca5c3405c401d809610ec1c095570171006622e84fd00ea4e1c9f840178abe06d47a84015800e004c39a86f100421ac43328015002e052400c855f0aba145c3118115191100661f0800f009632b401681d50ab62fdc16495e72f5e0b2c63e8b712725005e00a80070042004c1f0926d0d6201ec00b804b195a00b40ea81310ab614645fb841d05921904028832c802f01cc03d800724da1bc401086b12166157c28b84fd0262252c08a8046802b003c003801324da1cd437786f100421ae4358866525e64bfc1708b1d002a059c00b90b30abe157428d977724e63c649a195e10672071200bc04b005a445419c855b05320b2200ad59f0b623c642ae85050096019488a40138026454484a800700421bc400d80170dde1ae4358802d0aca0204318847f002a0b5406782cf292e00640e5956d00de037c170831880334fa49f3965d072e057428c82f306724d0c8374015805a036c9f381772cba470c0ab813115e5004e0038021002600540ea8054802b004c4a18017000e1bc435c817b00320054a4b815f2229006600386b900421bc43778017004a15c42ad80310026008c0bd808102fe250c0e6956d00320cec88a8b1d00ce0cb4069801c803355b404086ef00421ae433281310a0a143c033832d00661ee407c80d507a601f403a8697003213f2019c0d303c60f4440083170d2e07fca4f4023810219949f48b7727ce03040bb965d01fa470c30587b909ba04c4287951121d210ec03489470462039401a90351dd2058481c80a11cc24c6481f4013806200944a1855b0ae2005c00386ef0de2008435c8665084e191c06781f30532312c011817b0066004c9f381772cba182c19c820b222500ce00a949702be0ce2009c0250ab619944a180070042109c14c85710dde033c32386b9051201646258023059a02040c9822703e609bc01886f10036005c18886b10e5207340198049067200e49c39395163a557cb4387130a3212dc1fe8adb147a01347628f8906f6163c41288230eb2004c0518dc6809b3d047bc83471d8d012615c805280673df43328943084e0a640f980330572368a019c339163a3e5c05885471d1e0434765402380421bc4377800f24e257c40ea80f1004500c601289430ab615c400380210de21bbc332864118960cb4018800f24e257c40ea80f700aa109c06780610047008ca424031804a156c320832d0cca312c00b80070dde1bc401086b90d6205ec18182b3003200c410181fd0066024c9f68150806303e41fd4025802e001c37786f100421ae435886652aea0094320926d00620b342ae81fd0c620fec0f680f90c12089424b82b28063006c0078c89022a145c5e982e1190600c2012d57524da005c00386b1004a145c09785130de2008420e94b527ce011e7b1825512d5009600386b10de2053c8598021002e19949f482e124da1574aba8def2eee188c69387a1025e3224040968905ea3dac6a68f70802f001c010804a800f19943a080070da619fc3208665002e012c1a8830706120cb4181802504da54340f24025800e1904332801700960d4419686d30cfe026414a40178da619fc320893500220a0c185838d004a02f2003c0070cca1d04025801f005a075416381c50f55001e1a8856500ae001c36b8351126a199402380170e8215749368505197201340248187001d012636b867f060e19943a09127002e0c241a88935010254dc0248075274e049a026c935008e19941a886d70cfe) (ReplayFast.packedGroup 4 0x4cb6a82a3064207e410281650b52047c09d81411f7a170c75d85588027000432391972b7618cc003800500b600c2006c007000200b403695d7232e1fec0068669054a008a006d19717f10016000802d00da575c1768007000236cc011884f011e3d9a000c035232e0044009810b05660b541828007000a50249b880fb2b1a00ec35b84810c8a1feca778019005600a40488663044e33fc2b0952b001a1294068969727a6076c09680bb1ae6000454a8913029a0bf2002c0350566001c0858305232e0b540098011005a0adcb2e81772b4a06e40dd8eb317b6105400280011c5238c40138bdf27d2147408640138022001c00991970022005404185c0802b502401a810b05660c14008802d003e39ccad282b7002a4e3419c8bdd136100d6003812a804700441f1884f1625006667482f680270adc90f4011805a157c282806d006a001c14a85650046143c31186290b9a0adc009814700323ce434982f10036093c30580112b4a01dc17b40138aca11fc318909500da0a542af805f1eea0cbc00981ed1f72043c0e382f1292d00d60b19129041600ce003856500630adc79c4013802601b2013c52502190096427910c804704bc0b2402183b20076323830f2192009a00dc0070166001c0eb82e31e36158c0eb86c1000e49b411587f310ee))) (q (ReplayFast.packedGroup 3 0x1c58e82b70172001400085bf1eea0b941a280098ab62fdc0124005800a002431c82b71efd00261f28005856e000400283870015001600b800f000a22c402087ed1ba500160008f7507164b0418286d7001e22c4020943127aa1d4c00481b1236e14dc3348c9500f601e42ad818d0a3219040a8841c80034544000800503aa01b418d800d000e0f8c0089129261205740214011800200148cb8c91072e00ca006c00118a200140ea806d0dae465c334800105da4f9c5fb8647002204e41518205286a00349208518801b0004176800503aa2fdc07a8103005e00c2002c005005a01b436b80010c8e465c008800d2b76) (q (ReplayFast.packedGroup 2 0x2c004816300964f9c0bb82b7041644a401080b880170adc0008009105a03040ea80b9036a474c42790571d5641540138ef68013000400382b7003602e400580091ea1002e00382b701663e7400382b7001a3dd400580b900961b5c00080251fca0c3417f832103fe081498d94d8801b02e487b80248017) (ReplayFast.packedGroup 1 0x180090002060400580070009002e000800903020752004c0070012012c005816b1fb64f9c0bb82b722524f4c00e80b88017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37175 : (runProg 6 (evenMask 217) (s37175,get4 s37175 0) p37175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h91 h96 h106 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s37175 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R Z7684 u64 64),(R u1 Z4 1)⟩,⟨Z903,(R Z4772 u78 78),Z903,Z903⟩,⟨(R Z1706 u105 105),(R Z5402 u112 112),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2692 u56 56),Z6835,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z176 1),Z3881,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,Z4912,Z1104,Z1104⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u120 Z2896 120),(R Z7070 u16 16),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4165,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5048 u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u106 Z2173 106),(R Z6098 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3077 u64 64),(R Z7295 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4526 u112 112),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1473,Z5196,Z1473,Z1473⟩,⟨Z2410,(R Z6530 u64 64),Z2410,Z2410⟩,⟨Z3422,(R Z7468 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3732,Z7713,(R u65 Z24 65)⟩,⟨Z966,(R (R Z4796 u78 78) u124 124),Z966,Z966⟩,⟨Z1782,Z5533,Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z6880 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z242,(R Z4008 u78 78),Z242,Z242⟩,⟨Z1124,Z4936,Z1124,Z1124⟩,⟨Z1965,(R Z5801 u112 112),Z1965,Z1965⟩,⟨(R u57 Z2916 57),(R Z7127 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z440,Z4220,Z440,Z440⟩,⟨Z1319,Z5079,Z1319,Z1319⟩,⟨Z2193,Z6250,Z2193,Z2193⟩,⟨(R Z3205 u125 125),(R Z7356 u30 30),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z722,(R (R Z4664 u112 112) u124 124),Z722,Z722⟩,⟨Z1535,(R Z5251 u112 112),Z1535,Z1535⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6626 u64 64),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3498,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R (R Z7753 u30 30) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4848 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5571 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6940 u16 16),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,⟨Z1157,Z4977,Z1157,Z1157⟩,⟨Z1998,(R Z5861 u124 124),Z1998,Z1998⟩,⟨(R u57 Z2947 57),(R (R Z7192 u16 16) u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z532,(R Z4302 u124 124),Z532,Z532⟩,⟨(R u27 Z1347 27),Z5129,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R Z2241 u105 105) u111 111),Z6354,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7418 u16 16),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z745,(R Z4724 u124 124),Z745,Z745⟩,⟨(R u32 Z1561 32),Z5302,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2601,(R Z6710 u64 64),Z2601,Z2601⟩,⟨Z3568,(R Z7578 u30 30),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,Z7819,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z5675,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),(R (R Z6998 u30 30) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z332,(R Z4112 u124 124),Z332,Z332⟩,⟨Z1180,Z5011,Z1180,Z1180⟩,⟨(R Z2029 u111 111),Z6002,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7247 u64 64),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4414,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1406 32),(R Z5172 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6453 u30 30),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3372,(R (R Z7441 u16 16) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R Z4749 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5360 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2648,(R Z6787 u16 16),Z2648,Z2648⟩,⟨Z3616,(R Z7643 u30 30),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3684,(R Z7689 u30 30),(R u1 Z10 1)⟩,⟨Z913,(R Z4778 u78 78),Z913,Z913⟩,⟨(R Z1736 u42 42),Z5411,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2705 120),(R Z6843 u30 30),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,(R Z4918 u124 124),Z1110,Z1110⟩,⟨Z1942,Z5724,Z1942,Z1942⟩,⟨(R u120 Z2901 120),(R Z7076 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5056,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2177 106),Z6170,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7301 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,(R Z4544 u124 124),Z657,Z657⟩,⟨Z1479,(R Z5205 u124 124),Z1479,Z1479⟩,⟨Z2420,(R Z6553 u30 30),Z2420,Z2420⟩,⟨Z3430,(R Z7472 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7726 u64 64),(R u65 Z29 65)⟩,⟨Z970,(R Z4815 u78 78),Z970,Z970⟩,⟨Z1790,Z5540,Z1790,Z1790⟩,⟨(R u117 Z2744 117),(R Z6900 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z250,(R Z4026 u78 78),Z250,Z250⟩,⟨Z1128,Z4943,Z1128,Z1128⟩,⟨Z1970,(R Z5814 u124 124),Z1970,Z1970⟩,⟨(R u57 Z2922 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4244 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1326,(R Z5085 u124 124),Z1326,Z1326⟩,⟨Z2202,(R Z6302 u16 16),Z2202,Z2202⟩,⟨Z3211,(R Z7391 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z728 u16 16),(R Z4672 u112 112),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5259,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6642 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R Z7502 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,(R (R Z7765 u30 30) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4854 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5579,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),(R Z6944 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,Z4078,Z304,Z304⟩,⟨Z1162,(R Z4995 u112 112),Z1162,Z1162⟩,⟨Z2004,Z5868,Z2004,Z2004⟩,⟨(R u57 Z2953 57),(R Z7198 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4310,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u27 Z1363 27),Z5136,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2249,(R Z6398 u64 64),Z2249,Z2249⟩,⟨Z3325,(R Z7423 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z754 u111 111),Z4732,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u27 Z1565 27),(R Z5311 u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2609,Z6734,Z2609,Z2609⟩,⟨Z3575,(R Z7587 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R Z7826 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z4893 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5687 u112 112),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7018,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4118,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1196 32),(R Z5026 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2039,Z6022,Z2039,Z2039⟩,⟨(R u57 Z3013 57),(R (R Z7254 u30 30) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4470,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1413 32),(R Z5177 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2362,Z6466,Z2362,Z2362⟩,⟨Z3380,(R (R Z7445 u16 16) u30 30),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),(R Z4754 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1611 32),(R Z5366 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2659,(R (R Z6792 u16 16) u64 64),Z2659,Z2659⟩,⟨Z3620,(R Z7647 u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R (R Z7694 u30 30) u111 111),(R u1 Z14 1)⟩,⟨Z917,(R Z4783 u78 78),Z917,Z917⟩,⟨Z1744,Z5521,Z1744,Z1744⟩,⟨(R u53 Z2723 53),(R Z6853 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3980 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,Z4923,Z1116,Z1116⟩,⟨Z1949,(R Z5737 u112 112),Z1949,Z1949⟩,⟨(R u120 Z2905 120),(R (R Z7081 u16 16) u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4183,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1288,(R Z5066 u112 112),Z1288,Z1288⟩,⟨(R u106 Z2181 106),Z6198,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4598,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1487,Z5226,Z1487,Z1487⟩,⟨Z2455,(R Z6589 u111 111),Z2455,Z2455⟩,⟨Z3456,(R (R Z7476 u16 16) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7736 u30 30),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z4821 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R Z6916 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,(R Z4042 u78 78),Z264,Z264⟩,⟨Z1135,Z4951,Z1135,Z1135⟩,⟨Z1974,(R Z5842 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2930 121),(R Z7169 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4252,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1334,Z5106,Z1334,Z1334⟩,⟨Z2223,(R Z6318 u16 16),Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R Z7399 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z732,Z4690,Z732,Z732⟩,⟨Z1553,(R Z5278 u112 112),Z1553,Z1553⟩,⟨Z2575,Z6674,Z2575,Z2575⟩,⟨Z3538,Z7517,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R Z7784 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5586,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2788 117),Z6964,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z316,(R Z4093 u112 112),Z316,Z316⟩,⟨Z1169,Z5000,Z1169,Z1169⟩,⟨Z2013,Z5966,Z2013,Z2013⟩,⟨(R u121 Z2979 121),Z7218,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4378,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1367 27),Z5142,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2266 u42 42),Z6414,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3339,(R (R Z7431 u16 16) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4737 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u27 Z1570 27),Z5331,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2620,Z6753,Z2620,Z2620⟩,⟨Z3591,Z7600,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R Z7839 u64 64),(R u68 Z167 68)⟩,⟨Z1079,(R (R Z4901 u78 78) u124 124),Z1079,Z1079⟩,⟨(R u117 Z1903 117),(R Z5692 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),(R Z7031 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4134,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1218 120),(R Z5037 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2054 u56 56),Z6038,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3037 121),Z7260,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z602,Z4496,Z602,Z602⟩,⟨(R (R Z1444 u91 91) u124 124),Z5182,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6493 u30 30),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3386,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z882,(R (R Z4761 u78 78) u112 112),Z882,Z882⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5383 u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2665,(R Z6805 u64 64),Z2665,Z2665⟩,⟨Z3637,(R (R Z7651 u30 30) u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7701,(R u65 Z20 65)⟩,⟨Z944,(R Z4790 u78 78),Z944,Z944⟩,⟨(R u106 Z1752 106),Z5527,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2732 53),(R Z6873 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3988 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1120,(R Z4930 u112 112),Z1120,Z1120⟩,⟨Z1961,Z5752,Z1961,Z1961⟩,⟨(R u120 Z2909 120),(R Z7108 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4198,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1313 u30 30),Z5072,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6222 u111 111),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3197,(R Z7343 u30 30),Z3197,Z3197⟩⟩,⟨⟨Z718,(R Z4650 u112 112),Z718,Z718⟩,⟨(R Z1498 u125 125),(R Z5232 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2475 u64 64),Z6606,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3491,(R (R Z7482 u16 16) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3764,(R (R Z7745 u30 30) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4840 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5566 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2760 53),(R Z6934 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4050,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1151,(R Z4972 u112 112),Z1151,Z1151⟩,⟨Z1982,(R (R Z5850 u112 112) u124 124),Z1982,Z1982⟩,⟨(R u121 Z2938 121),(R Z7188 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z515,Z4278,Z515,Z515⟩,⟨Z1338,(R Z5112 u124 124),Z1338,Z1338⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z6334 u16 16),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7412 u16 16),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z737,Z4704,Z737,Z737⟩,⟨(R u32 Z1557 32),(R Z5292 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,(R Z6690 u111 111),Z2585,Z2585⟩,⟨Z3550,(R Z7568 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R Z7802 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z4875 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z5661,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),(R Z6981 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z327,Z4099,Z327,Z327⟩,⟨Z1176,Z5006,Z1176,Z1176⟩,⟨(R Z2025 u111 111),Z5982,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2999,(R Z7237 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),Z4402,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1398 27),Z5160,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6430,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3353,(R Z7436 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4744 u78 78) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1593,Z5339,Z1593,Z1593⟩,⟨Z2639,(R Z6781 u16 16),Z2639,Z2639⟩,⟨Z3596,(R Z7629 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1098 u30 30),Z4905,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5705 u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 Z2891 120),(R Z7053 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4154,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R u120 Z2066 120),Z6066,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3072,(R Z7277 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z637,Z4506,Z637,Z637⟩,⟨(R Z1469 u30 30),(R Z5190 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2406,Z6506,Z2406,Z2406⟩,⟨Z3413,(R Z7456 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z895,(R Z4766 u78 78),Z895,Z895⟩,⟨(R u1 Z1668 1),Z5389,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2674,(R Z6829 u30 30),Z2674,Z2674⟩,⟨Z3645,(R Z7666 u64 64),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R (R Z7686 u64 64) u111 111),(R u1 Z5 1)⟩,⟨Z905,(R Z4773 u78 78),Z905,Z905⟩,⟨Z1712,(R Z5405 u124 124),Z1712,Z1712⟩,⟨(R u120 Z2693 120),(R Z6838 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3882,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R Z4914 u112 112),Z1105,Z1105⟩,⟨Z1935,Z5720,Z1935,Z1935⟩,⟨(R u120 Z2897 120),(R Z7071 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4166,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5049,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u106 Z2174 106),(R Z6110 u16 16),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3078 u64 64),(R Z7296 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4528 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1474,Z5197,Z1474,Z1474⟩,⟨Z2411,(R Z6534 u30 30),Z2411,Z2411⟩,⟨Z3424,(R Z7469 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R Z7722 u64 64),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R Z4797 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R Z5535 u112 112),Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z243,(R Z4016 u78 78),Z243,Z243⟩,⟨Z1125,Z4938,Z1125,Z1125⟩,⟨Z1966,(R Z5804 u124 124),Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R Z7128 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z446,Z4230,Z446,Z446⟩,⟨Z1320,(R Z5081 u112 112),Z1320,Z1320⟩,⟨Z2194,Z6262,Z2194,Z2194⟩,⟨(R Z3206 u125 125),(R (R Z7359 u30 30) u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z723,(R Z4666 u112 112),Z723,Z723⟩,⟨Z1544,(R Z5255 u124 124),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,(R (R Z7488 u16 16) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,(R (R Z7758 u30 30) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4850 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5572,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6941 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z301,Z4068,Z301,Z301⟩,⟨Z1158,Z4978,Z1158,Z1158⟩,⟨Z2000,Z5862,Z2000,Z2000⟩,⟨(R u57 Z2948 57),(R Z7193 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4304 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u27 Z1349 27),(R Z5131 u112 112),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨(R u120 Z3292 120),(R Z7419 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z748,(R Z4726 u124 124),Z748,Z748⟩,⟨(R u32 Z1562 32),Z5305,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2602,(R Z6716 u16 16),Z2602,Z2602⟩,⟨Z3570,Z7580,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R Z7820 u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R Z5677 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7000 u30 30) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z333,Z4113,Z333,Z333⟩,⟨Z1181,(R Z5022 u112 112),Z1181,Z1181⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨(R u57 Z3010 57),(R Z7248 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4416,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1407 32),(R Z5173 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6454 u30 30),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3373,(R Z7442 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R Z4750 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5361,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2649,(R Z6788 u16 16),Z2649,Z2649⟩,⟨Z3617,(R Z7644 u30 30),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R Z7690 u30 30),(R u1 Z11 1)⟩,⟨Z914,(R Z4779 u78 78),Z914,Z914⟩,⟨(R Z1738 u42 42),(R Z5415 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2716 u124 124),(R (R Z6845 u30 30) u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,Z4919,Z1113,Z1113⟩,⟨Z1945,(R Z5733 u112 112),Z1945,Z1945⟩,⟨(R u120 Z2902 120),(R Z7077 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4178 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5057,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2178 106),(R Z6174 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3158,(R Z7302 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z659,Z4546,Z659,Z659⟩,⟨Z1481,Z5207,Z1481,Z1481⟩,⟨Z2421,(R Z6562 u30 30),Z2421,Z2421⟩,⟨Z3441,(R (R Z7473 u16 16) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R Z7729 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z4817 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1796,Z5541,Z1796,Z1796⟩,⟨(R u117 Z2745 117),(R Z6902 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,(R Z4032 u78 78),Z251,Z251⟩,⟨Z1129,(R Z4945 u112 112),Z1129,Z1129⟩,⟨Z1971,(R Z5815 u124 124),Z1971,Z1971⟩,⟨(R u57 Z2927 57),(R Z7144 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4246,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1328,Z5087,Z1328,Z1328⟩,⟨Z2207,(R Z6306 u16 16),Z2207,Z2207⟩,⟨(R Z3232 u64 64),(R Z7394 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z729 u16 16),Z4674,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5261 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6646,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3528,(R Z7511 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4856 u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5580,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2785 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z306,Z4080,Z306,Z306⟩,⟨Z1163,Z4996,Z1163,Z1163⟩,⟨Z2007,(R Z5872 u124 124),Z2007,Z2007⟩,⟨(R u57 Z2955 57),(R (R Z7199 u16 16) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4311,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u27 Z1364 27),Z5137,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2259,Z6402,Z2259,Z2259⟩,⟨Z3331,(R (R Z7424 u16 16) u30 30),Z3331,Z3331⟩⟩,⟨⟨(R Z755 u111 111),(R Z4733 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u27 Z1566 27),Z5312,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2610,(R Z6738 u30 30),Z2610,Z2610⟩,⟨Z3577,(R Z7588 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3864,(R Z7827 u111 111),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5688 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),(R Z7021 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4120,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1205 u56 56),Z5027,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2051 u56 56),(R Z6026 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7256 u30 30) u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4486 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5178,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2363,Z6470,Z2363,Z2363⟩,⟨Z3382,(R (R Z7447 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),(R Z4756 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5370 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2660,Z6795,Z2660,Z2660⟩,⟨Z3625,(R Z7648 u30 30),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R (R Z7696 u30 30) u64 64),(R u1 Z15 1)⟩,⟨(R u27 Z926 27),(R Z4785 u78 78),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u106 Z1746 106),Z5523,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2725 53),Z6858,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3982 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,Z4925,Z1117,Z1117⟩,⟨Z1954,(R Z5744 u124 124),Z1954,Z1954⟩,⟨(R u120 Z2906 120),(R Z7085 u30 30),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4186,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5067,Z1302,Z1302⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6202,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7310 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z705,Z4602,Z705,Z705⟩,⟨(R Z1495 u125 125),(R Z5228 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2456,Z6594,Z2456,Z2456⟩,⟨Z3463,(R (R Z7478 u16 16) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R Z7737 u30 30),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z4823 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R Z5556 u124 124),Z1808,Z1808⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6917 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4044 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,Z4967,Z1137,Z1137⟩,⟨Z1975,(R (R Z5844 u112 112) u124 124),Z1975,Z1975⟩,⟨(R u121 Z2932 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4258,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,(R Z5108 u112 112),Z1335,Z1335⟩,⟨Z2224,(R Z6322 u16 16),Z2224,Z2224⟩,⟨Z3237,(R Z7400 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z733,Z4692,Z733,Z733⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5282 u124 124),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2576,(R Z6678 u111 111),Z2576,Z2576⟩,⟨Z3540,(R Z7521 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R Z7788 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4871 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5654,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2789 117),(R Z6968 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z321,(R Z4094 u112 112),Z321,Z321⟩,⟨Z1172,Z5001,Z1172,Z1172⟩,⟨Z2016,(R Z5970 u16 16),Z2016,Z2016⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7220,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4380,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,(R Z5145 u124 124),Z1394,Z1394⟩,⟨(R Z2268 u42 42),Z6418,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3341,(R (R Z7433 u16 16) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4739 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u27 Z1571 27),(R Z5333 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,(R Z6764 u16 16),Z2623,Z2623⟩,⟨Z3593,(R Z7602 u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R (R Z7841 u64 64) u111 111),(R u68 Z168 68)⟩,⟨Z1082,(R (R Z4902 u78 78) u124 124),Z1082,Z1082⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5697,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2847 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1221 120),(R (R Z5039 u112 112) u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2059 120),(R Z6042 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3039 121),(R Z7262 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z620,(R Z4501 u124 124),Z620,Z620⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5184 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6494 u30 30),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3388,(R (R Z7451 u16 16) u30 30),Z3388,Z3388⟩⟩,⟨⟨Z885,(R Z4762 u78 78),Z885,Z885⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5384,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2666,Z6807,Z2666,Z2666⟩,⟨Z3641,(R Z7657 u111 111),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R Z7702 u111 111),(R u65 Z21 65)⟩,⟨Z947,(R (R Z4792 u78 78) u112 112),Z947,Z947⟩,⟨(R u106 Z1755 106),(R Z5529 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2735 53),Z6874,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3996 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,Z4932,Z1121,Z1121⟩,⟨Z1962,(R Z5797 u112 112),Z1962,Z1962⟩,⟨(R u120 Z2910 120),(R Z7117 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4200,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1315,Z5074,Z1315,Z1315⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z6230 u64 64),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3198,Z7344,Z3198,Z3198⟩⟩,⟨⟨Z719,(R Z4652 u112 112),Z719,Z719⟩,⟨(R Z1499 u125 125),Z5233,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6610,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3493,(R (R Z7483 u16 16) u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R (R Z7747 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4842 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R Z5567 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2761 53),(R Z6935 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4052,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1153,Z4973,Z1153,Z1153⟩,⟨Z1984,(R (R Z5851 u112 112) u124 124),Z1984,Z1984⟩,⟨(R u121 Z2943 121),(R Z7189 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z520,(R Z4286 u112 112),Z520,Z520⟩,⟨Z1339,Z5113,Z1339,Z1339⟩,⟨(R (R Z2237 u105 105) u111 111),(R (R Z6338 u16 16) u111 111),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R Z3259 u125 125),(R (R Z7413 u16 16) u30 30),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z739,Z4706,Z739,Z739⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R Z5295 u112 112) u124 124),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2598,Z6694,Z2598,Z2598⟩,⟨Z3563,(R Z7575 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3841,(R Z7807 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),Z5662,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),(R Z6982 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z328,Z4100,Z328,Z328⟩,⟨Z1177,Z5007,Z1177,Z1177⟩,⟨Z2026,Z5986,Z2026,Z2026⟩,⟨(R u57 Z3000 57),(R Z7238 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4404,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5162 u124 124),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u109 Z2330 109),Z6434,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3355,(R Z7438 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4745 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1594,Z5352,Z1594,Z1594⟩,⟨Z2645,(R Z6782 u16 16),Z2645,Z2645⟩,⟨Z3613,(R Z7633 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1100 u30 30),Z4907,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1913 117),(R Z5706 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2893 120),(R Z7067 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4155,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5044 u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u120 Z2072 120),Z6070,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3073 u64 64),(R Z7282 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z638 109),Z4510,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1470 u30 30),(R Z5191 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,Z6510,Z2407,Z2407⟩,⟨Z3415,(R Z7457 u16 16),Z3415,Z3415⟩⟩,⟨⟨Z897,(R Z4767 u78 78),Z897,Z897⟩,⟨Z1680,(R Z5398 u112 112),Z1680,Z1680⟩,⟨Z2675,Z6830,Z2675,Z2675⟩,⟨Z3647,(R Z7672 u64 64),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R Z7687 u64 64),(R u1 Z8 1)⟩,⟨Z908,(R Z4775 u78 78),Z908,Z908⟩,⟨(R Z1734 u42 42),Z5407,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2699 120),(R Z6839 u30 30),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z181 1),Z3883,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1107,Z4915,Z1107,Z1107⟩,⟨Z1937,(R Z5722 u124 124),Z1937,Z1937⟩,⟨(R u120 Z2899 120),(R (R Z7072 u16 16) u30 30),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4167,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R Z5054 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2175 106),Z6138,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7297 u16 16) u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4530,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1475,Z5199,Z1475,Z1475⟩,⟨Z2418,(R Z6538 u30 30),Z2418,Z2418⟩,⟨Z3425,(R Z7470 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,(R Z7724 u111 111),(R u65 Z26 65)⟩,⟨(R Z968 u91 91),(R Z4798 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,Z5537,Z1788,Z1788⟩,⟨(R u117 Z2741 117),(R Z6883 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z248,(R (R Z4022 u78 78) u112 112),Z248,Z248⟩,⟨Z1126,Z4940,Z1126,Z1126⟩,⟨Z1968,Z5805,Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R Z7131 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z461,Z4234,Z461,Z461⟩,⟨Z1322,Z5082,Z1322,Z1322⟩,⟨Z2196,(R Z6294 u16 16),Z2196,Z2196⟩,⟨(R Z3207 u125 125),(R (R Z7361 u30 30) u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z724,(R Z4668 u112 112),Z724,Z724⟩,⟨(R (R Z1547 u78 78) u96 96),Z5256,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6634,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,Z7490,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3787,(R (R Z7760 u30 30) u111 111),Z88⟩,⟨(R u68 Z1006 68),(R (R Z4852 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5576,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6942 u16 16),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z302,Z4074,Z302,Z302⟩,⟨Z1160,Z4991,Z1160,Z1160⟩,⟨Z2001,(R Z5866 u124 124),Z2001,Z2001⟩,⟨(R u57 Z2950 57),(R Z7195 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z541,Z4306,Z541,Z541⟩,⟨(R u27 Z1352 27),Z5132,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2247,(R Z6362 u30 30),Z2247,Z2247⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7420 u16 16) u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z752,(R Z4728 u124 124),Z752,Z752⟩,⟨(R u32 Z1563 32),Z5306,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2607,(R Z6721 u30 30),Z2607,Z2607⟩,⟨Z3572,Z7583,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R Z7822 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),Z5678,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7006 u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,⟨Z1182,Z5023,Z1182,Z1182⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨(R u57 Z3011 57),(R Z7250 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,(R (R Z5175 u112 112) u124 124),Z1409,Z1409⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z6458,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨Z3375,(R (R Z7443 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R Z4751 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5362,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2657,(R Z6789 u16 16),Z2657,Z2657⟩,⟨Z3618,(R Z7645 u30 30),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z7691 u30 30),(R u1 Z12 1)⟩,⟨Z915,(R (R Z4781 u78 78) u124 124),Z915,Z915⟩,⟨(R u106 Z1740 106),(R Z5416 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2721 53),(R Z6846 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3974 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,Z4920,Z1114,Z1114⟩,⟨Z1947,(R (R Z5735 u112 112) u124 124),Z1947,Z1947⟩,⟨(R u120 Z2903 120),(R Z7078 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4181,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),Z5059,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2179 106),Z6190,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3179 u64 64),(R Z7303 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z661,Z4550,Z661,Z661⟩,⟨Z1484,Z5223,Z1484,Z1484⟩,⟨(R Z2423 u45 45),(R (R Z6566 u30 30) u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3445,(R Z7474 u16 16),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R (R Z7731 u64 64) u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z4819 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,(R Z5552 u112 112),Z1802,Z1802⟩,⟨(R u117 Z2747 117),Z6904,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z253,(R (R Z4038 u78 78) u124 124),Z253,Z253⟩,⟨Z1132,(R Z4949 u124 124),Z1132,Z1132⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨(R u57 Z2928 57),(R Z7151 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4248,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1329,Z5103,Z1329,Z1329⟩,⟨Z2210,(R (R Z6310 u16 16) u30 30),Z2210,Z2210⟩,⟨(R Z3233 u64 64),(R (R Z7396 u64 64) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z730 u16 16),(R Z4682 u124 124),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R Z1551 u78 78),(R Z5265 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6662 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R Z7512 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R (R Z7768 u30 30) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4857 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5584 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2786 117),(R Z6949 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z307,Z4086,Z307,Z307⟩,⟨Z1165,Z4997,Z1165,Z1165⟩,⟨Z2009,Z5958,Z2009,Z2009⟩,⟨(R u121 Z2977 121),(R (R Z7201 u16 16) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,Z4374,Z546,Z546⟩,⟨(R u27 Z1365 27),Z5139,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2261,Z6406,Z2261,Z2261⟩,⟨Z3333,(R Z7428 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R Z756 u111 111),(R Z4734 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1568,Z5328,Z1568,Z1568⟩,⟨Z2611,(R Z6747 u64 64),Z2611,Z2611⟩,⟨Z3579,(R (R Z7596 u30 30) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R (R Z7831 u64 64) u111 111),(R u68 Z165 68)⟩,⟨Z1070,(R Z4896 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1877 53),(R (R Z5690 u112 112) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2844 117),Z7023,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4122,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1212 120),Z5028,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2052,Z6030,Z2052,Z2052⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7258,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4488 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5180 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2364,Z6474,Z2364,Z2364⟩,⟨Z3384,(R (R Z7448 u16 16) u30 30),Z3384,Z3384⟩⟩,⟨⟨Z859,(R Z4757 u78 78),Z859,Z859⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5371,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2661,(R Z6796 u30 30),Z2661,Z2661⟩,⟨Z3632,(R (R Z7649 u30 30) u111 111),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3721,Z7699,(R u1 Z17 1)⟩,⟨(R u27 Z935 27),(R Z4787 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u106 Z1749 106),(R Z5525 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2728 53),(R Z6862 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3986 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,Z4926,Z1118,Z1118⟩,⟨Z1957,(R Z5750 u124 124),Z1957,Z1957⟩,⟨(R u120 Z2907 120),(R Z7097 u30 30),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4188,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1310 u30 30),(R Z5070 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6206,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3183 u30 30),(R Z7333 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z716,Z4604,Z716,Z716⟩,⟨(R Z1496 u125 125),Z5229,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2459,(R Z6598 u64 64),Z2459,Z2459⟩,⟨Z3465,(R Z7479 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,(R (R Z7738 u30 30) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4824 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z5557,Z1813,Z1813⟩,⟨Z2753,(R Z6931 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),(R Z4046 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1143,Z4968,Z1143,Z1143⟩,⟨Z1976,(R Z5845 u112 112),Z1976,Z1976⟩,⟨(R u121 Z2934 121),(R Z7173 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,Z4266,Z493,Z493⟩,⟨Z1336,Z5109,Z1336,Z1336⟩,⟨Z2225,(R Z6326 u16 16),Z2225,Z2225⟩,⟨Z3244,(R (R Z7401 u16 16) u30 30),Z3244,Z3244⟩⟩,⟨⟨Z734,(R Z4698 u124 124),Z734,Z734⟩,⟨(R u32 Z1555 32),Z5283,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,Z6682,Z2581,Z2581⟩,⟨Z3546,(R (R Z7530 u30 30) u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R Z7790 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4873 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R Z5656 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R Z6972 u30 30),Z2806,Z2806⟩⟩,⟨⟨Z322,Z4097,Z322,Z322⟩,⟨Z1174,Z5003,Z1174,Z1174⟩,⟨Z2022,Z5974,Z2022,Z2022⟩,⟨(R u121 Z2981 121),(R Z7226 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4396 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5158 u112 112),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u106 Z2270 106),Z6422,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3351,(R (R Z7434 u16 16) u30 30),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4740 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u27 Z1572 27),Z5335,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2634,(R Z6778 u64 64),Z2634,Z2634⟩,⟨Z3594,(R Z7622 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R (R Z7847 u64 64) u111 111),(R u68 Z169 68)⟩,⟨Z1088,(R Z4903 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z5699 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),(R Z7038 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4146,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1224 120),(R Z5040 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2060,Z6050,Z2060,Z2060⟩,⟨(R (R Z3050 u91 91) u124 124),Z7263,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4502 u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5185,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u109 Z2382 109),Z6498,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3390,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z887,(R Z4763 u78 78),Z887,Z887⟩,⟨Z1659,(R Z5387 u124 124),Z1659,Z1659⟩,⟨Z2668,(R Z6819 u30 30),Z2668,Z2668⟩,⟨Z3642,(R Z7659 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7704 u64 64),(R u65 Z22 65)⟩,⟨Z956,(R Z4793 u78 78),Z956,Z956⟩,⟨Z1761,Z5530,Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R Z6877 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,(R Z4002 u78 78),Z225,Z225⟩,⟨Z1122,(R Z4934 u124 124),Z1122,Z1122⟩,⟨Z1963,(R (R Z5799 u112 112) u124 124),Z1963,Z1963⟩,⟨(R u120 Z2911 120),(R Z7118 u30 30),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,Z5076,Z1316,Z1316⟩,⟨Z2189,(R Z6234 u16 16),Z2189,Z2189⟩,⟨Z3199,(R Z7352 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z720,(R Z4654 u112 112),Z720,Z720⟩,⟨Z1531,Z5234,Z1531,Z1531⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6618 u111 111),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3495,(R (R Z7485 u16 16) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R Z7749 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4844 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R (R Z5569 u112 112) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2762 53),(R (R Z6936 u16 16) u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,Z4058,Z281,Z281⟩,⟨Z1155,Z4974,Z1155,Z1155⟩,⟨Z1986,(R Z5852 u112 112),Z1986,Z1986⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7190 u16 16),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z523,Z4290,Z523,Z523⟩,⟨Z1340,Z5114,Z1340,Z1340⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z6342 u16 16),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7414 u16 16),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z742,Z4708,Z742,Z742⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z5296 u112 112),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨Z2599,(R Z6702 u111 111),Z2599,Z2599⟩,⟨Z3564,Z7576,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3854,(R Z7811 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R Z5673 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),Z6983,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,⟨Z1178,(R Z5009 u124 124),Z1178,Z1178⟩,⟨(R Z2027 u111 111),Z5994,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3001 57),Z7239,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4410 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z5163,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z6446 u64 64),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨Z3357,(R Z7439 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R Z4746 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,Z5354,Z1595,Z1595⟩,⟨Z2646,(R (R Z6783 u16 16) u30 30),Z2646,Z2646⟩,⟨Z3614,Z7641,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1101 u30 30),Z4909,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5707,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 Z2894 120),(R Z7068 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4162 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z5045,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u112 112),Z6086,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3074 u64 64),(R Z7284 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z639,Z4512,Z639,Z639⟩,⟨(R Z1471 u30 30),Z5192,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2408,Z6518,Z2408,Z2408⟩,⟨Z3417,(R (R Z7458 u16 16) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z899,(R Z4768 u78 78),Z899,Z899⟩,⟨(R u65 Z1689 65),(R (R Z5400 u112 112) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z6832,Z2680,Z2680⟩,⟨Z3651,(R Z7677 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7688 u30 30),(R u1 Z9 1)⟩,⟨Z911,(R (R Z4777 u78 78) u112 112),Z911,Z911⟩,⟨Z1735,(R Z5409 u124 124),Z1735,Z1735⟩,⟨(R u120 Z2704 120),(R Z6842 u30 30),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z182 1),Z3884,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1108,Z4916,Z1108,Z1108⟩,⟨Z1939,Z5723,Z1939,Z1939⟩,⟨(R u120 Z2900 120),(R Z7073 u16 16),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z387,Z4168,Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5055 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2176 106),(R Z6166 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7298 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4542 u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1476,(R Z5201 u112 112),Z1476,Z1476⟩,⟨Z2419,(R Z6550 u30 30),Z2419,Z2419⟩,⟨Z3427,(R (R Z7471 u16 16) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7725,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z4814 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,(R Z5539 u124 124),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z6886 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z249,(R (R Z4024 u78 78) u112 112),Z249,Z249⟩,⟨Z1127,Z4941,Z1127,Z1127⟩,⟨Z1969,Z5809,Z1969,Z1969⟩,⟨(R u57 Z2920 57),(R (R Z7134 u30 30) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4242 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1325,Z5083,Z1325,Z1325⟩,⟨Z2198,(R Z6298 u16 16),Z2198,Z2198⟩,⟨(R Z3209 u125 125),(R Z7369 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z725,(R Z4670 u112 112),Z725,Z725⟩,⟨(R Z1548 u96 96),Z5257,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6638,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3506,Z7501,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,(R (R Z7762 u30 30) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4853 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5578 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z6943 u16 16) u111 111),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z303,Z4076,Z303,Z303⟩,⟨Z1161,Z4993,Z1161,Z1161⟩,⟨Z2003,(R Z5867 u124 124),Z2003,Z2003⟩,⟨(R u57 Z2951 57),(R Z7197 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4309,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1358 27),(R Z5135 u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2248,Z6370,Z2248,Z2248⟩,⟨Z3323,(R (R Z7422 u16 16) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z753 u111 111),Z4730,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u27 Z1564 27),(R Z5310 u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2608,(R Z6733 u16 16),Z2608,Z2608⟩,⟨Z3574,Z7586,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R Z7824 u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4892 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),Z5679,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7008 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4116,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1184 32),Z5024,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2035,(R Z6018 u111 111),Z2035,Z2035⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7252 u30 30),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4420,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1412 32),(R Z5176 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2348,Z6462,Z2348,Z2348⟩,⟨Z3376,(R (R Z7444 u16 16) u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),(R Z4752 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5364,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2658,(R (R Z6790 u16 16) u111 111),Z2658,Z2658⟩,⟨Z3619,(R Z7646 u30 30),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7692 u30 30),(R u1 Z13 1)⟩,⟨Z916,(R Z4782 u78 78),Z916,Z916⟩,⟨(R u106 Z1743 106),Z5417,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2722 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3976 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,Z4921,Z1115,Z1115⟩,⟨Z1948,(R Z5736 u112 112),Z1948,Z1948⟩,⟨(R u120 Z2904 120),(R (R Z7079 u16 16) u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4182,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),Z5064,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2180 106),(R Z6194 u30 30),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7304 u16 16) u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z670,Z4552,Z670,Z670⟩,⟨Z1485,Z5224,Z1485,Z1485⟩,⟨(R Z2427 u45 45),Z6570,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3446,(R Z7475 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7735 u30 30),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z4820 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,Z5553,Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z254,(R (R Z4040 u78 78) u124 124),Z254,Z254⟩,⟨Z1134,Z4950,Z1134,Z1134⟩,⟨Z1973,(R (R Z5840 u112 112) u124 124),Z1973,Z1973⟩,⟨(R u57 Z2929 57),(R Z7166 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4250,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,Z5104,Z1331,Z1331⟩,⟨Z2215,(R Z6314 u16 16),Z2215,Z2215⟩,⟨(R Z3234 u64 64),(R Z7398 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z731,Z4686,Z731,Z731⟩,⟨(R (R Z1552 u78 78) u96 96),Z5267,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2560,Z6666,Z2560,Z2560⟩,⟨Z3536,Z7516,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,(R Z7779 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4858 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5585 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2787 117),(R Z6961 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z315,Z4088,Z315,Z315⟩,⟨Z1167,(R Z4999 u124 124),Z1167,Z1167⟩,⟨Z2010,Z5962,Z2010,Z2010⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7217 u30 30),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4376,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1366 27),(R Z5141 u112 112),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2264 u42 42),(R Z6410 u30 30),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3337,(R Z7430 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z757 u111 111),(R Z4735 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1569,Z5329,Z1569,Z1569⟩,⟨Z2613,(R Z6749 u16 16),Z2613,Z2613⟩,⟨Z3589,Z7599,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R Z7837 u111 111),(R u68 Z166 68)⟩,⟨Z1076,(R Z4897 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R Z5691 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),(R Z7026 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4126,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1215 120),(R Z5036 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2053 u56 56),Z6034,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3036 121),Z7259,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5181,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2368,(R Z6490 u64 64),Z2368,Z2368⟩,⟨Z3385,(R (R Z7449 u16 16) u30 30),Z3385,Z3385⟩⟩,⟨⟨Z864,(R Z4759 u78 78),Z864,Z864⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5372,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2662,Z6801,Z2662,Z2662⟩,⟨Z3633,(R Z7650 u30 30),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7700,(R u1 Z18 1)⟩,⟨Z940,(R Z4788 u78 78),Z940,Z940⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨(R u53 Z2729 53),Z6870,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3987 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,Z4928,Z1119,Z1119⟩,⟨Z1959,(R Z5751 u124 124),Z1959,Z1959⟩,⟨(R u120 Z2908 120),(R Z7106 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4190,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1311 u30 30),Z5071,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6214,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3195,(R Z7342 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z717,Z4616,Z717,Z717⟩,⟨(R Z1497 u125 125),Z5230,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2465,Z6602,Z2465,Z2465⟩,⟨Z3489,(R (R Z7480 u16 16) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R (R Z7740 u30 30) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4825 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,Z5558,Z1814,Z1814⟩,⟨(R u53 Z2758 53),(R Z6933 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z277,(R Z4048 u78 78),Z277,Z277⟩,⟨Z1146,Z4970,Z1146,Z1146⟩,⟨Z1977,(R Z5846 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2936 121),(R Z7187 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z512 27),Z4270,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1337,Z5110,Z1337,Z1337⟩,⟨Z2235,(R Z6330 u16 16),Z2235,Z2235⟩,⟨Z3246,(R Z7411 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z736,Z4702,Z736,Z736⟩,⟨(R u32 Z1556 32),Z5284,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2582,(R Z6686 u64 64),Z2582,Z2582⟩,⟨Z3547,Z7567,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R (R Z7795 u64 64) u111 111),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4874 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),(R Z5660 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R Z6979 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z323,Z4098,Z323,Z323⟩,⟨Z1175,(R Z5005 u112 112),Z1175,Z1175⟩,⟨(R Z2024 u111 111),Z5978,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7228 u30 30),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1396 27),Z5159,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u106 Z2272 106),Z6426,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3352,(R Z7435 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4742 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1573,(R Z5337 u124 124),Z1573,Z1573⟩,⟨Z2635,(R Z6780 u16 16),Z2635,Z2635⟩,⟨Z3595,(R Z7624 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R (R Z7852 u64 64) u111 111),(R u68 Z170 68)⟩,⟨Z1095,Z4904,Z1095,Z1095⟩,⟨(R u117 Z1909 117),Z5701,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2890 120),(R Z7043 u30 30),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4148,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R Z5041 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2062 120),Z6058,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3060,(R Z7264 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R Z624 u45 45),(R Z4503 u124 124),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R u106 Z2391 106),Z6502,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3412,(R Z7455 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z890,(R (R Z4765 u78 78) u124 124),Z890,Z890⟩,⟨(R u1 Z1663 1),Z5388,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z6828 u64 64),Z2669,Z2669⟩,⟨Z3644,Z7662,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R Z7711 u64 64),(R u65 Z23 65)⟩,⟨(R Z964 u91 91),(R Z4794 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,Z5531,Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z6878 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,(R Z4004 u78 78),Z228,Z228⟩,⟨Z1123,Z4935,Z1123,Z1123⟩,⟨Z1964,(R Z5800 u112 112),Z1964,Z1964⟩,⟨(R u57 Z2914 57),Z7119,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z436 u105 105),Z4210,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1317,Z5077,Z1317,Z1317⟩,⟨Z2190,Z6242,Z2190,Z2190⟩,⟨Z3200,(R Z7353 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z721,(R (R Z4662 u112 112) u124 124),Z721,Z721⟩,⟨Z1533,Z5249,Z1533,Z1533⟩,⟨(R (R Z2479 u16 16) u64 64),Z6622,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3496,(R (R Z7486 u16 16) u111 111),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R (R Z7751 u30 30) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4846 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5570 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2763 53),(R Z6937 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z289,Z4060,Z289,Z289⟩,⟨Z1156,(R Z4976 u124 124),Z1156,Z1156⟩,⟨Z1995,Z5856,Z1995,Z1995⟩,⟨Z2946,(R Z7191 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z526,Z4294,Z526,Z526⟩,⟨(R u27 Z1346 27),Z5127,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2239 u105 105),(R (R Z6346 u16 16) u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7417 u16 16),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z743,(R Z4722 u124 124),Z743,Z743⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5297 u112 112),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2600,(R (R Z6706 u64 64) u111 111),Z2600,Z2600⟩,⟨Z3566,(R Z7577 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3858,(R Z7814 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z5674,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),(R Z6991 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,(R Z4110 u124 124),Z330,Z330⟩,⟨Z1179,Z5010,Z1179,Z1179⟩,⟨(R Z2028 u111 111),Z5998,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3002 57),Z7243,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4412 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1405 32),Z5164,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z6450,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨Z3359,(R Z7440 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4748 u78 78) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1599,(R Z5356 u112 112),Z1599,Z1599⟩,⟨Z2647,(R Z6784 u16 16),Z2647,Z2647⟩,⟨Z3615,(R Z7642 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,Z4910,Z1103,Z1103⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5718 u112 112),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 Z2895 120),(R Z7069 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4164 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1245 57),Z5046,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2097 57),(R Z6090 u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3075 u64 64),(R (R Z7291 u64 64) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 Z640 109),Z4520,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R Z1472 u30 30),Z5194,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,Z6526,Z2409,Z2409⟩,⟨Z3420,(R (R Z7460 u16 16) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z901,(R Z4770 u78 78),Z901,Z901⟩,⟨(R u65 Z1698 65),(R Z5401 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,Z6834,Z2681,Z2681⟩,⟨Z3672,(R Z7681 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37175 ok37175)
