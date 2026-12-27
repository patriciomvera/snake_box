import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s39426 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 120958896750614) (lf 90117)) (node (lf 11208532131) (lf 117656670666838) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 7896134300734210031662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832836769) (lf 1022424878290599968) (lf 14832836769) (lf 14832836769))) (node (node (lf 1646761) (lf 3424597) (lf 104466222465062) (lf 1646761)) (node (lf 11745468587) (lf 918829986595848220) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 927843783860142138) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638241481) (lf 138002669469776) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940559) (lf 86870478536732) (lf 8560262136579375169606) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 126452159528988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 1026933973194670158) (lf 14027448465) (lf 14027448465)) (node (lf 13577312604388730732592) (lf 6789122472035066576908) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416458905) (lf 918829990421299246) (lf 12416458905) (lf 12416458905)) (node (lf 11437512781245633052694) (lf 1026907584781385758) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 118211661586583) (lf 1022424876948422668) (lf 118211661586583) (lf 118211661586583)) (node (lf 1908921) (lf 8191291195521168441358) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1335431) (lf 3408175) (lf 6789140497428692369440) (lf 1335431)) (node (lf 125905692598437) (lf 1035953265466703877) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1035923578652672046) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 1022435873675477028) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 1044938479454978096) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 1026919677798285340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 8486529196882861523002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 1022425980218163268) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 125353386082332) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 783713202621235230) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 1035944470044786772) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 7305703363693911605260) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426366857226) (lf 98962086723589) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 9224227824150620029098) (lf 810742499248603180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549287205854838808) (lf 138001461133326) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1720444884832141406) (lf 990879888884105236) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1613957) (lf 3473723) (lf 936852087324147744) (lf 1613957)) (node (lf 1035920284480454790) (lf 8926494832) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 7822347327737772490804) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 1044959919260631078) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 43433863553039) (lf 3285391) (lf 990906279579484216) (lf 43433863553039)) (node (lf 6936768500368374268044) (lf 112156226453532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 963882476483821644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 1022439175163199568) (lf 7584194605) (lf 7584194605))) (node (node (lf 954862087049461892) (lf 837756401169678366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 117656200806486) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564565) (lf 990873291411587086) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375596047) (lf 102263642112058) (lf 6375596047) (lf 6375596047)) (node (lf 3825606689) (lf 954857687458938924) (lf 3825606689) (lf 3825606689)) (node (lf 14832804045) (lf 1022435872601735188) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 972880883537870868) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598041) (lf 3162439) (lf 1044956070567280672) (lf 598041)) (node (lf 12416524455) (lf 86867458637852) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 98964368736308) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 1022439173015715888) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581174406) (lf 3391869) (lf 122060556189790) (lf 7600842271574581174406)) (node (lf 11142328842320922066958) (lf 1035944469373550620) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8781650092566125297806) (lf 954876376740692046) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 6789068428839538032652) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797335) (lf 86869874556935) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 954849989938020382) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 126452159610982) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023655) (lf 990879888481452046) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552427150) (lf 113258019799045) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 55531042021443) (lf 94566456623148) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967038111) (lf 1022425977131155478) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 7231844335302459260950) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 990899680227917846) (lf 155655)) (node (lf 8338730055520019054755) (lf 125351037190149) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 954858784554647598) (lf 56630687899719) (lf 56630687899719)) (node (lf 1777873) (lf 124809335013408) (lf 1777873) (lf 1777873))) (node (node (lf 106507) (lf 3178841) (lf 990910676418101286) (lf 106507)) (node (lf 11745452195) (lf 95663551791132) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 954865381624414266) (lf 112713566560397) (lf 112713566560397)) (node (lf 893027) (lf 16846127292) (lf 893027) (lf 893027))) (node (node (lf 11879587985) (lf 98959536390151) (lf 8560262142076933308496) (lf 11879587985)) (node (lf 1450033) (lf 8456732700) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 113258154295374) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 7969714092754625363980) (lf 958515) (lf 958515))) (node (node (lf 3959676957) (lf 95666437832750) (lf 3959676957) (lf 3959676957)) (node (lf 466997) (lf 1035914784170360862) (lf 466997) (lf 466997)) (node (lf 135804116066455) (lf 124809334849548) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 5903633724897170210836) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3309873) (lf 990883188224344096) (lf 1335443)) (node (lf 8412490009117514285188) (lf 125352647884805) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1026916380069101614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930162274341) (lf 1044959919126413348) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 95117487743115) (lf 3424613) (lf 7969876242132420296752) (lf 95117487743115)) (node (lf 97318390292621) (lf 98964502642716) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 1035930176393625658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 138003474841668) (lf 1958091) (lf 1958091))) (node (node (lf 46731190542357) (lf 9060614172) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457376912) (lf 783713204902936606) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972254741) (lf 116556689277012) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 8560081960708442816524) (lf 2023603) (lf 2023603))) (node (node (lf 1946329101) (lf 98964368424965) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998078634) (lf 837764097012875308) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564384969) (lf 124809334865934) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3375425) (lf 1044938478381236256) (lf 581639)) (node (lf 2751782949) (lf 9060728944) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 927840487606960180) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 103365905178672) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3457393) (lf 14765506748) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 112158642372636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 963882478899740748) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 138003475005528) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517438318590189256710) (lf 963857190736281630) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716797751741530132) (lf 918821193858514974) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704738771093) (lf 125352647884890) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007253) (lf 6493929531958414721038) (lf 2007253) (lf 2007253))) (node (node (lf 122606352326807) (lf 1035940071326973957) (lf 122606352326807) (lf 122606352326807)) (node (lf 175925618933792) (lf 963864886713696300) (lf 175925618933792) (lf 175925618933792)) (node (lf 69825364451415) (lf 138003474448404) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 1044939577087557652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3342663) (lf 846773497975144484) (lf 1253511)) (node (lf 15637749925) (lf 86869874556956) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1035926878664048692) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 1022424879901212728) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731791) (lf 3506557) (lf 8560181070686570725444) (lf 2214731791)) (node (lf 97318524477583) (lf 117653784674332) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 963883575995449422) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 7674512144379207122956) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 918828887084204039) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 8412679154799943008286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 124805710831654) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023641) (lf 7969741115451901263886) (lf 2023641) (lf 2023641))) (node (node (lf 2214846481) (lf 1026937272199315540) (lf 2214846481) (lf 2214846481)) (node (lf 55531042086981) (lf 7822230230848925761582) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967087321) (lf 1022439171270885398) (lf 14967087321) (lf 14967087321)) (node (lf 3227927) (lf 8191075027137100775446) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 990906277297782806) (lf 286731)) (node (lf 88253503491431971867082756) (lf 7516930055) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 954858786836348974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 999920078052524192) (lf 1022408385884373028) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 11476770955) (lf 3342681) (lf 8560118009296671146032) (lf 11476770955)) (node (lf 12550758539) (lf 95665833492508) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 963872580879171642) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 124807724646468) (lf 909387) (lf 909387))) (node (node (lf 1543675923) (lf 113254932381703) (lf 999920078051590232) (lf 1543675923)) (node (lf 7583703087) (lf 7822194193255813709854) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 963886876946251860) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 6493992581253686394892) (lf 811091) (lf 811091))) (node (node (lf 3959660555) (lf 95666572230702) (lf 3959660555) (lf 3959660555)) (node (lf 3825639449) (lf 7895990184446622285868) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 1022398488803180558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 990874391325884436) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3506485) (lf 7674638256163890004000) (lf 1089541)) (node (lf 1368103) (lf 125353386295396) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1035923580129165358) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 124807321796646) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 774698310208405636) (lf 3424615) (lf 990906279042613296) (lf 774698310208405636)) (node (lf 103915728511141) (lf 963872580610506780) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784583) (lf 102263038017594) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056395) (lf 1022435875957178438) (lf 2056395) (lf 2056395))) (node (node (lf 83418980732527781374738436) (lf 9060712476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 810734801861902366) (lf 3959857203) (lf 3959857203)) (node (lf 102762974708232082422267924) (lf 117656066408534) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 972881982512627724) (lf 1859795) (lf 1859795))) (node (node (lf 2214846487) (lf 954865381221548037) (lf 2214846487) (lf 2214846487)) (node (lf 12685050028) (lf 918828890305691692) (lf 12685050028) (lf 12685050028)) (node (lf 14564384921) (lf 1022413882368851988) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 7231916391796985692180) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3522881) (lf 999903581619077152) (lf 1630343)) (node (lf 3288670245) (lf 9060728956) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 8412670159695316156468) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 1022424879364341808) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198713999) (lf 3391859) (lf 120959433932868) (lf 113811198713999)) (node (lf 26941189349391) (lf 1026933971449659420) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 1026932873548824652) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 124809469722718) (lf 15906676909) (lf 15906676909))) (node (node (lf 118208171532435) (lf 1035914782559158277) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740197) (lf 8486430102297896402974) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 126452293746778) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 990874390923231246) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014031999119) (lf 112158508154885) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 94566456442924) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451359) (lf 1022407285433204758) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211535) (lf 990910675210141716) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3457357) (lf 990899681167441956) (lf 1253509)) (node (lf 8560118009301034123428) (lf 954857684640038940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 98964503232564) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 124809335210040) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 3408255) (lf 8560226106682844512324) (lf 3288473613)) (node (lf 105015105904807) (lf 126450683035676) (lf 105015105904807) (lf 105015105904807)) (node (lf 12396716465226540220488) (lf 963883578277150798) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040714415) (lf 8559955859918876213260) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 1035922479140667397) (lf 5973155865) (lf 5973155865)) (node (lf 3825623063) (lf 963857190132301854) (lf 3825623063) (lf 3825623063)) (node (lf 119311441748167) (lf 1022405085738827788) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577667257) (lf 990893082621181966) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805829785) (lf 116556554731525) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289283) (lf 810743598760230958) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967054545) (lf 1022408385615937568) (lf 14967054545) (lf 14967054545)) (node (lf 3162395) (lf 990883187553255446) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 1044956069896192022) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8456454149) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486189767) (lf 963865985285799982) (lf 127007486189767) (lf 127007486189767)) (node (lf 811075) (lf 124807321780260) (lf 811075) (lf 811075))) (node (node (lf 909820592747806859) (lf 3473755) (lf 936852088397889584) (lf 909820592747806859)) (node (lf 26941055082509) (lf 927840484519739420) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1026922976333479994) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 16846127294) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 116557292929052) (lf 10134659219) (lf 10134659219)) (node (lf 7583703081) (lf 774706004842872862) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 116556554780756) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 990883186882166796) (lf 2023669) (lf 2023669))) (node (node (lf 6107389971) (lf 95666438127662) (lf 6107389971) (lf 6107389971)) (node (lf 1531963) (lf 783720901484331052) (lf 1531963) (lf 1531963)) (node (lf 1549287205854937160) (lf 1022413881966198798) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 208915598884972) (lf 846764700808249364) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 565253) (lf 3473719) (lf 7969822190140798730272) (lf 565253)) (node (lf 127005338443943) (lf 126452159528965) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 95665968349230) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644005) (lf 1022435873809694758) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 918828891648401540) (lf 3342697) (lf 120958897029176) (lf 918828891648401540)) (node (lf 103915460010125) (lf 102262903357468) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 927853681746493516) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 1022435876628267088) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 9060728860) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 837756398149779486) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1026938371241181270) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 990910674673270796) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165847) (lf 102263507877946) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819316894) (lf 927836089560449068) (lf 12819316894) (lf 12819316894)) (node (lf 1777817) (lf 124807321649172) (lf 1777817) (lf 1777817)) (node (lf 3178761) (lf 7969822183543728963604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3195205) (lf 990906277968871456) (lf 204817)) (node (lf 7046832169) (lf 918821190502694940) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 963869283820683316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608413863) (lf 120958091026480) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198828687) (lf 3449251) (lf 122060556173406) (lf 113811198828687)) (node (lf 11142049619144025096206) (lf 113258154016796) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 131406606491791) (lf 112158508449868) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211047) (lf 990869992742436876) (lf 7584211047) (lf 7584211047))) (node (node (lf 963857191877664902) (lf 86869740339207) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916265447573) (lf 7896161313535881281566) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1035953267077333092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040503) (lf 6789122473134578204686) (lf 1040503) (lf 1040503))) (node (node (lf 999887088878010510) (lf 963883579015348302) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14161600707) (lf 1035922479812231212) (lf 14161600707) (lf 14161600707)) (node (lf 69825364353055) (lf 124807187447830) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326223) (lf 6493974572352735019030) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384593) (lf 3211601) (lf 846773498109362214) (lf 1384593)) (node (lf 3959791659) (lf 94565516541980) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386436) (lf 918836586887086138) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13282160193960214593576) (lf 15235268796) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5436219409) (lf 3539327) (lf 1044956072983199812) (lf 5436219409)) (node (lf 131403384938639) (lf 125351842578460) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226405969936) (lf 113258154115150) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 990874390789013516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877015) (lf 94567060602924) (lf 14563877015) (lf 14563877015)) (node (lf 3422871575) (lf 86869740830750) (lf 3422871575) (lf 3422871575)) (node (lf 119311441649815) (lf 1022413881831981068) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 999903580411117582) (lf 16443580633) (lf 16443580633))) (node (node (lf 2617548835) (lf 117653784674309) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 837765196658720814) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966988961) (lf 124807187529760) (lf 14966988961) (lf 14966988961)) (node (lf 3211553) (lf 8191147084731138834454) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 999902481436360726) (lf 155653)) (node (lf 12013838499) (lf 117656804884566) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 927837188266770478) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1810641) (lf 1022425977802244128) (lf 1810641) (lf 1810641))) (node (node (lf 7379454317793767374980) (lf 3490133) (lf 120959031099430) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 927837185984806940) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 927843785336537146) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638241449) (lf 124809066807384) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715085) (lf 94567060045852) (lf 999920076843630662) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 126452293746716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 1035941171509903438) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 846764700271378444) (lf 974965) (lf 974965))) (node (node (lf 14563942553) (lf 954858787440328750) (lf 14563942553) (lf 14563942553)) (node (lf 1396180759429300246) (lf 1026907584915603486) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 135804653068487) (lf 1022425976460066828) (lf 135804653068487) (lf 135804653068487)) (node (lf 1777849) (lf 990910674807488526) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1204363) (lf 3440943) (lf 990882088712699936) (lf 1204363)) (node (lf 125906229469349) (lf 125351842578437) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 95665028546606) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 124809335046180) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 972881984928546864) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 1035926877187244060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 1026922977138868282) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 1022431477776384068) (lf 1941675) (lf 1941675))) (node (node (lf 945853788350218387) (lf 126450682527749) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 797232803100295312) (lf 8412499010814847860766) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 963886882651390098) (lf 1035944470984310868) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056439) (lf 7674638245168773726220) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501074954) (lf 1026919680013271092) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 1126004373065261234) (lf 810742499382820908) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1549287205720621080) (lf 1022424877082640398) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1720444884832075870) (lf 8191075026037589147668) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 122887) (lf 3506491) (lf 972880884343177248) (lf 122887)) (node (lf 1035923583082487942) (lf 8456634373) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 7896134304032744914996) (lf 7047159881) (lf 7047159881)) (node (lf 9003056068993060733092) (lf 1022418282294476848) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 43433863667727) (lf 3375473) (lf 990910677626060856) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 1026932871938015260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300615) (lf 8486466156383682871372) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 1044959922079203408) (lf 8389501029) (lf 8389501029))) (node (node (lf 954862087250813060) (lf 918821194462494750) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638464533) (lf 918821191442595870) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 117656200904790) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564533) (lf 8191020979543525720078) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 963882479369502796) (lf 52228882882575) (lf 52228882882575)) (node (lf 21475295280) (lf 963864884297777196) (lf 21475295280) (lf 21475295280)) (node (lf 14832795852) (lf 120956211978260) (lf 14832795852) (lf 14832795852)) (node (lf 3326217) (lf 120958896734228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3211591) (lf 8560289137286418513952) (lf 598057)) (node (lf 15637749927) (lf 1026907583170199580) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 98964502954036) (lf 6107553867) (lf 6107553867)) (node (lf 9076843046387410583718) (lf 1044959919931719728) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 127558114328680) (lf 7600842271574514024582)) (node (lf 105015240155307) (lf 116555749425180) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125265038) (lf 954876378217087054) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 846758103201513484) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410071) (lf 86870479323166) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 954849990743326750) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 126452293828710) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 8191075022739054264334) (lf 2023639) (lf 2023639))) (node (node (lf 1318945) (lf 113258758373454) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 94566456721452) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 1022431474689376278) (lf 14966972575) (lf 14966972575)) (node (lf 3326229) (lf 7674566193072293806102) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286727) (lf 3326245) (lf 8191237156723686408214) (lf 286727)) (node (lf 1351717) (lf 126450683035653) (lf 1351717) (lf 1351717)) (node (lf 47834057990211) (lf 8412670156396781273134) (lf 47834057990211) (lf 47834057990211)) (node (lf 14564335777) (lf 138003474546720) (lf 14564335777) (lf 14564335777))) (node (node (lf 122891) (lf 3211609) (lf 999920074696146982) (lf 122891)) (node (lf 12550791339) (lf 1026916379263352860) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 954865383100809274) (lf 121509793849485) (lf 121509793849485)) (node (lf 893003) (lf 124809469460574) (lf 893003) (lf 893003))) (node (node (lf 14027071633) (lf 98965106622492) (lf 999920077514719312) (lf 14027071633)) (node (lf 3288719405) (lf 6862963501421172195358) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 113258154393678) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 990879888347234316) (lf 974947) (lf 974947))) (node (node (lf 6107160605) (lf 1035923578652311557) (lf 6107160605) (lf 6107160605)) (node (lf 466985) (lf 86869741010974) (lf 466985) (lf 466985)) (node (lf 9076798002144061571270) (lf 138003474382860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 6789077440436839301140) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3375413) (lf 6789194540624220913696) (lf 1597587)) (node (lf 8412526037914533249156) (lf 125353252061284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 1026916380874407982) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 1022413883576811558) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112709673787531) (lf 3457381) (lf 990899681972748336) (lf 112709673787531)) (node (lf 103915460059301) (lf 918836583665713180) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1035930177198932026) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 1022439174357893188) (lf 1958059) (lf 1958059))) (node (node (lf 46732801155093) (lf 8321728517) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318323159184) (lf 783713205037154334) (lf 97318323159184) (lf 97318323159184)) (node (lf 64327403610133) (lf 1026938369496268886) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056419) (lf 846777894411108364) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 98964972994612) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399665325) (lf 837764097147093036) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777879) (lf 138003474399246) (lf 1777879) (lf 1777879)) (node (lf 3260675) (lf 990882087907393556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1171591) (lf 3408193) (lf 936853186835775520) (lf 1171591)) (node (lf 3288670247) (lf 8456732677) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 927840487741177908) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 138001327194160) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590043142) (lf 3482023) (lf 122058542907486) (lf 81605370723245044590043142)) (node (lf 8707709976289488437388) (lf 954876376337989660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 112157702963276) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 1022439175700070488) (lf 8389500973) (lf 8389500973))) (node (node (lf 87421443301523) (lf 86867458637829) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568007182266614972436) (lf 7822347315643144585246) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206597) (lf 125352782102618) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007221) (lf 846759202847375374) (lf 2007221) (lf 2007221))) (node (node (lf 105014166282383) (lf 112157702848517) (lf 105014166282383) (lf 105014166282383)) (node (lf 175925618933792) (lf 1035922479141044268) (lf 175925618933792) (lf 175925618933792)) (node (lf 52232909938719) (lf 1022439171136667668) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260685) (lf 990899680093700116) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3375437) (lf 990888686051000356) (lf 1384583)) (node (lf 12416589993) (lf 837764092583575580) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 1035926878798266420) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498697) (lf 1022425979412856888) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473615) (lf 3539325) (lf 7969930296323065118788) (lf 3288473615)) (node (lf 105015240155279) (lf 117655261069340) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434513) (lf 8412679181188222074958) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 7969660049559096819724) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893717) (lf 954857684640038917) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 8486466131094915432478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1022395190134030348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023609) (lf 846773496498749454) (lf 2023609) (lf 2023609))) (node (node (lf 2214830105) (lf 1035944469373550597) (lf 2214830105) (lf 2214830105)) (node (lf 97926090784102505085681668) (lf 810743596478529582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967087313) (lf 1130525562327777302) (lf 14967087313) (lf 14967087313)) (node (lf 3277079) (lf 8560009908611962896406) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 8191291199919214952470) (lf 548875)) (node (lf 88255274378863047984037892) (lf 8322236421) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 954858786970566702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 1022413883442593828) (lf 1859683) (lf 1859683))) (node (node (lf 13624254603) (lf 3359067) (lf 104466222546992) (lf 13624254603)) (node (lf 1417261) (lf 95665967710236) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 963872582355566650) (lf 121510062301325) (lf 121510062301325)) (node (lf 909355) (lf 124807858864198) (lf 909355) (lf 909355))) (node (node (lf 172051) (lf 113258757996572) (lf 1044956074325377112) (lf 172051)) (node (lf 3288703017) (lf 7895981169550786134046) (lf 3288703017) (lf 3288703017)) (node (lf 5839151171) (lf 1026937269984641108) (lf 5839151171) (lf 5839151171)) (node (lf 811059) (lf 990882087370522636) (lf 811059) (lf 811059))) (node (node (lf 6107144203) (lf 95665833492485) (lf 6107144203) (lf 6107144203)) (node (lf 12416622761) (lf 783720899202629676) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756268) (lf 6125039689778361270292) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 106501) (lf 3359031) (lf 990888685782564896) (lf 106501)) (node (lf 6912548903) (lf 126451354222597) (lf 6912548903) (lf 6912548903)) (node (lf 5436416071) (lf 1035923580263383086) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132933) (lf 1022424878693253158) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918813498284261508) (lf 3457383) (lf 990910677089189936) (lf 918813498284261508)) (node (lf 97318390243469) (lf 102260621656092) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 102263038115898) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 124809335324742) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 8455946245) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 483379) (lf 810734802667208734) (lf 483379) (lf 483379)) (node (lf 12544308434414017740820) (lf 117656200626262) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 120959030886412) (lf 1859763) (lf 1859763))) (node (node (lf 2214846479) (lf 954865384510095418) (lf 2214846479) (lf 2214846479)) (node (lf 105015911243935) (lf 7896134299634698403884) (lf 105015911243935) (lf 105015911243935)) (node (lf 1777877) (lf 1022418280415428628) (lf 1777877) (lf 1777877)) (node (lf 3514795) (lf 990888684977258516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3547567) (lf 990899680899006496) (lf 139271)) (node (lf 3825541157) (lf 774706000279355420) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 954862085505450036) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 1022425978875985968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 96217938911371) (lf 3424627) (lf 120960239239248) (lf 96217938911371)) (node (lf 26941189316623) (lf 1035941170838618140) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 1026932873683042380) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906480301) (lf 138003609256030) (lf 15906480301) (lf 15906480301))) (node (node (lf 711652314142883974) (lf 1035914784774340638) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740181) (lf 927828392173748254) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 8322416730) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 8191029986742780477454) (lf 2023543) (lf 2023543))) (node (node (lf 122606218043535) (lf 112159112527948) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 1026915280557473836) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418639) (lf 1022408384944848918) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 8560262109091584475156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3457359) (lf 990910676283883556) (lf 1384581)) (node (lf 1400875) (lf 963864884028997660) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 7896125300132025040954) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227497) (lf 138003474743352) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5435957261) (lf 3441023) (lf 990910678431367236) (lf 5435957261)) (node (lf 105015105904783) (lf 7516930076) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396576851988690042896) (lf 963883578411368526) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407076245678) (lf 5903633720499123699724) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10268893333) (lf 1035922481221517356) (lf 10268893333) (lf 10268893333)) (node (lf 3825524759) (lf 1026907583170691102) (lf 3825524759) (lf 3825524759)) (node (lf 122610110881991) (lf 1022407284762116108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007273) (lf 972880883135217678) (lf 2007273) (lf 2007273))) (node (node (lf 10805829777) (lf 116557159039060) (lf 10805829777) (lf 10805829777)) (node (lf 125907840311491) (lf 810743598894448686) (lf 125907840311491) (lf 125907840311491)) (node (lf 1827033) (lf 1022413883174158368) (lf 1827033) (lf 1827033)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 8560289131788860375062) (lf 1204357)) (node (lf 125905692565667) (lf 8926511194) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 963865986091106350) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 138001461313572) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3490139) (lf 972880885416919088) (lf 1155085)) (node (lf 59926403915789) (lf 954862082686615580) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 102262098313274) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 124809469476958) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 117656804573212) (lf 12013707411) (lf 12013707411)) (node (lf 7583703057) (lf 774706005648179230) (lf 7583703057) (lf 7583703057)) (node (lf 14295916739) (lf 116556688998484) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 6789194529629104635916) (lf 2056437) (lf 2056437))) (node (node (lf 6107389963) (lf 95665967710215) (lf 6107389963) (lf 6107389963)) (node (lf 1414197357163462698) (lf 783720901618548780) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 12691760790363645214744) (lf 1022418280012775438) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436586065756268) (lf 855771900062990356) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1155205) (lf 3359035) (lf 990893083829141536) (lf 1155205)) (node (lf 127005338427555) (lf 126452293746693) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 837768495193604148) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 124809335062566) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171471) (lf 3359083) (lf 999902483718062136) (lf 1171471)) (node (lf 130304812884133) (lf 102263037575196) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 927853681880711244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 120960238510160) (lf 7584194661) (lf 7584194661))) (node (node (lf 117110136316053) (lf 774706006386376734) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 837756399626174494) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785989) (lf 1035945569556414550) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 999920072951316492) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 102263037575173) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015844126878) (lf 927836089694666796) (lf 105015844126878) (lf 105015844126878)) (node (lf 6376087635) (lf 1022424877485293588) (lf 6376087635) (lf 6376087635)) (node (lf 3211529) (lf 990893083023835156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3227973) (lf 8191291205416773091360) (lf 335889)) (node (lf 7046897705) (lf 927828389891653660) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 963869284625989684) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 124809335144496) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 120959433949252) (lf 6420178585566483398790)) (node (lf 11142328842871013457958) (lf 963886874261880860) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8781650092566125297862) (lf 112158642667596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 5903624713299868942348) (lf 8523751535) (lf 8523751535))) (node (node (lf 963857191810515078) (lf 86870479306782) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 954849988461625374) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 125352647983204) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 846764700405596174) (lf 7986798679) (lf 7986798679))) (node (node (lf 999903581619609750) (lf 113255738097669) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8338874188302428700867) (lf 1035922480617537580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913288357382577635358) (lf 138001326981142) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3178773) (lf 6789122477532624715798) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646737) (lf 3244369) (lf 990888686185218086) (lf 1646737)) (node (lf 3959808043) (lf 94566321848348) (lf 3959808043) (lf 3959808043)) (node (lf 12248998395249496195084) (lf 918836587021303866) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257893) (lf 124807724630084) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 8926494727) (lf 990906280519008326) (lf 9731956877)) (node (lf 131404458745999) (lf 125352647884828) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 8486529207877977800782) (lf 14027448525) (lf 14027448525)) (node (lf 13577312605488510992432) (lf 8191029985643268849676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780629) (lf 94566321848325) (lf 10805780629) (lf 10805780629)) (node (lf 1396146674166186006) (lf 86869875048478) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 135804250415255) (lf 1022418279878557708) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443580601) (lf 7969885230639977381902) (lf 16443580601) (lf 16443580601))) (node (node (lf 2885984291) (lf 117656670568534) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 918829989817319470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826977) (lf 138001327063072) (lf 1826977) (lf 1826977)) (node (lf 3244321) (lf 7969822184643240591382) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 120959030968342) (lf 548869)) (node (lf 11476983971) (lf 117656200593413) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 927837189072076846) (lf 1630279) (lf 1630279)) (node (lf 14832771233) (lf 1022431475360464928) (lf 14832771233) (lf 14832771233))) (node (node (lf 1138699) (lf 3424599) (lf 990899681301659686) (lf 1138699)) (node (lf 12550774955) (lf 954858784151683100) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 927843786141843514) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 14765490275) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456909) (lf 95666437472284) (lf 990910679236673616) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 8322416668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 1035941172449427534) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 855771899526119436) (lf 958563) (lf 958563))) (node (node (lf 14564139161) (lf 963865986695086126) (lf 14564139161) (lf 14564139161)) (node (lf 1396180759026647062) (lf 1035914783230836766) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 15638143161) (lf 8191327224318187470862) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1335435) (lf 3457327) (lf 6494001599448057430048) (lf 1335435)) (node (lf 125906229502117) (lf 125353251962980) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 95665833852974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328477483045) (lf 138003474579492) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 120959031181360) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 98963563118620) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898132620) (lf 1026922977944174650) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 1022435875822960708) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 126452897726492) (lf 1220629) (lf 1220629)) (node (lf 97318457409704) (lf 8486285987109820284958) (lf 97318457409704) (lf 97318457409704)) (node (lf 1744981) (lf 116556554960980) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 7969786150348663422988) (lf 2023651) (lf 2023651))) (node (node (lf 2214830101) (lf 1035926877187244037) (lf 2214830101) (lf 2214830101)) (node (lf 1126004373065261226) (lf 7600896322462261133356) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384981) (lf 1022431474152505358) (lf 14564384981) (lf 14564384981)) (node (lf 14093884496544902529118) (lf 8560009907512451268628) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 188423) (lf 3522875) (lf 120958896832544) (lf 188423)) (node (lf 1035923583015338118) (lf 8926511216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 927840485325258804) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 103365904982064) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81604190059559036492267526) (lf 3408241) (lf 999920075904106552) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 112157702848540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300559) (lf 963882477960216652) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 120960775381080) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 927828393717252126) (lf 1237015) (lf 1237015)) (node (lf 11363446580124630417428) (lf 918821192918990878) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 134704738771141) (lf 1035953265466703962) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852433461) (lf 5903633721598635327502) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357582479) (lf 112156226453509) (lf 88521357582479) (lf 88521357582479)) (node (lf 21475295264) (lf 963864885774172204) (lf 21475295264) (lf 21475295264)) (node (lf 1826911) (lf 124809334915092) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 936853186030469140) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014184452) (lf 3227975) (lf 6789149506826970382372) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 86868935032860) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 1026919679543509044) (lf 6107521035) (lf 6107521035)) (node (lf 9076870067985174806694) (lf 124807187726392) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3441021) (lf 7674737355146901635140) (lf 1187857)) (node (lf 97318524510351) (lf 116556554731548) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 954876379022393422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 855765302456254476) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 783720902222528556) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 954849990877544478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 126452293927014) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 846767998940528654) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846493) (lf 113258154016773) (lf 2214846493) (lf 2214846493)) (node (lf 55530505183301) (lf 7527082325669036064814) (lf 55530505183301) (lf 55530505183301)) (node (lf 122609976598687) (lf 1022435872735952918) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162391) (lf 7969714098252183502870) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 990900779739562006) (lf 548871)) (node (lf 55528894308389) (lf 7516930053) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 8486457132691753697326) (lf 56630687948871) (lf 56630687948871)) (node (lf 1777825) (lf 1022439171941974048) (lf 1777825) (lf 1777825))) (node (node (lf 5033287691) (lf 3227993) (lf 846777896827027504) (lf 5033287691)) (node (lf 11745452171) (lf 1035923578652311580) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 954865383906115642) (lf 121510062301381) (lf 121510062301381)) (node (lf 892971) (lf 127558584074344) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 102263641554972) (lf 1044956073788506192) (lf 14027202705)) (node (lf 62125695688749) (lf 7527046288075924013086) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 963886874530332756) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931))) (node (node (lf 3959660563) (lf 95666438012974) (lf 3959660563) (lf 3959660563)) (node (lf 466969) (lf 86869875228702) (lf 466969) (lf 466969)) (node (lf 8191327264458147414166) (lf 1022439170599796748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 846759203250028564) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3391797) (lf 846773497706709024) (lf 1597603)) (node (lf 8412526040113556504708) (lf 125352782102533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 1026916381008625710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 1022418281623388198) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835723) (lf 3359079) (lf 8191237171017337569328) (lf 112711552835723)) (node (lf 95119232770189) (lf 927843783054671900) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784587) (lf 1035930177333149754) (lf 52232238784587) (lf 52232238784587)) (node (lf 1859787) (lf 1044959921273897028) (lf 1859787) (lf 1859787))) (node (node (lf 46732801187861) (lf 8926494748) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 7896017198347805163550) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 1035945568885227606) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056403) (lf 990893082486964236) (lf 2056403) (lf 2056403))) (node (node (lf 1279039888305586188) (lf 98964973010996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685099188) (lf 7896125292435443646508) (lf 12685099188) (lf 12685099188)) (node (lf 14564384921) (lf 1022405086275698708) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 846773496901402644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3440961) (lf 972881983854805024) (lf 1237127)) (node (lf 3825541159) (lf 8926511228) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 7896161325630509187124) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 104465416609840) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044522893318) (lf 3539313) (lf 891820490975920196) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 963883575726948380) (lf 1433647) (lf 1433647)) (node (lf 122609573945487) (lf 112158508269644) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315497005) (lf 1044959922616074328) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879251) (lf 86870479028254) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363716797751741415444) (lf 7896134291938117009438) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510330671253) (lf 126451354222682) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 855766402102116366) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326799) (lf 112159112429644) (lf 122606352326799) (lf 122606352326799)) (node (lf 4765294659) (lf 94565516918828) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 1044959918052671508) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 990900779605344276) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3391821) (lf 990893084097576996) (lf 1646727)) (node (lf 15637815465) (lf 918828887084204060) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 98964368916532) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 1022431476971077688) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957263) (lf 3359103) (lf 990906280384790596) (lf 5435957263)) (node (lf 131404458762415) (lf 117656066375708) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 8486466157483194499150) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 990873291277369356) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825475609) (lf 954857687928700972) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 963857189192777758) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 1022398488668962828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577798361) (lf 7674638246268285353998) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214830097) (lf 116555749425157) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115941660810297348) (lf 8486313017503677579310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827037) (lf 1044959918186889238) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 990882088041611286) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 990910675344359446) (lf 548883)) (node (lf 88255274414891845003001860) (lf 8926494810) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 963865983809404974) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827491) (lf 1022418281489170468) (lf 827491) (lf 827491))) (node (node (lf 11476787339) (lf 3391835) (lf 882808892869345328) (lf 11476787339)) (node (lf 26941055131661) (lf 837768490630152220) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 963872583160873018) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 124808529952848) (lf 811051) (lf 811051))) (node (node (lf 188435) (lf 116553869918213) (lf 1044957174105440350) (lf 188435)) (node (lf 3288702993) (lf 774706003366477854) (lf 3288702993) (lf 3288702993)) (node (lf 5839151123) (lf 1035944469373599828) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 6494001588452941152268) (lf 679987) (lf 679987))) (node (node (lf 6107389981) (lf 95666438111278) (lf 6107389981) (lf 6107389981)) (node (lf 12416622745) (lf 8486285994806401679404) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1022405085873045518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 6493974571253223391252) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 172037) (lf 3408183) (lf 8191147090228696973344) (lf 172037)) (node (lf 6912598055) (lf 126452763590758) (lf 6912598055) (lf 6912598055)) (node (lf 5973286983) (lf 95665834033198) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132901) (lf 1022425978204897318) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 999920075367235632) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 1026922976333217820) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 927853679464792140) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 1022439174492110918) (lf 1663147) (lf 1663147))) (node (node (lf 83418980840616371656237060) (lf 8926511132) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417827) (lf 810734802801426462) (lf 417827) (lf 417827)) (node (lf 12544308436063486509076) (lf 8486529212276024311894) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1728691) (lf 990899679556829196) (lf 1728691) (lf 1728691))) (node (node (lf 6375612447) (lf 102263507779642) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 927836087278747692) (lf 105015844126878) (lf 105015844126878)) (node (lf 14564368537) (lf 124807187431444) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 846777894947979284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204805) (lf 3424579) (lf 990900780410650656) (lf 204805)) (node (lf 7046766629) (lf 783713199668314140) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 963869282344288308) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288199) (lf 1022431476434206768) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 113810124955787) (lf 3506547) (lf 120960776110168) (lf 113810124955787)) (node (lf 61026184060967) (lf 113257214492700) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609439662223) (lf 1035940072803582028) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307430383788) (lf 127558584336488) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7895918115861830975622) (lf 86870479208478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996995733) (lf 927828392979054622) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 8456634458) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 6125039686479826386958) (lf 8523800679) (lf 8523800679))) (node (node (lf 122608365592719) (lf 112158642372613) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161584323) (lf 1026915281362780204) (lf 14161584323) (lf 14161584323)) (node (lf 52232641437727) (lf 1022413882503069718) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260687) (lf 999920073488187412) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646725) (lf 3490127) (lf 999920074561929252) (lf 1646725)) (node (lf 3154485291) (lf 94564040146972) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 918836584605384762) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 1022439173552586808) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288604689) (lf 3473791) (lf 8560262135479863541828) (lf 3288604689)) (node (lf 105015105872015) (lf 8322236444) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226540220432) (lf 113257214591054) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856913489) (lf 846759202713157644) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805780631) (lf 94566926385196) (lf 10805780631) (lf 10805780631)) (node (lf 7986421799) (lf 1035914782559649822) (lf 7986421799) (lf 7986421799)) (node (lf 122610110881943) (lf 1022408384273760268) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007257) (lf 120958896685070) (lf 2007257) (lf 2007257))) (node (node (lf 88521290481808) (lf 116557159055444) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747322053) (lf 837765195719196718) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967054497) (lf 1022418281220735008) (lf 14967054497) (lf 14967054497)) (node (lf 3490077) (lf 846773497035620374) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 6125057710773940551712) (lf 1138823)) (node (lf 125906229436579) (lf 8456454151) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 963865986225324078) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 1022424878559035428) (lf 1892579) (lf 1892579))) (node (node (lf 24740957921293) (lf 3539291) (lf 120958896963632) (lf 24740957921293)) (node (lf 11068262641749675245580) (lf 963869282075574300) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306960629901) (lf 102262903619642) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 138003609010270) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 6040027141) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 774706005782396958) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 1026937270790029396) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 846773496364531724) (lf 2007267) (lf 2007267))) (node (node (lf 10404224882845128212490) (lf 954862082686615557) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 105016045559987) (lf 7600869300864496861228) (lf 105016045559987) (lf 105016045559987)) (node (lf 1549287205854937112) (lf 124807187382286) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 14093884496544902529118) (lf 7674566191972782178324) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1220741) (lf 3391803) (lf 104466222415904) (lf 1220741)) (node (lf 783718705347707014) (lf 126452897923174) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 7896125296833490157620) (lf 7047028805) (lf 7047028805)) (node (lf 130307497435301) (lf 138003474595878) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 25840603766799) (lf 3391851) (lf 120959031246904) (lf 25840603766799)) (node (lf 130303739076749) (lf 927853678659469340) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 954875277229064268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 124809335406672) (lf 8389533805) (lf 8389533805))) (node (node (lf 810731505810817156) (lf 783713205641134110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 837756400431480862) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785941) (lf 1035945570495938646) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 5903624714399380570126) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563215) (lf 102263507894330) (lf 2080563215) (lf 2080563215)) (node (lf 12819218590) (lf 954857685043019820) (lf 12819218590) (lf 12819218590)) (node (lf 6376087627) (lf 1022425976996937748) (lf 6376087627) (lf 6376087627)) (node (lf 3227913) (lf 104466222317588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3260741) (lf 990910676015448096) (lf 598033)) (node (lf 11342766245) (lf 954849988058529820) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 963869284760207412) (lf 5302231115) (lf 5302231115)) (node (lf 135805189808295) (lf 138003474677808) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 120960239255632) (lf 7600770206283894702214)) (node (lf 11142328842871013457934) (lf 116554273030172) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8191291231262545068174) (lf 112158642765900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 6124985642184786214924) (lf 7584211023) (lf 7584211023))) (node (node (lf 1253401) (lf 86869874556933) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 8412670147600688250910) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 125352782200932) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 855771899660337166) (lf 974951) (lf 974951))) (node (node (lf 999903581619609742) (lf 113258758094926) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 1035922480751755308) (lf 1613893) (lf 1613893)) (node (lf 12913288357382577569822) (lf 138001461198870) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195157) (lf 846764700942467094) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384601) (lf 3293521) (lf 8560081975002093977638) (lf 1384601)) (node (lf 3959775267) (lf 94566456066076) (lf 3959775267) (lf 3959775267)) (node (lf 100344827885064449117683724) (lf 7822347331036307374138) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257865) (lf 124807858847814) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715087) (lf 8926511111) (lf 990910678565584966) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 125352782102556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 1026933972255146062) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 6125039685380314759180) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 94566926483500) (lf 12416393365) (lf 12416393365)) (node (lf 1396180759429398566) (lf 8486529181489698734110) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 122609976631495) (lf 124807187365900) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443449529) (lf 990900779202691086) (lf 16443449529) (lf 16443449529))) (node (node (lf 2886000675) (lf 117655261069319) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 918829989951537198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832836817) (lf 124807321747488) (lf 14832836817) (lf 14832836817)) (node (lf 3277089) (lf 990893083158052886) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 999903580947988502) (lf 90119)) (node (lf 12013854883) (lf 117656804900950) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 927837189206294574) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 1022435873407041568) (lf 1810593) (lf 1810593))) (node (node (lf 1006739467) (lf 3490135) (lf 990906278371524646) (lf 1006739467)) (node (lf 11611234443) (lf 963865983540641820) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 927843786276061242) (lf 121509793849541) (lf 121509793849541)) (node (lf 909421) (lf 15235514556) (lf 909421) (lf 909421))) (node (node (lf 14026940557) (lf 95666571690012) (lf 8191327260602071187536) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 8456634396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 941365585509941392) (lf 113258020077646) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958547) (lf 7674566187574735667212) (lf 958547) (lf 958547))) (node (node (lf 7969822190145161576596) (lf 95663551791109) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 1035914784036143134) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 1022435872064864268) (lf 135804653068439) (lf 135804653068439)) (node (lf 1108019664322756792) (lf 999920073085534222) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1597579) (lf 3522863) (lf 855775199403229216) (lf 1597579)) (node (lf 6641602578041397330052) (lf 125351842578439) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 95665968070702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 1022439172210409508) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017453136398098436) (lf 3391845) (lf 999903582692818992) (lf 81000834017453136398098436)) (node (lf 103915728511147) (lf 98964368424988) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 1026922978078392378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 124809335308356) (lf 2056431) (lf 2056431))) (node (node (lf 29139004497941) (lf 7516422151) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409680) (lf 783713204097630238) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369429) (lf 116556689178708) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 990888684440387596) (lf 2023635) (lf 2023635))) (node (node (lf 2214830093) (lf 98964972896308) (lf 2214830093) (lf 2214830093)) (node (lf 1126003273486450858) (lf 837764094731173932) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564384981) (lf 1022435872199081998) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 6789140490831622602772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3350935) (lf 999902482107449376) (lf 319495)) (node (lf 1384489) (lf 8456634375) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 927840486801653812) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 124807187660848) (lf 1892455) (lf 1892455))) (node (node (lf 81605370651179753903570950) (lf 3441009) (lf 118760008024152) (lf 81605370651179753903570950)) (node (lf 8707709976289488486540) (lf 112158508154908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945543) (lf 963882478765523020) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693613) (lf 124809335472216) (lf 7315693613) (lf 7315693613))) (node (node (lf 5838725143) (lf 954849991481524254) (lf 5838725143) (lf 5838725143)) (node (lf 11363716797751741530148) (lf 918821193724297246) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311307415701) (lf 125351842578522) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007269) (lf 6124994650483552600078) (lf 2007269) (lf 2007269))) (node (node (lf 105014166282391) (lf 112159112249420) (lf 105014166282391) (lf 105014166282391)) (node (lf 21475229728) (lf 963864886579478572) (lf 21475229728) (lf 21475229728)) (node (lf 52232909938767) (lf 120956212174868) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195149) (lf 120959030951956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3260743) (lf 990883188492779556) (lf 1187975)) (node (lf 12416524453) (lf 86869740339228) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1035926877858742324) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 124807321944120) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3473789) (lf 990900782826569796) (lf 1140973581)) (node (lf 105015240155303) (lf 116556688949276) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 954876379156611150) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 7231790286609372577804) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797333) (lf 810742499852582956) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 963857187716382750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 8456732784) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023657) (lf 7305658328797149446158) (lf 2023657) (lf 2023657))) (node (node (lf 2214846489) (lf 116554273030149) (lf 2214846489) (lf 2214846489)) (node (lf 55531042054213) (lf 7600869301964008489006) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609909481630) (lf 124809334931478) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211543) (lf 990879889018322966) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8191246163922941165590) (lf 155659)) (node (lf 55528894341157) (lf 8926396506) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 954858786031042606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1712289) (lf 1044959918857977888) (lf 1712289) (lf 1712289))) (node (node (lf 9597722763) (lf 3277145) (lf 990893084902883376) (lf 9597722763)) (node (lf 12550758563) (lf 95665028186140) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 954865384040333370) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 138004280082536) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 112155286536199) (lf 8560289163674697580624) (lf 1204243)) (node (lf 3288719401) (lf 7600833264370896437278) (lf 3288719401) (lf 3288719401)) (node (lf 5704933443) (lf 963886876812034132) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 8560009903114404757516) (lf 974899) (lf 974899))) (node (node (lf 6107144211) (lf 95665028186119) (lf 6107144211) (lf 6107144211)) (node (lf 3825639465) (lf 86869875327006) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 1044959917515800588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 7969669061156398088212) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7231916398394055458848) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 125353252077668) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1035923579323858990) (lf 1646665) (lf 1646665)) (node (lf 107598382910851810972958756) (lf 124807187578918) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 112711552868493) (lf 3408231) (lf 990900781484392496) (lf 112711552868493)) (node (lf 103915460059277) (lf 954865381221548060) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523139599) (lf 102262903799866) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859755) (lf 1022431477910601798) (lf 1859755) (lf 1859755))) (node (node (lf 83417800140907063963435012) (lf 8321728519) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 810734800385507358) (lf 434227) (lf 434227)) (node (lf 12544308436063486623764) (lf 117655261102166) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056371) (lf 120958896668684) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 98965107228724) (lf 1302559) (lf 1302559)) (node (lf 12685099180) (lf 918828889500385324) (lf 12685099180) (lf 12685099180)) (node (lf 14564384969) (lf 1022408384810631188) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 855780696156143636) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1368199) (lf 3473729) (lf 120959031050272) (lf 1368199)) (node (lf 7046766631) (lf 8456732679) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 954862083089530932) (lf 14564270277) (lf 14564270277)) (node (lf 108203214755541699262988326) (lf 104465416806448) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 113810124972175) (lf 3359091) (lf 972885284268736580) (lf 113810124972175)) (node (lf 26941189349415) (lf 113255738097692) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 112158642487372) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 122060555444318) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171548823) (lf 1026907585519583262) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447603) (lf 927828390697353246) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704470204565) (lf 126452159529050) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 7305586271203111387150) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 112157702848519) (lf 122608365609119) (lf 122608365609119)) (node (lf 97322144410151951708749891) (lf 94566322225196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909873183) (lf 1022405086409916438) (lf 52232909873183) (lf 52232909873183)) (node (lf 3162383) (lf 990906277163565076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3440973) (lf 120959031083044) (lf 1187973)) (node (lf 15637881001) (lf 927836086473162780) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 98964503134260) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 1022435875017654328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 3383707) (lf 8191291225207982391364) (lf 2214731789)) (node (lf 131403519221903) (lf 117656200593436) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418129) (lf 963883577471844430) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 8191020978444014092300) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 1026915279751708679) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 963857189998084126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 1022399588180606988) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798329) (lf 990888684574605326) (lf 16577798329) (lf 16577798329))) (node (node (lf 10625473221738958618640) (lf 116557158940756) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681115943860034904068) (lf 810743597954924590) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967087265) (lf 1022407286104293408) (lf 14967087265) (lf 14967087265)) (node (lf 3326231) (lf 8191093041535610290198) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 999920073622405142) (lf 548899)) (node (lf 88255274414894044227608580) (lf 9060712538) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393167559) (lf 8412679163596036030510) (lf 118211393167559) (lf 118211393167559)) (node (lf 843875) (lf 124807187562532) (lf 843875) (lf 843875))) (node (node (lf 13624270987) (lf 3440987) (lf 891816092124102704) (lf 13624270987)) (node (lf 24741897609229) (lf 918833285130780700) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 963872583295090746) (lf 130306960629957) (lf 130306960629957)) (node (lf 614443) (lf 124809066823768) (lf 614443) (lf 614443))) (node (node (lf 5570224147) (lf 116553869918215) (lf 5570224147) (lf 5570224147)) (node (lf 7583703085) (lf 8486276979910565527582) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 116555749474388) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 855775198061051916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6107389983) (lf 95665833492487) (lf 6107389983) (lf 6107389983)) (node (lf 101716906541208) (lf 783720900679024684) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 208915598884980) (lf 6789122476433113088020) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 303109) (lf 3424567) (lf 846777895753285664) (lf 303109)) (node (lf 88859811084653856798556166) (lf 126451354222599) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 95665968250926) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644037) (lf 1022431475763118118) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 918828891447050372) (lf 3309929) (lf 104466222612536) (lf 918828891447050372)) (node (lf 130304812916909) (lf 102262098051100) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232104534031) (lf 927853680941187148) (lf 52232104534031) (lf 52232104534031)) (node (lf 9224444023323630321834) (lf 1044959921408114758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 117108257235091) (lf 8455946247) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 7600896314765679738910) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 1026938371106963542) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 990906276626694156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022421519) (lf 102262903357445) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819316910) (lf 927836088755142700) (lf 12819316910) (lf 12819316910)) (node (lf 1777865) (lf 138001326964756) (lf 1777865) (lf 1777865)) (node (lf 3383707) (lf 855785094202720276) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598021) (lf 3178821) (lf 8191246169420499304480) (lf 598021)) (node (lf 3825606697) (lf 810734797835190300) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 8412679166894570913844) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288167) (lf 1022435874480783408) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 113811198697611) (lf 3252619) (lf 999917877149286488) (lf 113811198697611)) (node (lf 61026184060943) (lf 113258019799068) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532684431) (lf 1035940072937799756) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1044959923018727518) (lf 1957999) (lf 1957999))) (node (node (lf 963853893275631750) (lf 86869740339205) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447589) (lf 927828393113272350) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 8456732762) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 6493974567954688507918) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771900802154638) (lf 112159112544332) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624729795) (lf 1026915281496997932) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 1022418280549646358) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293455) (lf 1044956069761974292) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253521) (lf 3178833) (lf 6789194543922755797030) (lf 1253521)) (node (lf 3020251171) (lf 1035922479140667420) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 918836586081779770) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960348811304) (lf 1044959920468590648) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5436088337) (lf 3506559) (lf 999920076709412932) (lf 5436088337)) (node (lf 131404458746023) (lf 8456454172) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716465226540187664) (lf 113258019897422) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129454063665) (lf 855766401967898636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 94565516541959) (lf 12416393367) (lf 12416393367)) (node (lf 7986421783) (lf 86868935524382) (lf 7986421783) (lf 7986421783)) (node (lf 135804250415303) (lf 792710506875322380) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007225) (lf 120959030902798) (lf 2007225) (lf 2007225))) (node (node (lf 1335331) (lf 116556688949255) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 837765196524503086) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 103364831240224) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 990888685111476246) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 6493992592248802672672) (lf 1204359)) (node (lf 99517413531813) (lf 9060728922) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 1026916379263713326) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 1022425978070679588) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3211615) (lf 999902483181191216) (lf 42334217805837)) (node (lf 11068532859376786292772) (lf 98962086723612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132676) (lf 102263037837370) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 127558584090728) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 9060433948) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526761) (lf 7895990176750040891422) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 1026937271729553492) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 10404368998033204068362) (lf 954862085975212084) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 105016045559979) (lf 810742496966901804) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691760790363645214744) (lf 124807321600014) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884832141422) (lf 7969714097152671875092) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1351813) (lf 3440955) (lf 882808891795603488) (lf 1351813)) (node (lf 8486285992611741450374) (lf 8322416645) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 918833288486420532) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 1022439172344627238) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 43432789811215) (lf 3457387) (lf 990899682509619256) (lf 43432789811215)) (node (lf 130304812884109) (lf 963882476215304220) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929432590) (lf 954875278705459276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194637) (lf 138003474939984) (lf 7584194637) (lf 7584194637))) (node (node (lf 954846693886673028) (lf 810734803405406238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824083) (lf 837756400565698590) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 117656066588758) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 846758103335731214) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375596055) (lf 102263037575175) (lf 6375596055) (lf 6375596055)) (node (lf 105015844126878) (lf 954857686519414828) (lf 105015844126878) (lf 105015844126878)) (node (lf 12765696389844703002698) (lf 1022431474555158548) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 936852086518841364) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3342661) (lf 999920074293493792) (lf 335897)) (node (lf 11879653543) (lf 963857187447488540) (lf 11879653543) (lf 11879653543)) (node (lf 5167996995) (lf 98963563429940) (lf 5167996995) (lf 5167996995)) (node (lf 9076870068535266394310) (lf 999895880944042032) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 120960776126552) (lf 7600842263877932630150)) (node (lf 11142328842871013425166) (lf 1026937269984591900) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8781587041621250719886) (lf 7896161339924160348238) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 6493920523659648335884) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677910037) (lf 86870345105438) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 8486457123895660675102) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 125352782299236) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 7674566188674247294990) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843072142) (lf 1035941170838618117) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55530505150531) (lf 94566322405420) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967038159) (lf 1022424877619511318) (lf 14967038159) (lf 14967038159)) (node (lf 3227925) (lf 855771900197208086) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646745) (lf 3342673) (lf 8560118003799113007142) (lf 1646745)) (node (lf 3959775243) (lf 810743593928343580) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386380) (lf 7896134307331279798330) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638257833) (lf 124808529936464) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456911) (lf 86863432089607) (lf 8191327255104513048646) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 126451354222620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 1026933973060452430) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488242360368) (lf 6493974566855176880140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877013) (lf 94566926499884) (lf 14563877013) (lf 14563877013)) (node (lf 1396180759429398550) (lf 1026907583976079390) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 122609976631447) (lf 124807321583628) (lf 122609976631447) (lf 122609976631447)) (node (lf 1908953) (lf 990906276760911886) (lf 1908953) (lf 1908953))) (node (node (lf 3422871587) (lf 117656066375685) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 7822347324439237607470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810649) (lf 138001461280800) (lf 1810649) (lf 1810649)) (node (lf 3326241) (lf 104466222333974) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p39426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a362d3858a9157232c455528b8b66155a3e7c04311b61f3c06352898dc2192a3dec8d70f7a01923ffc87f03de211c3ff525789ee495c032525f80ca497c10852878e761b0c30a836b041618b43ca88a991522364472528582ee020a941c2e7047d4a0644487e591b61f9293fc5b9010549960c0926491a3238c4688716a4d307bc93487e8a4fb49f4098888b0fbb23743ee527d8876168a93dc065014249e693387baa4ef20a445087d6a4eb04440a4519f82f2054a3e3d19f0f8d49ce21484e4a4e30dfc479883791b220da937c74311a723644698716905b238c416526d8b461f4c446c8d7111949ae46d87cea4d3235c3fd5247a4d2491c69852698b92174c67b487990f2499e46e87c6a4cb042404152638216020a675c5c90b9a33aa930c0650426497e40187baa4bb0d641d65257a4ae1ef292dc4f924b3223492bc8d710f549560b587bf80ca1efc4609253911e168a928c341072d201646b8804946328bc5188082a49f0404041524da2360f0a925c1850105492639687230b56163a923c5cd19e1491615a83aea487058c0b8856c8f37448439e879a8ab7094410845538aa61c7c2ad524187b20f442a8523f8d961e6291ec33f067a47d291ac75f2469221646c888490eb228c43a484590a62112459c8cb116523b618582dc90771a8434d84db0c1216323cfc8ed10761c3e3c5879f0e1e0e6a91dd14b11bd46ee3c791baa39f1b048e751c38c2e470a91cc7550dc21e7291bc0ff01b948d60a38384a467103432552318cd21bea917c8ef109148b618583c6a457119c24f522988a2020a3f8c8db0fe1489e3fe91a7a34e0192912c5110ad9486e2d2921aa4471edc3ce51bd834e0a8a45fc6db0f391a6645f869891c31e243ab87a08f631ec4470489589d21bf23dbc78d11da23c43db87b111be22548de868b0f3147563c684610d924752910c28b0d6d487e06c84e0a43b0fe424f520da41a221290dc5190b1d486639087350aa9224e47788928f471b9c3d152178f121b2c1858799078e485647088e31095484e3ac87a0864f146c28e802e864b0c9c03c83248b271b243c9458d8b261c9c2c652118dd2483e3c587590f3d483646c88f2a41711bc236802e8f271e2c3c99209904e481e3c587550dc21e7a328c6170ca1481630e86ed08461d94332520388ce460a900c26304ba19028ffc61d0c4208fa45dc7b711761a6245ec69905b622f4471882091371a6446f88ef11751ece3d9889aa3fb1b248fdc5cd0f1647e43c988df0f6e224c476913ea3f3173423186e70f161c0c383879d229216fa8fbc8e3112947d62358469005d47ce3ce9149a29222528f8c30901360b128f7c2e7065147b618b86faa3d719a432651e9916223ca8f3c61f0c4200ba8f2c7570ba61e728f1c8e710e3232c43851e18d8213a422e809f08fd477e37d91dd91c2238c46251db871a0e0c0b083c8a3b3446446151838da6460a8ebc4610f16475647887b1112a23b43db88df0f261c1c2df51d38db647463c5879ea39f0c5c37e51cd81b20a2c1d98302a397186c3689182904f46c447647b58f6a209a8dfc78b04ea46fa8e4c8231163236445851c784f60b6a8e2c275061a0b6a892d1250d31470e2068650a383041419451bf86161e963d291af05b546f63c685bf0e0e1e5a8ddc33307351e763c5879ca37316fc23f91b5a36a224a8dbc8ed236b23bc43551b3912646c647788de904b232c41251af904a232c47a51ad847a1bbc12051ab809e08f4377915ca35300ec8ce813ca34f23043df51a587a2109a1b7c03f04ba0804115436586ca1c841b751a3809e097c173823c816300ec15a80b0a3431f748cfc8dd0ff1467608e811b0e6d466e19b83a0a33300f43a4874b0285132622384c90a0d465e39487350b15465601e817d010545e632c844b22f1196e30e865b0d6d464e3a78368a3230804114518f8e960da28c6c3690ea218dc1ff518b80a20f5c2338424a313097c12e82c2a30f380c2198e04a30b1114223849ea3071e4414286b6a3031bb48bfc4670d6d45ce1409172a03b092c128901ca2f3013c8bc517d84b2095480f517b809e09840415179848200b421451778b0615f439b5175830207d28b9c6ef060145c6028844b010545be33d822aa2db0ad4195516b8f220ee28b4c35d0e8e08aa8b3c2b922bd45961cb874b06d9458e8af80b322c31b4c161515f807602c2401c8dd1005457612e804f040209028adc2e7009e097c121486191b621828acc50301051e6e345879aa2af1e2c3ac87a4a2ab11540415153a2a61e6c46f87b71076233c1cd86950e2d454e344868d22a31c5c1cd88d311b220fa8a7c6f109c945363b185af0b15452e477883aa2931ec44785147883a00ba8a2c3890789450e19b836ca283076c17581d88c7f186c31f513f8f161b9c231879d0e1a16fa89ec8f9078e21463da8850a2771e64346839aa2730fcc0175137844a44d630d83f90c8944ce39f86cb0f2944c6478883d91c620f2897c331073544b63c58893112a1edc3d888df11e21e4c343879ca2571f3c46d8876a2531e2c3d088f10f62225423086cd22521c442df51298f161ba413a879f224f1a64478912591c622f2891c33d048144863c6850d0b7d447e1e884450e8e1d241ff511d86161ba41e1879f2237212488cc8ef11d933ee36c86dd19f5445e03b807d0655) (ReplayFast.packedGroup 6 0x98c11e5315a3ee16fa989c3eb108e01921fbc6cf07ee18fa988c8d111e14c3e1458306a61b05dc0a9530b84de1a12984c26b072d4c1e2b58885112d4c160be813c87430a2c1d052f58d9e4bd2932d19d02791b163629264a60723c48fb9212a6031b2c3ca479ba3ee1ec43cd52ff8fca1eba97ec5c107f214642d2874d0aa1487627d84670d9e170490e52fb89f6119c26d52f98d921e5297bc6cf0e9a4bd61fc863ea5e71b2494492f1a3661e52964c10101c14a4e4398898a5131444943c4610b7d4a0e1368684a4eb118c2df52738b1a162c2908152a4cb0fa4315523f84ea1a6226ec6a909b948ce1e884288f4f1e9c3d7521388c244828ebc04925e9471602492f2a37f1e2494347a58f161e928dcc78d23714636020918ca2df099c8b751a98f12454a89dc789227545b602592f0a2d3186c96445b180d216c28b1c01d24e51e6e3c4879aa27f05ec8d4511d8076458a7c9c78b223923be3ad92329077177c41d48e38dd246fa46ec6bd23ad236e133916891b3173489f48d78f224a4a46ac78f1f25233e02292749197185c94448c9809e4a0a460c26b24c9156e01b855a91731e2491f48b782ee0e5a456c6df2389229e3c59212914704148b6464f8c2e193a315c6150c5504be01a812e8c97185c3254213806e084a10ac0370429084601b821087d700e41f543ed80720fb2052c0330149028601980a0814700cc05140a78066029a0a4c045029104ce01a8132818b010c06240c980860322063c043018d033602180cc8197010c0654237808e08da09ac03502690fbe01c83ee842f00dc10b4131806a04c2208c0490821104e0248412881f01242074415809210523d0c78b0f41193630b864c9033238c40c486d91c621b2450c8e3114d1f0647787c090cf23bc456483391de20ca3d5c8c10f552176460885c9023230440848079182201a3e5c8c10f951f5646087d490cb2304433485b91ae216a3f4c8d70fd11f7e46b87de90a7235c432481d90a620723fbc8530fed221e45188869107228c44147f591461fd234cc8cb0d31220646588c8879f23641e7482f91b220ba42fc8d91101211e423885e9123211c45c487f908e2242434c84710fd2166423886890ab228445b4829914220a2409c8a11025202645088088f5323743d4480d91ba21623f9c8dd0fe51e9e46d87a68f87236c406471791aa1c5a3e0c8cf0e2d0f3e42a83ce80cb1f0c03247bb8f8201923dcc7bb00c91ebe3dc806480331ebc00c47ab8f5600623d6c7ad00311ea63d48018a3d71b6430b91ea8f471e2c3d1439b8f1e0e6a3ccc7890f3116fe3c685be8c5b1854316462f8c2a18ba318c6150c614b6602892d8a5af012c96b519f809a467a91bc04b246d46ae12e91aaa35b013c8d640b1820a02c2900c61b2401469602891a4a39b1bc48e651e58dce47928cdc7912335464612e9190a2f3098c8bc423d809e08f211fc04f047d09060278240848b013c122442980a210a2216c0510859109e0288426884b0144212442b80a210aa121c04f048508a601f8228a247013c89143a98f220ea205bc03b016d02ce01d80b28413188410443db8c3e0f6a0a0c03d028104fe01e813e827b00f409e40df8096037a071c04b01c5199630e866482ab01340aa4157809a055a0adc04d02b50566026815881c3012c07040db8096036a06ec04b01b902d601d80b4817300ec05c4153809a054a0a1c03d0285190630d86408c87186c32146638c3a198a330c61d0cc1197e30e865e844f00fc113422f807e08ba115c03f045508b601f822c87fb01041fe43fb80820fea200c04108010ffe02083fe8807010420143a18f220e821d1c79107450e963c883a4874f1e441d351338f1244ca322c61b0c894b6e02592daa59f1e249674021807e00828ffc04f23fd447e020911e8f4f1e9c00c52f581f24bce2199256a5e3036c04a92ef812e1ada976c065025e1f743dd52eba5d60c4418b8b98a5d730d41858bdea5d310a430f83d90e6d4b9e77981a91f114b9639b812325bd4b8e3578291051e1cdc970c51f0a4200ba96fc6af25bd49f60b5803924f94b7e356809923cd4b7683c908d06e63fd296dc101098a4b5a96cc4c307ae109a96bc09701b94b56025804f06014b4e96985d30bb22dba969cb550bae33c2968c6c7041e0a7a967c78d0f16355a963d2c7259b01442c652c98c421abc11582c48b63053c2d892c8a5971ba43708c30a4e7009c2379272a58f1d8c2c692c70b1d4b263b1858d0b1e111c963c3d9084d4b1628c8556a5171d2494552c388de035404c527f8b6e49fa960c185072d4afe3a4853b0e6d0086035802104554af67f381bd1ec14aee7e581a91e694ade30b86e50eba4ada95cc27b25694ade11a864ca56b1ba43cfc7890f3d4ab601e804125594ace8e482daa5631cec36187958f121e52957c1e51f31206e465881aa55b16cc2a952ab88c64482917c03d007e1d2c8a1481fa45e207a954cf9503523bfa953d11b078944be13d91ba8f2f1e243cb4f9384f644ba77ecefd03523e4a8d8c2a70d6d1e7e3ca91b10f3d21ce4658872a54b17243ce52a3834a06a478152a191d621441e1527d8a5249f294fc5710e6d4a7613c91baa51f0c2c947529b865e0e241be5299904a210294bc8ef103d4a561248e40a4f349e4032529385ca0bac1d45291a2962122947c27505b5)) (q (ReplayFast.packedGroup 6 0x2a2c39d8a9091bb1ce4482890711ba2a043678a910e7a1cfc5428a7f0b6617041fc85510c8a154c28e821d292d237654888dd15114e0e33d8786950f10348f285d311ea21cc25d48dd951e2a4c38191fd0db62a0c46e873d150a16cc38487030e7217142e48a870ec614642c5858f080a108c0a28a8d23a24f8c4798667106e4e0c3c3539590e2206c23c9395053d527e18b83c2a93b199c18486faa66f1cd4a349337074d48ae27d922aa26f1b4c89b54858cce474418b948511e9526e1b08552a933079489e91d0a92b0cdca4a5497827647d4a455495a2860d9c0be813ea9271af43cc54918c76155aa47d11923a1237646e879ca91b2074466548b8d9e127c253863f020e1a0c3408082a9130b2c1638219050e00baa43c6690c55521644086faa9071c9c3c35481a3b21e729b5c6d126d550ce08f81210ef15096a1983fa8ef31de4a12547f8052008c0a693e4a8fb4674a3353c1868608428c5c429084a462c9e0547b82ae51e6090811f0e6d51de04780fb22be02cca0980db28eb119c3789386a8e71bbc17f5471805207149a5546f8a520444099546d8d361aa425144a989521a84250546b893a122c35b47ff81ee1ffc2795469867a0a3c1d3544588620f34098944507d5519e0bd813ea8cb0be49c354638c9208daa30c0f70ff621ec0f784f3035e12aca09413581de00cc0b381350fc21f2c8d38007014520563248237082a216440a517f87fe0fec367917ea8bf00cc07987aea8bb114426286b728b718cc24783fca8b319542bb8428814f06ac0535457835604c2a2ac113034a04c2106c20d07d9514e3a78644a8a321643f7544f8a520f341f544e380ee02ca26ec4dd09c5403e0248045201d20a63dd882906394986023803703f2498411b87c310021ebc3388212a89b0fac42387cca75301f49d4544b84d60ca2a24c7190e4e1552a23c69b0d5212929c3c6d3270d511642387e2a4c300dc337866924c11f3e04587cea8874f4409f874b2339501635e9404a88310dc3de543f81020ca2a1ed145242a50ee35e9372a8731a8435a82c2892b121424a86b68a8b094c01b804502c6469a29bc5370a8a1cdaa1bc4cb01bd50d62488107004e02caa19c4fb084950c631d83fea85f0444098436384d200a48ce8363285b18e4115542b84ba08f2a14c6cf284f1d1c32054258eda1cdaa11c4cb0202141aa10c113035204c2a0fc67b07f9507626385850849506e04380c70146506693387d0a78704bc9e18148a82f20243f65415810e032231bc6370a8a0ffaa09c08f01f60372387d11922961c3aa08c78f281e1a6442088f50e1d503e3858713281b4744a05d1310735502604881070165451e97093e50b1605448a3540784ca08aaa02d1df0f29500e90593c0a803099c11453ff865e0e241a353fd836e05849f781150fa61fa40a45229808248a29fdc3b701b20ee29fcc5110a1634629fbc751064e155a9fac68723a14fce454862aa7e303ac0749030a7df022c06350a981ee03b47ab4fa9887e10e485444f5806a00e401b8fa889e313c402e84f4a7db10fc76153eb9d6238e43248ecca7d31eec42a8678a7cf378c2b08ec0903f207c1e153e5a5c2163a9f1c755240e47a446553e18e521cd42c753df84f60b72919c44524654f760fc8210a7b70acc11453d98c7e0fdc91953d785d64f5607f8322a7a7009c8af5341874e4d041d153d182fe050a9e7c28507494f3630a9310a797209c3cc53c991be446445353c7820602e29e2c17502b14f0e3ee87e6a7831bb435b53bf81f602e29dec6e90f394eee0de8f5ca77320bc1a453b78e8a4ed61c4832f276704b41a453b1865e4d929d7c3a9067e056a9d6c255234d4eae39e9300a75301dc19453a787b2148a9d2c46109014e8e0968532a73f469c9cf53a1828e1d7c9cd539f911e167a9cec6c90f314e6e1c4832f06fd030e13a80c2a73323dc47491570f421a1c9cbc7030f294e5610583dd0c894e4e3a88736a72301dc09f47a58dd21e929c7c20b0c594e3637687650846197a9c5c73d0f2d4e261408302a70f0a0435b5385841e0d1a5d7c6c9175d4e0e1c3837ea7031e5441387a090fb20a443e537fa5c60e9a9bec4fb265f119c376932ea6f71d1c900537983162c1a9bbc08f005d4dd63748c2ea6e71cfc3ca53718d960a7a9b7c147081a15ba9b6c17302a54dae1128640a6d308d416d4baf8d962eba9b3c7650cc14d9630b875d11a548fe19b83a28dd71bac91f53638cce198289bc74d226d4d8639f87968187030c37582dca6bf1f0446f535d8f7a1f4a9adc6b5058d48960a3875f24494d660bc8158a6af0984121535586160f0a9a9c5190aa94d462b19102a69f0fc42a8534d8bb21e8a15dc2bb0d6d4d2e0ba8152a69308949a3c6d10c894d1637886b6a6870cdc39b534185160ef299fc8270f2d4cf63d8879481c70254071533b850a466a99cc28f266f0a4419353358122457a999c21905854c962869324a66310142c552018ec24802997c42309b54cb633d92f4a6570f541fd512da25a16fc345869126531e54413879ca64b1cf43cd912d0b7e23c4992520da41a15b2993d1190b7e4c96348879ca63b199c202865ea40319ec32f86630d361bbc900931d04794c8e4138794a6431bbc32f531f910623a298ec2010c81221e1e884248e2f221c38b531b87ba4c6628c8550a62f) (q (ReplayFast.packedGroup 6 0x4254b03c45107fd58162258428ac07135406e5601844e535c11555ff83523c7408195fb893202caaf4d5fb1e395636123958d211a05dcaf48396abfb007c00d844d24c557ee23895f9820602caafac55d0abe05640e4909eab1b094c834825b2142391c72582470052093483c82410cae51e43a5958cabe7069481655ef8ee21df4a3c55e9abde04847238e4b2bd241e412495f320d157a60bb95f5214257bc08c811f048e391c72586572bd24592afbd5d71ed557d6af781211c8e392c12a825b20d24234af9c76106a157be12380292bde428412795e6abdf391c72595ef0e9651e2af8c0dd1ed557be08c811f0e321dbc1b455ed88e211dcaf5c0b31e3957a6090802928f20d44a1655e7848241e2af2c5250a520fec84a55e387a211141fd55e181e611dc05155df8112028aaeec433081d49a60b081b124d20522aedc477213a150484a55d98d421392aebc2f521255756a3c8154aa1f03bc0748f1d2a1e3daaae9ce471c9606bc0db95d1a8ee3daaae7c08f01f602caae6c4ab0996425c1e68569081d572ea0983b32a7d57261349170ab8f04640ab496392c6257c04155c5849a0924846835b20d151060249440ab87006c00f8082ab7356e409f435da33a04fa1a8c35d06a21cdaae0c433096213ca1e9c3d307f956fe46888af0ca156f622984c70ae61092addc13d2b7346648ce55b78ec61d8421455b580920f3498955b386a208aaad8c1b92a3d49fe280927eab5f0f4491984252b5b1bb433055ab86b24c12a2ac16728a9024604880930d6d56a631d83fcab4f12d40dd80c69eb303dc0768f58a8631144a1855a58966031aad1c1bd05a60312ad0c1bd27dd567e03e8158aacf00d4ab3559d806a05ac21f9566ab370714a3b5599879a192420840a5810e11dc0524a5b94b629842e68a68ab2f03ec8af55958076040c04144c5898a133c35b470f84f21c3aac9c759071249348e842ef89a2135c35b42e585ca0bbc35b544f885e01ec42b944f08e202caac8c5630291563e0898343025d0a9614c80a4853b0a7434682a4ab1b18e41b753ad806e059402284432759562ea688130ab13009c06f558789aa1092ac2c24903f20852ac1c26f04ce1902ac0c5190b4e1d242ab557f90ca469c002840ea34307bc8d08130aafb111426a8886a2ab04348aa557b807210ec8d35579889a12342a683faaaef022c062557585860b2408280b2aae736bc3248dbcaae3158c6f648a1914222ba053c0ef014d4ff607493fcaadf0c1c194556d81d23692ab5c6f71c095556398871d07ba14a42ab8ade8a87150caad5551aaa23ab421c8ec2a52b555494a8e28aad305bc0b38dc0aacf469c3f08130aacb03ec04780daaac7069c6be556181de557e04480a0aabb39941e08e46a80f186c3109406aab705cc08c813eaab301f410f8142aaaf124c059555584aa093c7085553807200dc70e5551888210f4751525f83f2497aaa7c1a51b69553607780f71b09552e2a684990801552601a80391b75551e07f82eb0651551600e80670165337e39287310b161a9435684db1b5a38147018e072a22337c706554386b653a2aa0c0470086365aa9fc08f01bd398ea9f8e6304963902a9fc259049e38aaa83c4492a0d54f60d28e00aa5303bc0449528aa770694089927caa733af437b8e5aaa6f05840b38de529aa370266fc4b10abe337aa9ac1752a67071c0fa516980de45a2a98cdb90a523a42a97c17b02854a060a492810b3554b643f85a2aa57069ca9554d582e65352a95c0ef011206c4a94c0a10f8f1f1c0f7552788661ee2a74c61b0c4253a2a92c0230165548e2658426aa43189c700551f82c20522a8ec049008a3782a8dc3c11ca1546639287310c3a187c2c8858f098e109aa8bc0cf09c1545630e86210481544e30d862104d208aaa88ce010a52381aa87c1d52a1b1334a09550b8c36187c2a083feaa1321543dd55078c3a187c2b98428aa0b1234a81c44d07f954061b98dcea9ff05f40a14adf8c36187456f8ae2a9fb0d0c711484780ca211c1f74adf95c219a456f54fb8c36187468f8d270cd2348aa7cc61b0c3a01b40358684a9ef36240d58dc4a9eb538c3c354f39cee0f0473154f19c1253be73883c11cb553b613382c4a9d71f0c3d754e984ce08aaa73cdf51bde0d0c6d654e59d6a3b2c2b18de8a3af12cc8eb54e38c361874a70c07f00fa1a128b4c0790212040c8b454df8a864f42a6ec40d1d6d4dae3a7936aa9b710d41e68529082653662cf8865111d535e368863ea9ab046409e54d3826653463f1887f0b35533e1e883fe8b0316042c48736a99b1fe43ee812ea997098412054c9823205cc0ab53178cca4c5c32f54c78c8a09a431f54c58da60b22a61c76b0eee1cdaa60c103094952fe026804b03c108be133822e91bb237454754bd8c3a1d949c954bb8aae12642aa53938a324e4a477c61711dd52e60ba8154a96f1e548d99274a96b4c048ee8a7e91bb237454954b3865e1d7c3e0526184aa4982a58c1471fd152be0bb8158a95b239c44086f8a957446490354a988461d942c552a58eae4a92a53c6d1058d529633386f891bb1d6454886bd0db62374a51c7952943523c46f51818c3a4602a4bc84511f2474289ac74d226947b633486d914fd2a268e8869307352a0618b829e94ff1b048f649079176205a482d32b07f60f442c548dd91ba) (ReplayFast.packedGroup 6 0x1deea19909a89c702947fa802b1c8e392c217877b212e1dbc84a843b0872426c84c81790af2570c2808424814b3eb4087801b0056391c725814509c6425c225876f212a029421d843921364264ade909f0c7240b48c99171030a462c7b584cb286e109a8c5c43b2136006c087802b08724264ade909f089618e4816919322e252443f587d500ba462c25595a0a317006c8b8844b0056462a8c9c1b90872426402e815f0202041c7b58f1d0356021c8c987f903dd464e0d5805d24ce1f7405183e328ad18e60c1810b2b8502967258e4709c6425c3b7909508963eb40af8045006a017c00f80290c724fdc03b80e50f5e1ef43f287c90f0a45e48169595021603f478e90991ed60294149822704520cec8c953f782be011401a805f003600ac8b894910fd64fdc8d35491830640b40c2917988960514087802b22f2427c2b98429286f196496e5179828a56c42ae917925b94fde0c1902d089603dc07490991ed6132c8c5c5ad084918e67258e4709c6425c3b790951f5a00a484d93f70c72089ca4886350c4614a4225815f008a00d402f80230056391c72594d107de203444587b9286e0ab4059918b0aba167aa1bcf1d058e03cc0738281213250dc7b554d1804611c40598f1d08ee42743019098a92314a40af8045006a017c07287be8c734fdc31c86231f5a392c72384e3212e1dbc84a852902be011401a805f0046006c1a0833b044a51bc1b487e110ba469c1f780e508e245c405a81811e3a03bc81653f79c96391c27190970ede42547d6815f008a00d402f802904560d0419d946f0fc2469c8c7801b01ca45c4014839504554636011801f003600a49fb476f8896008c00f801b005200aca18863b064e08ac19d8751231a1dbc39b44e39f5a057c022803500be043c011801f003600a4015877b09c6426c05f909508a250c431d95a90a4a0c9c11583410ea204cc2aa94bb0fc2123478e91a710af03cc84c40bf8ac6057c022803500be043c0118029079a14a4a16946f068208ac31183ed10ae203443087e5017e1ee2a16c563008a017c08780230fb61f8443087e5234e02fe207959101ca12ac05f88db835e57c2271c02911b608ac19d84e2a2df051400f801b00520394041818503064b74816823d01d257da46dc145005219ec120878525b91dee21a843121360d8c84a465d8ad2195e84f85e92139138e3c2918e86c7115c014802b0c7608ac19d8785231908360af804500be008c22a845121324254a2f944f1e39017e02f908d04b642841299069049a41e412380291c8e392c106865706c5083602f908d049a41e412380290482017c846825320d2096c8508029048e083433d822a86a3060caca420d80be0cec8c74063855a51ac059405f8ef6428412a90690052091c02f822704561b441279079047a0a04163820d25ee008c271839680bf091c014877b2142093c83c824104aa41a400f801b00460834193852500be043c7238e4b068204e41a88fad0cba04cc84b87e310fe018c2d9909a80c756347fa806300be0db23bdc01f003600a4011820d064e091c7238e4b11b63eb43bd90972c2241e4124906922de1dbc1a8516f8f0a08aca16949091b705f48cc96088ef7007c00d802900460834193958d1fea04943c2909b0ac6236c3bd855691b71e1484d8125003e006c0148023041a0c9c292806300be043c3a4859f0aaa222c3ee813128aa57fc816436d8ac6167a106d58d1fea00ac46d9097041a0d0419d916f2b8a3eb4b00836d28624254a688785213557168b7820d0676091c0148e471c9604741af95c50e6e41e432bc657048153462b1806300be51bc29494d0a2df236c1238029214245bc12790790ec20902900c02322bd083646d82470052580410690a104aa093c834907904564804120420dac02236c84b958d1fea018c12380290056391c72587852136158c10686232402090483c824920d250c484a83cd2c123eb429483ed10ae21841198412ac131dbc8ce420dab1a3fd412380290056391c725822b20d2092483c82410c8e195c8ce8fad2c120f3403185630826218c3ee880d0419580646d80290e321dec8b7c2472142093c83c8241235a197a46dc247005245bc850825520d2236c3a3874b0455236e123802922de4284127907904821d8411e825520d2236c7238e4b233a585c113822b2c021b4414084452bc60b1c05795c2ac2f3eb4123802922de4284127907904821d8411e825520d2236c7238e4b06820d4429096172c331e0c84d5617ab1a3fd4031805f2c2e111484a852928de54b6a9687e2ac2f56347fa805f00b6091c087802b2b86109425580d11ed656843e987df28de04cc09790952bca06a4b09d09d09323c728b7d58d1fea018c02f8247003600a40158e471c961dbc225877b0f0a58448ce909b20f23eb4124906928624254294961722de0d04a3787db0fc649ac43f96130b3d585e84d958d1fea018c02f805b0046007c00d80290056109c21484ab0aba4b842c7859f09aa22247b59615a4d6568246dc78111b5584632c824091b70e54123801b0052392c8508255049e41a483c88db044e08acb008241047a1b4414096112bc55336a6681eeac2756347fa805b005615742b08425213e12acac395a11ed5584616384890cb5583e11e9078841b018c02f946f0a520832b06c4991e3a582e0d495deac13)))) (q (q (ReplayFast.packedGroup 6 0x1db607b939e8e2f391c72580f301da3c747b581cd28ed05e67fa8045014a4284065909b08860f3c7d6803500be008c00f801b005205e42ae81a5205a1db484f93e50eca090496087eb234e039438b52c1879e3eb40df88ce8caf05243f7887f0b4105e67fa802b0cae05e40df909f2b0e3dac0d988ffa05a1db62f7909c8e2f0db404146578056011405290a10196426c22183cf1f5a00d402f87eb0fde469c43f8639213e158422185a08c73109426395870ae742640768f6a82f300ac21284ab1fea011405290a10196426c22183cf1f5a00d402f810f0292158484f84c72b0e42647b580ed2c2a1eba065c3cf014a42847d6803500be043c014802b1c8e392c31c902d0cae425c224876d213203dc220817906c606ac7fa8f1d008a574c3d7926b0fca05242ae8425085212ac3768573047a0b340658f6b01b251da2b9d2dd0ee219820bcc0a521421db484c84410c7240b407b8657212e11242cb83cf1f5a00d402f802b0ae6109425587171fea05e4ae188ff1ed6010c0d9916fa6ba4fba38bc0f7212e00d402f810f0056392472280450f5e469cab387e50fc204bc3a2916f213e561c7b581b30292142c3af856b065e1c5a8b7c0f722dd15ce07b85790ae63fd48b7909e91ff40b407b8fad006a017c26a80cf213e06d447f877aa2df01140dc877ba34e1ff40f7476d8bfa427232bc3cf014a42847d6803500be1dec84c84530eda3fd40bc95c301ca51043fd86568edb1dec84c845322de18e4816877b2132008c7d692c10ed921be0d7886ea58306ac78e909d22f3041caab486f804606e40d9909f1ed6133408080dc8f571dd43b494788ef73eb431c902d01ee06943b6c04900be02948508437079e3eb401a91a70fc2043c097834107124b0484646578c7240b41e78fad06c607bc0da86568cab3c744678f6b035e51da31cc60121390f3e7d6815f02d605a47fa909b211a0d467238e4b2bdd068625584b10966427c7b581d301b902967d6801f034202940b3816b205a0d4484d436d82ea060496e420d8a4a0832052c1a11f5a00ac05285250efe426c106c529212a4274228849907f50296052877f21350296106810f1f5a04c43f1887f034200ac052909508a2168c2ce8435087e157484b90992c0a1244a0f40a59f5a0294106810f02621dcc2cb87e103424fdc02f957b0f0203947d690690046007c00d8029211a0d941a18a9b01660c9ca5d41a18ee63eb47238e4b0342057c0b5877b1fe9068678e9445041a3eb4087801f003600ac09881a101ca017407780f301ce40b484c8f6b08aa18e4041909b02ea0db484b84cb0caa0f3a1b6cff50fc621fc1b64517a8ba42521e7c023003e006c01584cb084a03740e6947e83433c74a22820d021e3eb409887e10f961f6c3f893f7014a41a401a805f005200ac7229567085e5244238876d2b3a10ec21a9095212e0ff43199611011241e405081f905360a5c3d5845f08f24e544378841079e145c8dd81a08edb3eb41068f1d288a524423893f7021e017cab3842f02621f743fc87db0fca00ac84d9179212a0fecaed90990c7240b43b68e471c9651e47fa81b103dd45e6217802b1c8e392c2188439212e4264a2c863928f240b47fa878522f10f96238842f0c460f941fe9094a923043c09887e10f96577a32ac655084d51169fb820d1f5a00d402f802b0a4a1dfc84d816b0a52425484e845107f611c4246909901e610fc8c5c7b924ce577a106cfad041a57cc8c5943383523c728c5c023003e040c0598351213614a484a849921390d4622b835091b7041c24994092239138e29495e509324252106cfad2be63eb410680a509c641a2165c77921350b0616086a30595138e1b18ff502be017c011801f03523c7484e95950206457c05984932bfe060c0c0829308e2426484a909b211a3ea41a1946f0fc2201c42e8211002e0faa1b1c01f034a06a48168f1d02ea5652106c07b085e112c22a845708a2425c84c909b212a05ac1068ff5026a57ca106c457213605ac22890950896425c1e68455213210bc03d810f0046158c10688610fca5774ac884ab0966236a09ac03500be008c7238e4b03523c74acd80b31ed611c4a2240a59f5a00d402f8023003e391c72580a51fea138c09a902d02ea50cc8c5836303523c7484e95950206566c05984932bfe112c7b584712132425484b944581da56d28c5c02b1c8e392c2929431231642521b1cfad014a3fd4a1993f7026a40b40ba84e300be043c011801f00360d8cab3909501ca020c8b88455212e4264a2280f308e257aaa19ce471c9605ac3bd53f7805252423b7c44b0cb210a21b1c0a51fea04d4816817509c63eb402f810f003e391c725876f2452425c07280492acd04d627180a51fea04847d6805f005200ac0d293f7212a1144a18863b2b520d8c292822b08e20d043a8813529763c729fbcfad014a3fd40d2816709c6017c087801f003600a47238e4b28664fdc84c8455010605e40a5909b0a525244ab380ef01d2574478e54918092011c84b961120f14fdea1984e31f5a52449fb909aa92303dc0d2816700be043c01185292ace46840248043035e06d484b94379ed6580c84f54339f5a02947fa81a502ce138c02f810f005601ec07293f7213614a4ab391a10092010c0da90971ed6427c2c29586a7ef02948c9cff51c8e392ca19518b8a52) (q (ReplayFast.packedGroup 6 0x425484e95ff06da02948508443079e00d402f802b0f72499c1b1807b0206579478e84712bbd0d8e7d6810f004602fc0a580cb213605e42949095213a57fc1e780a52142110c02f836d006a469c3f0812f06821ee493380292bf63c7404480a10526089c8348343116e42320bcc14b06da02fc05290a10196426c22183cf1f5a00d402f810f004600a47238e4b02f20d8c0d4807b1e3a4274afc959b2bf611c47b590950086469c3dc87e1101a0fbc0994179817e052c0ba836d014a4284065909b08860f3c7d6805f021e008c00f801b2ace04c40248043000e00343f090971ed61f2c42e80fd0106111484a95e12bd20faa0a5c36d017e029485080cb21360f3c7d6810f205a06940a5909902f249f484a4179834a110c02f810f02f2559c8d08049008606d484b8f6b213e1614abe4179834a00d402f909d02f2111484b94410ff607bc0da85ed213d05e684e81a5088600d402f802b2bca138c2388f1d0112028c3e487cd24ce510443487f9212e13cc0f784ab036a10942c2909e82973eb405f902d034a0db405290a10196426c22183cf006a017c087802b02963c740448573089a215c3dc956724ce05e4af24857803e006c01580490086425c7b584cb020210940a680828ae70db405f8121014a4284065909b08860f3c7d6805f021e007c00d802b212a14a4ab380490086245c84b8f6b0aae111c26581010e32020ca0e947f0849052e7d680bf205a06941b680a52142032c84d8443079e017c0878023003e006c0838573212a14a4ab380490086425c7b584470996020c0a580dc8ae7041ca22436d817e032c84d8fad00560db42949095213a15cc81680f701de426478e844d09c515ce072802302ea57f4afd85728edb03dc07480ef21323dac4378f1c86db0db484b80e5017e029485080cb2136110c1e78fad021e007c00d876d01060d8c0ba902d01ee03a4077958b21323dac78e855f10de427a3b6c0bf0eda0db484b80bf014a4284065909b08860f3c7d680230052113484a83cd10ae3c74a27886127ee50b420953f780463eb41e780cb213602948508443017e0db484b83cd10ae3c742af909f10de3dac07485f9205921be0e9950c90af039407780e7284240b47b587db038a037443084ab099a103c2af909e8edb391c725909901ee03cc076902d1e3a566c7b5436d8196426c7d6802b06da18e62928529212a427422295e309c612342b9c8571e390db605f83cf1f5a043c7238e4b06da04c4a2a942106c640b478e959b088e15ca295c0ed21310db605290a10196426c22183cf2a590bc622384cb084902fe05290a10196426c22183cf1f5a017c087802b1fea011405f82f1212a14a4ab3836d0aba15842b1909f212e149e31c8447213203dc07980ed205a3c747b584d5039a504a1b6c4432b150bc605f8ff5008a029485080cb2136110c1e78fad006a017c087836d05e240b429381310eda1f6c84c87e510de233a293c4430a560db402285268a570db4022803500be113484c80f706ed149e84e8443006a017c01584e31e3a03bc1bbd1a7111e16821b6c045006a017c087802b0aba15842b1909f212e111421286390956131c3de9567213221ecaf2847109e50bc601182f11e3a040c24342f186da425c22280bf1fea011405290a10196426c22183cf1f5a00d402f810f00560ddc84681812b86039407e87b92ace3dac93382f086ef425c2228443006a017c087802b1c923914ac585250a56149caf283ff0c460ddc84c8679891a42721bbc04501e61eec42a86750cf20dc41b983770db256fa1b6cfad014a42841e780cb21363fd402280bf27ee110c01a805f005250b4a0f8f1d06da3daca229099096603b420a946f90b20192a22c02325810db601480a5214250b405f80cb2136110c1e78fad021e511496e836d21260e5c0e58341282604bc25587db10c21052a22c0a5080a00a48d682410cbf1d8432f541f80520294850942d017e3fd4065909b079e3eb4a22823d283e039cafb541f808a4fdc221803500be008c3d788610fca1054467909d095606bca0f95f0a88b02fc7fa8045014a4284065909b08860f3c7d6803500be043c96e836d2bfa0e5c84c834101e64bb2a16c6470c92579aa0fc1c30bde427a9fbc443006a017c087802b00f6039408180fd2882559c78e8f6b0f920bc6af2808702f311c405140bf9fea011405290a10196426c22183cf1f5a00d402f802902f2425c2b181a5205a02fc84a82f101ca040c07e810b28821ebc78e8f6b21321f4c43084b3282a105416686492c1d02fe065909b014a428422183cf1f5a00d41e680bf285a41a4a378341068642340c0839685e30bc49f2d099272b181484e52c1892202ca178c0a52142032c84d83cf1f5a008c96082f1092f3c74243d5fb21390bc605290a10196426c03f804508860f3c7d6803500be00a40158e471c9603cc8d3909d111e167c1b695e5235a08f48498487092e0bc435b52c1808a110c02f8023213a57ec78e945f0fca233c32ac1af03e905e67fa80a52142032c84d8443079e3eb402f802302f201ec22384452132425429495ed0caa158484f92c101ee1c5e38b902ca583032c84d8fad0a52011405290a108860f3c01a805f0052469c3dc87e1101a51bc1f7c3ef0682188c313822b20d1195602280351c8e392c2cd939f111203cc07687e50ca9) (ReplayFast.packedGroup 6 0x1f4c33a95a10c46189c7b59093212a036c88f83ff03964674292902d28aa3eb232ec01b017e426c32e90968ef3001403e81450e3e1c843a587490286048a33cc0bf2c31149e21295ad08510ab604382ac817f006c2b0909f0ac6425c01580050102157421284c7213210fcac38f6b0956149c022814500be06f49f787d30f7a00dc834826704ba4b7200dc0bf003615ce307902c89af1b3c89a44d1800a020401585292bca19e484a4487aaae3c72156c0e7014502fe84c80bf02be058c0b28fad211a426c7258e4702f102fe022800500f2017c08780230056121c7d6811b023a0db43be80bf055a05243f587ef0fca0d8c8d3887f28be425401b8f1d22be41a4aac85250a8e1de2156c00500f2008c0d781bd2be102fe3be802b090e3eb408d811d06da0114002807900be043c0118e471c9612ac05f90950ae605243f587e50faa469cabf945f2b4200dc84b8f1d22be02cc7b5906909ae134424d82ad0d6d02fe3be804500be043c01c83630fd602fc0a447798b36426a243c035008a001402f810f0056121c403877d0ef20d8c8d387e7212a11043ee90a104c609a4137907920d242340fc8343042a04cc31185252c0d1df60768f6b01e63c7400d902d0efa072c8494063800a01e40118e471c96457c031909c8ff30d0c9ee829322bd1df67238e4b28ed121e3f58778817f06bc022800500f2017c01181bd017e3dac84b80db086651bc2434779919e15ce0d7801b205a0014246c07d00f207d2243c145082a575c83c92dd0c9209bc85040a5a1361de4850401b821e06c4a8f87e70fd61f74432801b1ed6121c84c80a500ba1df42b99095091a42723bec0ef1e3a078c0a2800500f2391c725877d2a1e424a3bec02301be03740ed82fb05e618de24a80b28ae71334ae6909e814b01140b0810f0362547c3f580a524d11236002808100561234abc83fb1f5a1494a2a4487808a058408781b12a3e1fac05280f724d10d8e01c8439234d0296002807900be008c01581a5034e3eb478e909d0236047424380b3212a124c01c909901ee029200dc10f0362547c3f58161008a001403c805f004600ac074801b034a069c7d68f1d213a046c08e8487016642542498039213202961b691a6803703a40879268800b043c05281191fea032c8168005213218dc7b580e906c6426c3b881071e3a069c00d909724d215a42f8909e8037032c81680a5000a42641b1909b0ee2041c78e81a70efa18dc7b581191fea043c00f801b005615cc2ae927f084915ce074926886c71df4065902d0c6e3dac07480052132029408c8ff502c206c4022805f021e00ac2b99097213a55e484a8039087655ec3d787eb24d60d8a3e3c4ab084915ce065902d0c6e3dac07480a502323fd40b081b1008a017c08795910fd655ec2b990948efb032c81686371ed603a40029099014a04647fa81610362011402f810f088e114c226909721364254ac8957b0fd518de0029099020218dc78e95cf0926427231bc0a502323fd4065902d02c206c407781a70c6e07ba3b8c01f003605fc22980828c6f15cc84a8039014a04647fa80cb205a0584022805f0ff61ff43de957b085e426c0bf95c28ae7001484c80a5005655e484e42cb8f8e028a002c0cb205a029408c8ff5023a046c02f802300560db41e78f1d0ae600e484a800501f6121a002c573000a0b2c850802b014a046c08e836d019640b407b81191fea06c40148f6b0c6e425c1f784b30fa6214ca1684108c6f15cc01c9095014a00ac222863707f6153484e46378ae600e484a805f014a04647fa80cb205a00ac08d811d06da0f3cb0945738056029408d811d06da032c81680f702323fd40b081b1008a017c08780291c8e392c3d7926b0fca05242ae8573212e18dc7b593ef2aee12ac1668425085a08f403f92dd072e04e43b095b88c6f029408c8ff5019640b40b080450056046c08e836d01ee017c3d78573212e0f3c78e801f003603ec31b909b02fe11240414637821e017c05281191fea032c816802b023604741b683cf1e3a03ec0b0804501ee1ebc2b9909703621f940a4855d0046391c7258561213e1354059915f213a10b4a9f849d0502122c37786b68ae7029408c8ff5021e032c816816103621f940a4926b10c20b2c850805f0056046c08e836d079e3c7407b801f003600a4ac8942d0ad2426c84f817f07de3dac07d8083089e42541e684110956504c0ea909287df022cad242cb8056029408d811d06da032c81680f702323fd40b081b1008a017c0878e471c9615cc3d787e507de425cac882ca8ae70294014802b007200dc84a9069286218ec09c822a87df112c087805f014a04647fa80cb205a00ac08d811d06da0f3c78e80f702c206c400f802924d61f940a4855d2c22109496e84ab232a568407d8f6a86db10bc220843321420db484b43cf834e00cc07b8161036201143bd436d9c8e392c21c843f212a426c31b94590e6d0d8e9f781490956157421241798ee21df48ce414b8c1a426a065c607213902fe0d781bf037a50da052c05f021e008c00f801b1f5a00d405290a1079e032c84d8443017e0db40a5817502f2426408595fd010642542238529212e0124ada956708e206a4af54179817e052c0ba80cb21363eb40bc8529212a0d8c0248043212e3dac22280fd2b850d8e0118fad0296032c84d81790a52))) (q (ReplayFast.packedGroup 6 0x4647d680350102017c0158639041a57943dc8f1d08e2499cb0540638022425c09a817900363fd408c8fad006a0014040805f021e00ac0a5909b00c642540ce81a104ba41e4023958b0c7257943dc8471213a499cb0641a180c642540ce814b2136004484b813502f2006c7fa81191f5a00d4002808100be00ac83481a10c725794238909d09323c74b0587c90fbe1ef4ac78047211a098483c41a180c642540ce814b2136004484b813502f2006c7fa81191f5a043cac5419d80363fd408c8fad000a01e401181a9092d018e0a5909b0022425c09a817900363fd408c8fad023e043c7238e4b07ba14a403181510b0a160484f819d20d2189cac087472b162d740fe81c11ed5067600d8ff500c605440a5909b02323eb42948011212e04d40bc8035000a017c087825d20f2011cac5859f034a07f4447902d1ed6469c9ca852a80c7052c84d801b1fea04647d68529005600140408011212e109421486ed0296426c333813502f2006c7fa81191f5a043c7238e4b2b6e562ca3c866100c61d243a5826120d231341a1908c8297199c008909700363fd408c8fad000a02040158e471c960d442bc908d084a10a4adb86ed28f2198488f87470e96097484a90690c4e0d0c62b413580363fd408f8121000a02040158e471c960db484c81352142110c21e909b212a15e4a1295b70a6d04d6015801b1fea048408f836d213201740bc81191f5a001403c805f021e008c131826904de41e4834908d0686029484d84d102661f843e5880727ba561414983e52c1610ec78e9095092202d2052c01b2325004600d8ff5023e04847238e4b002210d421b80a4802305e400d8ff502323eb400280790046004483c825d033a06940d4902d213a3c74aff88db212a42640a58134833b006c7fa81191f5a0014008907904c2423412e9069068601240bc8035023e01f4040805f0056391c725958f0fb61f843f18861100e469c43f819d213e06842078017079a085484a86230a820ffc7b58525090e167c0ac909b0af614da0d0c049000a01e401184ab09723dac24380dc833b006c7fa81191f5a00d402f804902f20014008907904ba41a4130908d2b1e1f848d3807900461db4816819d034217e484c419d80363fd408c8fad006a017c02481790fc2469c3b6902d03921f6c430800500fa01e4011840f079a42542a08f6b01ba177c0ac4011809205e400d8ff5000a01f403c80230ae63dac24380dd095600440ce906904d24284324841510c222240ac85750b42426a0cec5731ed6012424381fd000a01e401180dd0022133484c819d211a12ac0bc801b1fea04647d6805f021e0d0c09787e12afe1db438b41fd80363fd408c8fad1c8e392c0d494771e3900460ce908d0ae63dac0bc801b1fea04647d680051c8e392c008826920d207f4ac781a92be6566c78e41fd800a0044134906900363fd408c8fad033a42341a185731ed601e40118049090e037406d86f109561014040802b1c8e392c3ed87e110c2201c2079585079a188c84a909307fa0bcc233945d09b5004684f819d211a15cc7b5800500f2008c024848701ba036c37884ab046242841388649082a218c3ee909305e600440fe806380363fd408c8fad0352018c78e41fda05a05e400d8ff502323eb40028081021e00ac7238e4b026214948bf9095029714a40a5419d8ae63dac011800500f2012424380db059a0374255805f04ce09bc83490a103f22052008c01b1fea01242b98f6b090e008c002807901b606d432e81191f5a069416680dd095605e402f810f1c92391428b90a1271a192440a841516ea00440fe81ff06ea218c2dd87dd0fe604bc098819d0e8a454228bc01b1fea01242b98f6b090e008c002807901b604647d681a501ba1bc4255817900be00ac7238e4b04d241a4ac787db0fc22184abf9093081e03dc17983cd0a2e426232ec01b1fea567c002448782f2006c7fa81191f5a00d402f81af038a40b40d2909d0ef640b40028079004603dc0778487213115ce00d8ff502323eb40028079004619740d084b92132427c33c81a50ae519e600d8ff5009205e408c8fad006a017c2fc902d036603a43bd465d80363fd4024817902323eb401a805f0cba005c20788610f5e03a407693e520591976024817900363fd408c8fad006a001403c805f0046197420a840f0c920f34850909504d209bc834908d0a82469c3dd87e11012563c3fc94328a83001403c802301da039c2a0465d80363fd4045804902f204647d68035000a01e402f810f0046218c43087a90f5e0f3407680e7212a150684c92c11e3905e600d8ff502323eb47238e4b02d605a484d95ef211902fe06e80db09560b3440a401b9c8e392c00d815f02c605947d6908d02f2426a00dc0bf21361da433c8005028a006c13192dc8037006c2ae8005010202fc84d802b21421974293825d20d21de43118627212a15041ff47798036157433c90a10cba001401580810a4e09743be805d20d210a4323908d00f2017c0118e471c9619d445a87dd10061de48ce8fad0686563c10b81a90526457c78e4855aa1219d23bec02b000a020400d855d0cba428405f909b0efa110421e9099212a50942a0c54121391df6002802b0102006c2ae865d0a4e09748348037085208e4323842509564284022807900be008c7238e4b234e1eec3de87e110aa) (q (ReplayFast.packedGroup 6 0x199c6b287610f0d55fe5f18b090dbe1b049678d571cb2069c48384630b7a342c2f190b4aafb209440d86c104ea22b414f82351aca082cabdc7470cf64dec3208643088a0f4436783faaaf301ec03f81f4aac3199c1058640aa1f40cc0d28fb2905b20b442554d9aa1e53645f0485588822152aacc2750dbe1d14360831707120cbc1e1884f109a206c4128881105e534414f82db0dfa1bec1a480f304aa08d4220812b10a9555e7dd81a91e5955560288421005d531e13294c6aa7f19a46b2553790ce230aa96d1172a5704240fa552984da0caaa87c317061630daa86c4771591542e0408240a17f430c7dd8529217d077e026804b03bd536e086832aa9b30c445cd54d39a1235542e38d40a33f465c8cf8594a9a31b0415154cf8f1a143446848bb88c622eaa63c0ff065552762f180d903b9525e19b9486a2731b3c31f9427043a44e2a48c645298e089aa45d0b31f6614a485548e18bae238290fc6f1243d521e14583b3075151fe2e887a0a62b4a9428885c9262a23c245dca7f1176230aa37c337292a08a403e8267027e0da241cc27b066608d41be82db104a20e2999c2832665518e37782ff293a1982a2ec6670df5466e145919aa5671b9418892b282ab04640aa545b8eb244648a591d10d2646eaa2cc6c30e7618b2a2bc6c7289d51560d383c6a89f0c2c8de922c86f70f141bd837d0ebe49a21f2c6df07c9511610c8208a2b314148ac541b850a0b0a959c2352566506a9d3c74b0c3a1d8433293a709a150de6458ae3032a345aa19c6db062e564aa18c27b256250be91d91baa85b1e5446f914b0eb246ec34994a2a857112c2125231862248c2a12c6e9062244f48ab4907861a09d448382a2a83f00941419574a5a34b44a0ec81d11d5506e33492b6a82b165caaa540f8e8e522aa01c61d2805451e2f29146a6ff1e449bf4b5d8f162d7246dc6bd11b546860b391a0a7ef0124abf52e38f224b8a974c05125d146e623091b8989b1d64626476d887e1db238bc4430e2d19e621a8678890f1af424343e58d7a0f92934c11524d14fc604595a2a7cb069ca9453dd82d6536a9edc07128fd4db608c936c950f1b9c54353d98d9e4f629e0c68f281d4e5636d920e87d7110c1f544e3809a138a9a4c1692b1d0fbe07683ee854b03c4152534381da569a996c43d2b314c8e22295aea5b30594ac852c182de54da93fc1612a55498e0b39456a497039ca0d51ab849e518a8d2c25327810ace08282b2a3271154a2d4537889a14da052c46b0149463609c918ca32303ecae5516984ce56ca8aac4512b5145461319610a26b09249ee51278d3a45a2883c1a72ac123be37188eea1ff039ca0a50a984ca4f6a850c0ed27e1426607c90a8975f1af45d750978e8e4cb2467c15f119d232e3aa88ca9193097c46448a384d6228a40ac0fb102942560479596a11b1114a67507981f654fa834c44f2a153dae3a79348910f11144434e4b888e4b62100c2012355392622291a49c8b00fc8c84c578de203641834c4da92e46ea5aec617224e481a47fc311254250ea2a0c33b0a81236e991920e916b07941e2459d8d0e1a34a06459984d6492a159c26505660caa1afc17d02860d7c1ae40618b3201842ce485d820e02e242dc74d0c85203640688b490af14fc2a78736902b023ca0986f101b51fe62af94d90abe12c420747e38eca198a3e6c04502ca1ef2109c24f0c4e07e410947c78bca16323d5c6a109c11df62d5858c8ef31bc426f476d896a13ca38bc25b02e21ef233cc55f0b410fae0b885a2801b00e442d87bd001a0faa32ed12b09e518f60d995768c7305fc09f45bb8d361aac161457b8202037a2bac26d22a915ce08392c08a830ce40174537891e18f41fe402d805a08a2295c2012855145e364846108f1138e0ba926289a31e449a144a186720cec905449788ba11e2243c31726020ffe8ee86fc87cb0c4437d4375a6e60cbc9af436d8c3e187439887250b160d462238426860b0c145b88b570b8e2dea182c30519e6173c69943058baa172c67c42fd82f607d2106c3050d560bf20ffc6df05b9017e02f849e83fb086c10441a18942129436794ce833b479c88f83d10e6e0cf4017417991ce22ac318414b8c3e186c1ff41358d76521a052c0ad050e0262031cf85220e12cc87f405f8da6457c254401b833e1fc43ed401182be50ba002ce471c96006c7fa80050f56426a002c0110aba05e400d8ff502323eb401a80050102017c01580a500c61344af2909908e242742718f1d01e6582c3e487cd0f7a21a402484f30f8e425a052c435026a425a031c01102f2006c7fa81191f5a001403e805f021e018c84b80490abe427c05295670eda57d481640a580363fd408c8fad034a23fa031c0110aba05e400d8ff502323eb401a800500fa01e4040805f021e00ac21284ab00c602947b580430116559c3de81a50fa640b432a80c6814b05e400d8ff502323eb408780a52a5a04c2052c01b1fea04647d681a503fa07148164063800a00442ae801b1fea01f4031909901ee03b48168f6b038a0562031c02b000a0204008855d084a132c7b5801100363fd4074902d000a157403e8159038e424a008c17900363fd408c8fad000a043c0089097026a018c850826904de0294834908d21360d0ca69800500c642841319079008e004484b80a5213604d40bc801b1fea) (ReplayFast.packedGroup 6 0x224c4738881104a0c4436f83e50dfa1104b0d961f07860f1c12d80f72bda05b491396172c01587e27384410e7a1af43ca88e510be1434ae988eb10a2237c449852508e213bc2e183c3078e096c0f195eb02da184491385972c0158760b6877aabe71cf435e879511ce2094472885f11be224c475885106221b7c44083e50dfa586c220850d2ba64aac890869705ba0b6c076824f09e621ec43b87bd24d64fbcaf9817102d214bab0dc04700860b7ab0bc7bd06ee21ecb0b84f2a44f07bc49b9226ac331c843948786ac2f171c955523ba4764c02b0ac1bd1f0d57369f7816d2b99584e1c493b288f31b141f4848108f2069cb08c6f7078d583e3af91a8ac1b0e241a4481186f607bc11b88110ff9582613c9603862e5156a2a94d0ac03069429755ff809e014433255fd8d6a0b12afcc3110dbe4f7c0d983c6847f020411f55f78b9e4aaaafac46108fd57ce18886df2bda0f22232c3170d2e1a4423294d114fe1bf4051844124f157c613a86ccabdf08d445655ed836a06cc2df869705b957ae0da9212a9d70c44817549fa6024854a4f433586fe0e0c19a804729d608daaf4d5e90c0e180c82d55e9a216183c82f55e7807200cc24155e5811203bc0d382caabbb0f0482755db8d9e18faaebc113025d533608981672999574e01a80390a65574604f93c6ab9b11049ae55cb832a32caa9bc8ef2a6e1beaae2c6dd0df5561630b9584ab7f01dca924883a33a05023d6c8130f5920c64418830ab7b0a34144802eab6b13a424b40cb819632cc58495b3832a355aad4c6c71156206cad482a307ba026c25455b1a4960a8aad7c8b311dd56b6294905cab531b1c31553c7a78e3c9a0c3c5ad030d569e57e81951a95566e36e959aa78f02e49e380b700ee008c09f950eab4b008c09f5453a8a60dac1ee81250a65568e37884daab3f1a4c37d559d90360a8aacdc4e90df15666304860f20b9565e36b86dd190e178c06c87c0ab1b06545bd558b835214ca9b1c6df104a2204456936314fd56163ad88d2a3930b6c8e4864caaff05142ca5559904a220416d86fb26c708c49b1480990121eb2a22c339288951be22783faa88b0a0ca2247c188ce1f029e9c289047608220d0c4a9088a06829d3c189032e2bd223ac4750df94cee7b5936b08a20fea668c6bf0d76334289cc4fb215b119c252502f83ca0f1a7e4d09503b91b3604f86cd05453f1681a81bf1fb13ede13583229e5b2e2c1888b289b8f0a1419b83ab074d22561d5933a905b1b7444a47c189f613823a7c74f2271126e7d981a91e4d1226244849b0d6d032e0658d670f8220b458482850a4a0e9c1d28721066e0cfc63881411aae170c096818b071214343698b8f1f6a0ecc3c08f2d187120b63e080cb050a0e9c19b833f18e214945848141025a3f0a3e0c7c10c06181c0658b09075631c409687451ace14946ab8dc7105a062c5c74faf8ec6163a416d48718720c441c4832f078620b41a44f2d8e8a0c4436f83c3109e2134440885f105e14cc1a683dd0c7e357c35d86270df5371e58483ab18e20e7419f81411f8a3e6c1c481a71f6e3b943c082b51f921bdc7d747c181962c241d58c71025a1d146b385251b8e355c3e0952f29fe0e245848dc303160ad45c7908f290e0c4461c4dc7961231c409685251175370e81d81a71e591f065848d671496293c3c88dc51b86371c1c4832f1f760d243b587770f021e0c415882f0e6e3f5c7e8884d0a12110c1e183c50f820c6c18c81eb0ebe0dda45dc39d067e05047e347b5812202ca090c1b514d1032e09087b518e20cdcac287b518e21d2c0908be31ace0c5c06583250a4a0014a34946e8f6b2f8c6b38317019655646af412197c6359c0658d5f0e8214941d88121064a445c3da481f88ce487a3dac28b16121d2c19b83170d761e44a4383a9171e0bb417381e5078e213c455888123da359430e87610cc256e43338781271e0daa090c3b1066e0484ac68c38824314940658d6717c655fc2ff8d5f07621d2c13a92b31aca18743b084d1103e2c2430186070bda0c5c35d86152b224b3c6ab902f0f6a22b40ff8231017604840ec958a8243355c967874b0c3a1d84268833717c61e4409088bb274e148c0ab946d00ee4f4a45dc61d04ea1b7c2c087e309ba199c45d8d0a8f6b09d436f83170d7620843da8819119a0a7c3138a7ea05f1b7c856902f0b7a069c483481f8ec20c5c84683d52c0e198c3c38231070e207c45655918a4a170aac2c28b074d55fe0658d5f1ace2f8cac28c71066e55fcac68324ab1f041405c557f9abe1aec30a957f2b1b521cac5557f98722f8c13a86df16120c5c9678d5703162e3cabf83c72066213c2fd86990b7a42d2ac2c3172ab31d041079558aafb1a6c354849eaab30e249ff882d0785525636f86faa5bb19ec957c7610cc1032eac28d670196186c58483250516445c3c88525074e0e943948337076656e46388b8f2a5a04b495740cb97c60c5c96e8b8f16120794065902ca5bb2f8c18b87471496293c3118525212600141d98c392afa55644278c7107860cdca4a83870a560da4aad92dca3370ecc8cd5585ab0a562e5848b8f0316355aac2c3b11ace2f8c18b874f0a4a525c1928c392afa213c1e183c7070e5612ac3c06510d213caac2cb0917c609d418b957f0bfe56140d394d0ab0b1b7c40b881d252e23344568a7f046a))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc43888ab0332286450e8af717a206341bd8ccf03f61424285850f1a661ea42d587630bc21f4444f881f0b16176c67c840509761304275957683f71cf435e879515ee063413c8bd1143a0ccc13f86950e9623ac42888e510be1e24292936511a635443a9875f1a6616ac3d381fb2b4e0894abd437b88f2569c3688f6b26d608941ee8667090247c437d41998242032c39e86bd0f2a0ccc475885111ca20dc42f88e7110222ac3c4850d032a0664ae9936511a624dc58187530ebe1bbc1bd8aef0b561e1c333867b0df6569c31583e128b157ce8a591baabd72a4cae8c195184d529613d86df2b1a1a62408c5e3103d04ae39e86bd0f2a23ac42888e5106e20bc1c4914507860d2418c831b02562042404c4e7294a1e1a1f0c3e11012156a1bdc3870f020f0c330831b04620deaacbc73d0f12142cac2558d8d2a1c4c1cd55318a16583aa41c12128c7518cac68a68a8c7065c0c48af6a8a70c2416253e5a7ca17b42fd9044a7cb411c86cc60721b122ee33388baa05f08eca3143a587520e9419b83b09337180c25348bb870e1e1a0c7c99b15ed048606586bd0e7a063c0908abb0f2a237c4498c9f0b8a4aac643818b0bc62cfa331d1ed17050f8e38f9482824322ec817818f019617141f1873d0d7a1e54475885111ca20bc47385250242333c5e8899b062e198c19b83c7184e0794a438b7a82431cf435e879511ca20bc2e295f3276a04821f1c73d0d7a1e54475885111be224c4738af714fa24dc4999121062e527c1f183c6a44f11043de4c3f83523c2a45dd02f031e032c35e873d0f2a239441792270e7a1af43ca88df1126239414287910b8a1e249558dc70a1a20bc61f818b1176178ca294c3f987e2aa2817c18f01964f942e2873d0d7a1e5446f8893242623ac42888e7110214945e88af7062e40bc1e39597184d40be188902f105a2dec2f18cf8a7cb063c9f280caa8a74ed462553e58b8a1cf435e879511be224c90993e4831f063c64f94532ba2063c065873d0a4a1af43ca88eb10a2239c5e88ccf062e527c1e39531066e2bdc0f28b7b0cc622b6a438c268cc70c5c440882510361af436f83e52bde22b413a86fd0cce354411882a326e2139c3b093630cc6026c105946d0d36509c84652278e7a489c57b55d1831e514c065873d0d7a1e5447588510a4a5744af59597078d57de37884e0ab2f11c457b85c317a2565c0f2809f2b1e2dec1d98f32abd70c5c5e855d1a9b20c94acbc47115ee170cae88bd0aa630e2463154538196063c35e873d0f2a4f9657b8dc711ca20bc4cd53c78cce0f7431f52279b8e266e9da8c6291774ed459a43e382da0c5c440881b0d2e0a8c1f18a8088cb110427943e381de094c2324193aa623a5a0c7d6010a1a032c39e86bd0f2a23ac42888df1126239442f83e3133631ec55d89bf17f2063c5d58317293e0f1c1c581ed03ca2cfc40f8c872556171c913418f8196266c39e86bd0f2a23944178abb276a30ec3a5960117f226fc1f18c7b0a1a23ac42888df1126217c47387891176329c30a818b0326063c59f9597103e321c23192ab0b8e1a6464b85ab0ec607ec3d3c3c3078e0e2c0f6922683f71cf435e879511ca217cae988eb10a2239c45583190636489c1e28387071a1e1c333862b28b20f9c1f081fb0f4d489eae981eb034a14bc29989af88760dda40fc4fb103d266e1f1960101961cf435e879511ca20bc4d78121276a266a8c0c28b07660e924cdca7d0712527a090c73d0d7a1e54472885f0a1a574c475885111be224c47388811036584c1e183c7070e05b4090818b034a07b40d392270a5e14cc14e94d10b2e10ec12986930df61bf433396172c32266ca4389608243237c449873d11ba2aa48c083372242521c09051818d2e23ac42888e71102206c35e893714fa0c5ca4f82a3078e05b41c580ef08c926be1f1960101961cf435e879511ca237c449882f11ce22043c489af276a0a143c8850d126a24e446e8ac9187e0cbc36984ab0dba57dc95585c726ca296c5778b030766521c2d58763232e518c91e865a987f2b2456c832f0da646049b28b02935f143439e86bd0f2a23943c48dc7187e2aa44d68bf3135e062c59a9487065a1ccc91e936523061bbc635447f8cd21d7432543e38a1a032c39e86bd0f2a23ac42888e5105e239c43888ab08c20f8c55d8479194e4ed461d88bb17560c5c23f48bb8da21d1c42f873d0f124dac11287810cf6514c656832d26c90f8e065873d0d7a1e54b0088e510be1434ae988eb10a222ec9e393e5062e0f8a9e3c73d0d7a1e5446f88930a4a11c42e188eb10a2584c1e395eb244e4f1c23f8aa9292e29a223fc73d0d7a1e544758851078e11844738881103621c40d386cd08fe1a4cb0f8a7ea78f2a4c19281a7278d489e5cd92271745584e18b94d914fa2e8c0c59227866e521c58e48bb81961cf435e879511d6214445d922727cb0e241e15227819622ec39e86bd0f2a0a4c472885f0a1a574c1f1c31b0632237c44988e5105e239c43886bd0e7a0e24a1e832f2c260d24af58167244e4f941f193a491771cf435e87951b8e149423885c308c21434475885111ce21c445588e50f122aa45f9818b08f22cd463283b3290e432419688bb26ca06a46358f33057255eab10cbd70cd22f72a4ec3b329395806065873d0d7a1e54472885f0a1a574c475885111be) (ReplayFast.packedGroup 6 0x1b9494c53b38dd21e7a949c74527651306231949b25261302afbc1b31ef157ce23395f6a3871c0c8e851a9888e10a244dc75b238511be23780d509c91c4e30a95f28e2303fc19447058c2a1b0c44d92b089071c44382870b0e2646a223dc4830d1611eaafac6c92be95aa6b5d88dea8171ceca16479f8f3e5aa4384940aad534744381879e95135994b548c56908723dc42183330eb22a22a15c6650cc20f5ca155299a25e08d494c82daa91f09a4114428f867a0a3c1d452158dd248b490a88490e06523a45ec275061622f28e1c6e3238544b628885c90eae44b2b63c1e528794dce3649372ad8b229488c91d2aa2f1d2c01f803d06d513f627e9516a2c30a141d59160ad87011c92f5215a602485491656c18896109a363c6150d8d5afe07f82e9285d5af60ba858ead7744649084b59ad762d6c2e48b58ad7717442eb8d0ca64f224c99346c78d8e1baa9ccd2071951448689087b327315ae63ab9482ad6f178c26e47a38b9a1e8aabfc385080a55faad7c6bb07d256bc8b454958eae5252b5ac6db22ad5ace18681fead631434a5b56af8cd223bab49d69325f1598e2e59288ab5f478cada53df8cd2598a8e3c3110dbe1e2435d861504f64ac447388eb104a220434c8851238e4f7c40f915307860f1c12780ed095e19c49f7816d26b95296ad78898a8ff1d64a52541da8fe4c02366d41d0d995ab602480472c015aae459864aad5310141189600ad4f47648e856a591ce22041f25509aa1219dab51c6db2d43175c3ab879cad3f136cb4ec44908515a6e188882cad334f2c47056978ec61e1ab4ac10906555a4e8ee881ea9331b6c18b9498ad231b6c98a568f862e20b2b46c757117d5a2e2e392f2ad13036490f914f09fe10a2656c32f0e8a2342655c311078d32a66548cad19555a1e188827529a132b635e8cab195232b4b42d3cb27295a0e3d88798ad03105c26e567f871223fa92fc24924bd59f604380c4acf705640a9876328f159e62278041009603fc2cc5677837e3ff2b3ac105065559ce03b813ca80b1b74a02534585164d12b38c6d90c9555ee3d9957aa93714442e39274a4f3135c1fc949aa20f49e4883566f832a346a91dd23b253959b62308698acd714440cc5669907a1ec48dd868d0f29566630195988edb03b43b653f181d64fc29edc06927b558f62ef963cac031d54b0051698e7a4be2362c7410d89334635e8cd08407080c8b443758e7e0dd20cec051033902fe12780beaccf0814122566581b2453ab31c6d90df107ee2ef81faa78704449e15661907a09ec1cd482d8d7e20b2b2fc8a90f295976141823cacb70f441fe54d78e9a535ab2cc6db0df1595e35f8bb0a5030594940564b808e01141c253c78df24f1c23e47518ea215442aa83f52c9559563c786e904f61a62b29c87f101559461db81dcac9f58e42e693c0ac9b2de40a38d30ac9704ec041455987ba1562b1fc6f12c7d59262eb8d30ac8f08eca2256458b1e590e3b28e48ac831ad4180563d8a3258f2b1fc0d9060158f62d294a8ac771b9c62356398dce17343ce563781f21ee2b18c6e92c61529619994a4ac6b0a0418056338eca1bbc33056318dce30129bec5df26f90fce36791f507e600baa53c285294d0fce1f9849eac5f143414d42a184ea0c34150468f87ba125a344c11f02b50a6e14d86890d1e528ab16c6bd0f2958ae1359194ac5318549af92b0ac4f10741ed41d7809a012c0eb53b9a7722392b12c27918994c7622e86f9263a12ea817d47902b50a26144902eac4705dc0ab48db8db6236a9fac26304850a6e3c488d111a623c447293f4852f0a5c14d8698ac3f1b6c952540d8dd209eca065617861a1beab09c6ab058d4fd69fa8794ac1f44648a58a88ac031b8432852b584f21b2c95a55f38d761a62adec70f102d569e373944eab3b20f4ac69124a6d309d41859368ab1706947e0547fa42a4d520aac17302a94c5e21187650dda4c5a5aec6e116b94c0ea3f85d1260555ee47492f881870c2c06148bd8c2e1b9411a88bca3e747cc9095531846a1942a66c5cd255552962ce942ca5ff1e3c41e92fea92b172499254838dd24742a2cc6db0d7a528aa2bc27528ad4f068a49274907f20fc4798a888d2b1a549e0533f8dd24cfc8e8544f8d96528aa1fc5d1264950be12f8322a3e3163c2c6872d0e62148428f805123e14ed603d943e831f063c1d452ffab1a23428f8d5bd0d6d227697f8148906720cc424481d903a22728a9c3112929207e18886df0df91e9e020803f0c891d4e033802e89d70f048594479834a53321f0c6cb26020c2c13a959d11cd0dee13a830b0d9909fe28688e510be239c438958b274906663c483330ebe454a095c3330e7a54c2090c44306ed032e065873d024204ac637879711ca20bc0cc41fb89f61842095c1211aaa04ac06581211aaa2c1c19b818b171a521c39e8b070f2e23ac42888e7103630dc6e38be10d9609d4a274199a76a2c1a0c7c285076104ae6588195160d0486065812102561cf435e879511be452c34b91ba8257032c0909483033207ec0d7827d0f121af439e879511ce237c8a594a511ca20bc0c7873d0d7a1e5419988e50f1214340ca936502562aa20fdc73d0d7a50bc3ca41998242032c39e86bd0f2a239c46f94832be609fc13e82790d2a1a4c139874b06821e248a594a52bd606bc47588511102)) (q (ReplayFast.packedGroup 6 0x1ccc395861b0c3a187c38e852500121e0c05583fd08e217042aa82df095613ec3a992e909b617ec2f18cd7147a31aa66bd3ed27d6334cb9592c101ee292627992590b4528f66b28d6317125b1c58147538bbe535490d42df81561c94398861d0c3e109c16f85910b16184e2f0936c85bf1e0430e80ab0c3e109c3a986130c364b3c16f8d591aca354469e832f0e864ac4288875f26bd0b7e3c0861d0156187c21387530c36193c0bc83dd2e064fac16f8d411a72350c33486bb28761d0c9f942df85be3adc2b194d51bd90b7e30d82df0cd228f4684840d1c3d0b7e9678d5d1abe352ca1d832f0e7e0b7a51ed2cf0c4a19a46b38d5525620cbc16f47538c3618746328c6b18de312c62e866929b902ae03f8081072d002629297030f0205e494a864f0e4a1a9435687310c36187c1a08393072a1e0c05583fd085e113422287530c0e17b42a684db0b1629249f5972b19a605bc2d180f7147a223c0048003234d292630d861d1ab2359466b8d511a0a34f439d968a947b4fac2d1888b0fba04ccab98dcc8ea71cc438e85552dae3a1a055c64f00821e0435687310d3a1c741fa85c10aaa5b5c09c8a3d0a0a1d4c05584a4947b186c30e8083146228f452486691d195cae9308eae99a7334c70153eda7da110c2208eb8a7db4fb47665505886e10d476654fb8c36187ca8252619d86192471b4cd39be2192470741798f06550c32787310e3a05e40a5972b0aa905e632792610f06550c10587810e621c74065973502f217b42aa94fb1da905e6222844d0d4a1ab426d817929f6339c75b84b11dad05e61ee861b07ea05e46ae8d0109d2334ab9ac64f089a53a41ab8e7ea4c31e0c30d95430c9e1e0435286ad0e62187c38e80cb1a52155430185c10bda0ff466e844509b6342c6b384e924c23b0a0bcc6c30e7605e49585733887a110c75256d782fa5b5ab81c61d0c42532ab10c4271d4154feb818b068c9f193ca74835b0e624a2cb71864f29d20d5cb9952618c361874a9f49f784d6536a327c64f0e621c744fb87832e725cd42a886030c0e17049309621062e5cea930c6af0d3a1874310829305860b2413595cf020a09046ce83291d06385c73f8df91c5e03b4166816f24c15cee30d8e171cf6391c313958f2e46334ab9cd6e313ed5cdea888dac93ef193c3c0861b0c3a3ab406597371a3e27dc69186bb0db21d7474687f91b9a34a43c192b11d9a239c21d816b116622042d191eb0df21bec447823306360d8ab9bc7811d1a5cd639886af0d3a5cd4945817d06b25b5c1d8807904d65cbc16257358e621c743c18550ae671e0474647f986b253fa327c61b1aba291c30e8d632aa61e04398871d0196349c327866d0cd61e0c2a886072e622c1c0f581ed234e223c2d18ea50c4e3882327c0cb0f023ab4693861d1ac61d7430d8d5d148e1cc438e87831ace3b342a8843b0c06181c2f685c125623b0cb988ed719b6239c0b780f707be22cc2d187f9111e193c1198362ae635484707572f82864c14b96c5c12a495cae398861b0c3e5c2c94557298c36187422a930aae4f05dcae1930cae37069cb8d56ed8c361884b765725a9760ff2b91cd7d1cf611dc73f57219ae237cc14c8dee8ea7188430f806f0ea55c7e1698df087c31cec1f0571d81962f0216fc2df11c95c6e0d48dacae33097c8ff571780e601bc1915715819634a2b89ce431c2a0a646bd4e1384a6095c709571187ba155ab87c49107f915e630e861f0af210a22a3c5472de95c360ba81f4ae1717041fe5709a5424ac2a90d5211bdd54fea9f8d5ea9fb3714a7e8e70ae0f1d6c326570581aa1382b81c61b0c3a2c0c3348afcacbf597c31557018db21b7468256ff8f624ac2b7ed095060133ee2f686030cce1a94356844b09b633eab7dc26323fd23f670a8e6f1bea39b401b816f087e168c44791a70092011c47e8e6b1c5a098c8b856f98c36187403d80790d095b0636c94b4aa6f09348d354058c3a187cb604cfb8e62186c30e85ed229a50146ac8d5f1a0233ec69c86bd2a6d5016b7c8d651a0a1ceca0256f98d761b6437d88c7118a22c43d892b11a1623bc6a156f784be0caab10c61b0c3a5882b7ac44f029553cea798e0e8b6f1c9435286ad0e661cac30e871d0f0e5bd42db86090be64ba426d80cb29f63b5c6888ce70b8e346ab7ac7250e3a16ac3c356f382324b7ab78c7250e3a16cc3c3555daaba37e2b77c61b0c420ac4b76c265045154e6a9c8ed4aad7383cab58df2add752ecae756e98d5a1cc430d869d0c3e1c74226844f094a155420051079c0236040778167220d5b9e25580e0adcb15e426d56e3819653ea7dbc1091f6d493e229924eadc31af48fd56df8cd24f8a1d1c8191041063e0c783a28f571a6c3d556dd83560f2ab6dc6d10cf6509ab6cd3b90f295b5e1ac8396abb31a6caec56d5a2163e1c2599102ada713ec26e4a8788ba2a1aae4c03f2b911c2e13a86cb0dd21e2c23088b911ce237c34c91190e16520a476c27511d95b463ac929aad9f1b2c9e59482a83f1b4410d941e8b2727bc39e89cd0b2628d2b66c73d267d5b2eb6585d70ba62d4ab65cb6d0bb233ba8cfc729233d48ae369922aaaff1d5411a921111ea23cc45988372afe5802b64d2dd0da219ec29594268993111c264850709861adaa5ec3532979589e23383f12c4d0b7e288958485b30b7c34982d8a533) (q (ReplayFast.packedGroup 6 0x6bc0e880991c02368c854816d0f8655dcaa9935c9b33186c30e842f25063ab4aa886092e651f0e07480ef1b4636040e882eb011e039406d43e1870e0da41b98ddf1b7638741a181f90e3a05a4aa4824d008e1c946cc8e410f5e497c3e18293046e0f8475686491d42399422487869ccb187430f84290af215741bb8ea49c83186c30e842f1c764a0c7564e3b885e5ccc21b8e298af23a821b4c7330e3a5bbc1b494069c2b04449764d9981ca366c7288d991c020dcc6ef81752a663a426cdc0f501f2366a6ebc3731bbe3a440ba81c702a537561d681f503960ea26e6c2b5064936ce15c90949b3738043078ea29b3303a40778d599cf6368c6c08a3d811e02c247ed6ef1cf520d69748ea08ea70f047004705a27a481a2dbc0e901ea366218ec835036206cc6c942d7839607d20e7c7f50359002618e8cfb05ae5bbc0e780090c36187438287530196356451e8e671c2a38b417583b3049216dc34296f929c61dfc22a952b11fa3d647364a3d8c36073c16b831d0e0a1d4c18483891b2e366c1e3884b0f6228f41d583e10b6d366e2db83e107562aa40f28b349ab309b42db4cfb8c3a1884632c25f048128f663892b118c90b3e1678df48ea70c246168c392e120e245f983ab06491c1616b83ad01960b5c18e96ef0612002439887330c36187438e836b0b6e4a0ca71877f08a2193c67d85511b3604fa327ccb1160e13c60ca8d54863b0b5c00486a50e621abc39986210c3e1c1496a831d1ab213c43a9864f077228f418080d303a200bc09180cb1b370eb409c8c8f2cde2b9a51ec0090e4a1c7416f94f310fb18343c345b7801216da327c2d70e0a13c418e8d970c9e2aa459a818b18c5193e35786a51b2e002430d86210756366c43e8e7705be523c327487d80121ccc30d86210e3a36cca7982df291e21f41b5936d147936ce00487250e3a18343c396f929c607d26cdca7d163a062c5e8487d87820024399871d0c361884a47836b062e21f45c64a3d947a38aa6cbc733290d13c6004866709e135a62a387869ab3545c4d6487d86c24db443e90952e42335e07e82fc90fb1a94357861d0c420c04120807900fa07d441acdcf037a3652278d6f12dc50c7630e86210d5e1a94382831d0602090403e807905ae0d046ac8cd7065e13c40fa875d07121abc3528705060208c4004861b1b3637d41be81b3106a2e3cb7f8b82863b0b5c38283411ab2335c1d884f1063a0d041c4887d2a7e00240658df5034e0794a788d7b16ca1704ae7487d8cce0024392871d224e07d42dc878689e318745818b890316354218ec34105ae073c3828d5907620bd466b80090c3613c46af8afd17060e24b63831c89e30d0416b81cf0e0a35641d882f519ae35a41a0800907120c7614986af0d3a390c73b8e2d2a2608cc16295cf282611c427d84ab1cda03e4278887d063935a63a1834100121aec6b495130b6f5bc42db4d6985ae1c146ac834119ae0ec419786af0d3a0b14ae780fb282613ec6cb8d69171e0e2441c943c9b2f00245848389287a032c7218e771c2a078c07a825129c61dfc47e4d6983165b1c6ab4d5986820b5c357873307520eb266bc3b307591d4e35286af05fe0b7c74f4705839e1c145cd8753187128f61b98dd48ea7186c616861d18664ac4473888123da30da382c705039e30e430d8c2d0d861cec30e8621048a0b5c004829307562a4c5f9832f0712399c7218e2d077a092c3a98dd7107250f46fa81cb1b3603ac9f89277063920e60d296d88ea7071ca6a8df5034a36ca382c1cf2bd62fe2327d6fd2e2518960e8812287c35be4a9442df8c3a1884131824085af073c73c82d70e661abc1d342d785be0f846ec80091cca0b5c30d861d0c420ee40d781c703a255746fc8d9d011623240748e2f018a1f4c402862518ca31c461d94070e76385c91d91348c4b1ccc30d86210e3a545c1b3836921525bca1f0c2df0012399435787330c361a7430e86210e3a0dcc717824122ba098c8c483671c2e3a345d18c6518e230ec312923a85bf00241c48e6485af0134027864e85ab374c6f686491bc10b3ea808df0839f187431082cd048a073c1db8e31046a359430e8621059a09140e783b71c62186c11a8d5928620b7a0e7c0090d5e1ccc30d861d039e0e9c16a82351ab22c0c16782b51b8e3594635873b0d860cbc1c48d7b03525b6216ac61d0c420b3412280091c5a0e2439986af074e186c16a8b0315fa2aa437283ab14fa2c2494796ff10410b5630e8621059a091439986af074e073c16782b51aea069c71d86071be10b3e0e782cd0649073e0e7861d0c3608d46ac82cd00121abc39983a707520ef41678e4306e60e246ea8c6b038e0eac6f98bdd1aca2c0c0d383e0859f1ccc35783a90c3a186c11a8d5900120b5416982cf06162f746e38d6518d61e241c48d9b03aa39d43828d50839f187431082cd048a38c471583bd0c3a188416682451ad20024716861b07120f046f881cb039e365c71f82d105ae53646e38c6518e2318c382c5bd0e09193e6ec83731c5d0b7e654823517f105e63ae86e510710026b81878102f24a5432787250e62186c00496f502964234217844d2dc639047148ecd1d6e3b0c023803705be1d4c2c58ed70abe12c467947538bf6383c0b780f7234e032c92942df8d4a1ab426d85ed1da9002632797030f021c9435286ad0e62) (ReplayFast.packedGroup 6 0x494399871d00160dac1b48e511cd20f04893400b802e39a40058e012a36044c00b8e6902d2008409787e1100e04941b48e1d092608446d144938c3a188474888c905d60c947198409852644d2108c00b1c02008407481b308f1002e00b8e6900160f8467d8e328017102470e8113002e39a40b48021025e1f843e58e510016360414c83b48017002c42e84931d4d002e72884091c3a044c00b8e6902d2008409787e1100e1f74108861d0526085c89a91a51c66002c55185af05be3ab22d7c0171cd205a401a866b1b361ee2204c113002e39a40b48021025e1f843e581250c3618841b4822d1ca20a4c1da8d81057239ea1dac08901e20282010c0171cd208440b48125006a1c9439887330e56186c30e86210c3e1c741a18e1d1cf600fc1b4822b2a260084116836f057239440408ead052638cc6c080f1008e557c3e487bd288238ec750952325c9084630d861d048e096c75684550d0902f61498324802f005c3018ea6802f049401a87310e66188430f97031c66011c08680171ca2092c0db8e0102ce3a4410882cd05a6368c02580bd007603ec047802f0c4a036a05ec1b72e0638cc00b8e510496011c20480351b0202f488342119d46366420487bd0fa620a414980bd1b02425431e8da2836f181c753418581fa45d205ec61b0c420a4c14c94011c39005e00b97031c6604342049267006a02f46d181851b02021c1088e01076a06a405082931d4e5bb47db8e1d059a09240db81af038e1804b3e8ddf1d4a1f343e943b58422380408480bd04d65c0c35286af2add084605e8da3030a3604b818e33021a011c204803502ce23f40d58e1d04921ef43fd81b303dd06164518e7a817b02f400b810d0422061470081670fba499c356869d1b02128c0d583b5052602840078ea72b2204c21dac0ff04d60caa108d4e906ae39ea0c2c26b002e200cb81818527ae3a420dbc1812a5506167198e1d049207e40c0826b05264944108410d9d4603e407680f31ab2394205eca3d1cf5005eb8187e7024a00d47198047021a377c0af8e79036e1ee400b8ea301e616bc6c04017802e38cc0868ddf02be39e401a80470fce06dc3dc80e502220ed416680e50fce218c229844708aa3a947508ead25b2158c32481af017a1054b738da2802f38cc0868ddf02be39e401a80470fce06dc3dc80e5024a06146c085af002e3a8a2d7c7330c36188407c80ed01ee39446d18e0104d642a451e818122c9005e3f3810d036e377c719880f10c60ed4229844708aa3a947508ead0ac646ac324801708250ed6719810d1bbe057c73c8035008e1f9c0db87b902221c94399872b0c3a1c741da8ea52a324ba475092d9035e39b472880f51cc90ed6719810d1bbe057c73c8035008e1f9c0db87b9076a39dc2f88eaa876b233c7368e5101ea182c70041b79bbe187430f842f081206dc3c28ead086e3a842138429098e132c2ae8eab1b46070c46741b7885e1c94399872b0c3a1c742d78ea4830b38cc0868ddf02be39e402380350e4a1ccc395861d0e3a06dc1da807f030a06047528e0101de1ee420485af886a546441a41b78fa203943dc84090202042c6d18e01036e59f2204d1891d450ed6719810d1bbe057c73c8111008e00d41da8e511d2216bc6d180f10f7210bc3f387250e661cac30e871d0bea05242ae8e7725d23aac75081d5086610242038ea3099a2d422fac1af0bea3aac0dc8e648b5f03c43e8967d038617d475543b5821a377c3e883b51b46039c720967c876b04346ef811102be1f9c7488e6d076a05240ea8e771d550ed613582eb072e4f5c6e383b4821b1f440bb8e9110fa48ec728810d0f8636042d78da303a20bac06d802302a51f0e91d8e5104d605dc09287330c36188485488a322c916be3e88e9110fa48ec72887c3085e05dc7198047006a039cb3e81af02b216bc752816b1eb11f0e086826b02ee0134b938083035e071c0e8803b1c02368c6c087c32cf9043630e861f00f603fc08681051b463a8c6c090ff095612ccb10523b9d2205dc7198047006a1a94357861d0c3e0c24125923b060207440ac815300464bb493b807b01a203f408084271c023a8c75081672a4d49de0bb8e910d5e1a94184923b060207440ac815300464bb4719824b008e00d49ae8e0102ce49dc3dc535d82ee3a4435786a5061248ec18081d102a6008c06e815925da38cc1258047006a1c942ef935d1d4a49cc0b584cb0f7210fc751535d8bbe1a94356860b2dc94bb639280e501f203d406e8ea31c021334265860b24e548ee748923b01ca03c407a80eb1b0238046d1808f038e036a93bc61b0c3a10bc71d930b1d5948ee71980350f023ab471d8dd702d61e0c752487d9d2205dc7198047006a0b3443e8e5104960b4c6d181d102a6008c06d80e501fa04047008ea302ce1ee48c4c43f2aa21e14752487d9d2209ac45b8341059a0ef40d7887d1c021f0c23c4d998dee3662893c60f1c013d663dc8e79849e36622fac5f50362380273bc55d0c3a187c2b085691d4a5a7475045f58bea17e47528ea3087e58da736c1af1c82368c07f81b11ccb45d47004e41836e070c70085fb1d55375e023824f0f7136663c08eac90fb071c74843e187c20e1c392871d10f90f8608483e1059a09b419443e19b320f8401e824d008e1ab4357861b0c420dcc6ef8e91009a04649b691e71bae)))) (q (q (ReplayFast.packedGroup 6 0x35d46b982d303f203248d588130fad04c641a8d8f089a052c29280bb0082022c489813100b2031c3e987df0fd200446b7804d25be230408c8d7b02d235b2098c835122610dca7d844d0296149430d861f07fa1a7430e8131059a5c646ba86491afe17e40e3913916a117e62028d6f022a17e430587851b0104c6226814b0a4a20d405d80411226022c06687d30fbe1fa40088d6f009a4b7c0878119026235b2489c1c10bf236323e2c40508a21f1407380eb122620d42498d789227186c30f845107fa02ec35286ad09be361424c887d12265654136826318ca39541698e368023004408a8d6d25b2377a3e2c40501761f146dd8e1d010e380270ec0bb080a36ec3e2861b0c3e11441fe847101921f4493380a31c03183c6324ddf8a8e361a632c61b0c3e11441fe86a50d5a1abc26f8d850932244c43e8a8318ca56526ddc45109251f1622882cd2df6183c71b82d30926395238bc61b0c3a187c702844d29f620d40a583fd1ae211c4019808701ce028c92587c90f8a06bc93580c9059a1c5cb7d8df105a64a0c6f947178fbe214c29280431c1e10dc38b8e070a8e36b40088dcf1b7637d40b4825b0f7936eeb818e0f086e101466984150aba52ba38bc43700861cc438e85970e2e15546fa95431bde09543e6936d1b9d0436202876d01761a9435684e709be043430d8ad11b76199c3e18ad69b771874569861b15a23564707410d8d5a101435280bb09ce137c3b6800b0c0e17ec6dd96f5021a1694566410d959e04347684dbb9da2101439287311d8e162c2af8acc9b473b1c2b18de69b37142c2994d998e62186c30f871d08020ff422785549ab319a456a4c6584c60c02484c10305f91db6005876d1212319470448778d861cec3c947cf81da02ec35286ad0c3a392491984ab09c213cc2c28877063a1f3a632c8351c0a03b430d861f20d2552c24c8e07036e36b41fe816b1c1e00d403d84451bf202e470182b9056a12cc8be956b23892426392861b0c3e1c746b8971b0a8e38246fc854d0ff2581c3c3476d8eda002c30380bb00821ab430d869d0c3a187c4848e4918ca01b4217844d089e5ba496f84a5021e046420085250bf61e147638d591bcd36066b78d871ab306f49404c658d3a1ab430d861f07fa183c252487d80821cc430d861f00fe01f403480770306052c43e83fc92131ab435280bb1212137c2fc84e492131ab430d869d0c3e11141fe84fb09491db605d800b0d4a1ab430e88350eda23f672492330bbe13823b6c5fb0ed92326370932890fb1d44398871d07ea15540bd95c302791db600588351192186c30f887d1212151caa5876d08e23acc75e800b0c36187c200852503820fbc3e9888d1d8e157c030476d8e621c942c58c651d5e3ac447e912b0ed9319675e81c118c92426005887d106a186c30f86071212113c1fe847103823acc75e8c6581da0fbc3ec88692b81242638e87310c36187c2aa840108e23b1c0e08eb31d7a1db489583ee90fb20d40818eb51d823a2c43e8dcb006a3b448348499036e3b2c05c8ed702d60ae415a8e271cc2094437b91d690fb3a2c75a88351d8210cc07687250e62232430d861f0a8e552c2c588fd0fb221a4279847107fa114443e48fd81da4fbcad081af02aa379a43ec1030e4a1c74059802310f9232641a80a18c3a12ac72485fb014121f6ad58786906b186c30f844d2e1d20a62d996f48fdf3b4475985691bcd02860508ec109663ad23e1c73b0d86597a3c2d4e50f0a157c2b08de08f0b3ac42b48de48ea753ec70446578be21552249c61b0c3a4a0a108d7030f0d06de398861b0c3e1c7422897252c0d04362e48008814312d425c8eae80435064050400b80163a9a00bc1650cad002e08685ed036e002c6dd85ff1d4a0844aad85c10c0601340058dbb007a04648f380852ab6149475581b51d46005c01080f70b362224446926b0ff64d0c0f78da3034e124a108ceab0bfe3a940da81b71bbe39dc10887ef10fe180c751866b887e16820dbc00b036e36ea31ec7250e62013402885908c4b04540a4460180964dda2fad3ad24a5150e08c91e687c356948af43b586825352116c61d0c3e46a2108c1151cee05220dbc16102de377c2a18ea4802f3aac0058dbb007a1a94356861d0c3e157473b855f1bbe3a840268155085a5c148f3400b802e39a40058e51036e1d4a086c6071c01002e00b8e690c3a188400583e118ca38ca005c10d2a7a002a086c0171cd2049412b82531ca20da470e400b8016005c73481690422377c08885f51b0208b4097810d076908b600b8e690c3618841a083431c3a39ec15c822c8beb08446ef811100163a8c00b8e6902d2186c07983b5025e0d041a18e1d06de0dcc71943b5808a005c7348169006a1f848d3955106e60b7c719421180163a8c2fa82110fc2008400b8e6902d200d430d86210c0239443128e1d022604bc1a0836f2a2608b473d8e331d5a0a4c15c8dd71b02499c1da462584221f8400b93491cd1180600b8e69024a0da49a48e1c8beb005c73480e501f203b407980f71ca2368c6c08e0107c2023c0e28e3305d2036a108c00b021a08422d7c25f05d247fa108c03500163a8c01080171cd205a410891a68927573c6c04211808e38cc00b8e690c3608441b78e1d06862422108c1250e66187438e915d06d50086217843f086638a4752400b802e) (q (ReplayFast.packedGroup 6 0x3af4005861b0c3e1a7405f86ad094a0ff42228451085e020403f84010a4a3664392871d036e1e1c30e86212a86090494a476d9ae6550c6bd41b78aba1f5c30d86210eda00cc0db87df84560d846be47d7ab8e54723b6c16f01ee1efa2fac4ab0bcd074e2ae85630abe378c76081d302a902fe008800b106a02fc07b80f5021a395409bc08f016239fa05fc61b00161cc438e85f50aaa42347598ec7106a3af43eb8d9908e20044ab481370eda4fb43ef87fd0aba157c76880bf1b52074c0ac40bf836602fa3fec011001620d43b693ed0bea55a46cc84710fae3af430d87310e3a15548468eb30ffa168476347fd9112223493594610ea636a23efcde71b4649a23ebc5f500221f3e0d28dc48beb04dc00588350eda1f3caa187d702865354292801125824fb42fa47d78f9e0d647434543809a150a3e7c76d019104de005876d00821cc430d861f0e3a01fc03e806900ee052c1fe87510aaa04dc98280c88beb3b547638e230bea379a3e2c43f09e649642cd47bb9cd60f04729476d8022002c22881e30bf209bc13694f08ea706cc1f74657836e363c6c38d7302de09549cf45799b0e35bc6c18563036209722a3c0f501de35e21f5c44f07d5138ea828eb108863ada227c16f02c237921f5d1a70f721ff493381ef014606c46b743b58092011c71a436982de0c8e0b68e6e836f00dc0198d728267091c8ff9294821b03dcab640bf89661ffa050cecd2ae23ada008c00b017e043400881331d0e1abc39980fd10fa07d40e583a90c1a012c02087250e3a1e1c1d6839306b2020c05096e88267181c05f4011802202fc3038da8821b02fc008800b0c36187c228960707fa1494099877f036e15342718d9f02f6369c0fa860f0bf606bc0e38da5021a364c21f878504bb045494041b7801602fc3bf825c826702fc306800b017e04cc0db825d8c36187cb0387310e3a181c2aa41b781fa012c22884930c36187c1fe960700821ab435787330d3a18840bd854d2452129484a8269011e0b0c01781391ba904ce30780bf8022002c6ca80bf08a2124c3c08753001600446ca825d0c3602fc228861d0d0a37d46f982571c0a03e46d68169006a187c30d96070a4a11441fe804b00821ab434e862104c609a46f88def29ce011c0db8e0720d21294047802f021e04cc3f091a7230e0dcc2bc8dce836f011c6f980f91b5a00d42cb843f036e195c92f425d8c3e186c05f844f2c0d02fe3a98e0f04ba37bc12a80370096010430e86211c0a11041b485471c0e02fc6f987d701f20c8c40287cd1b9e04648f3808f2e42532c6f883b522690c8e3e48e090c36187c2a6954b080235c42388089054902fe1b485470e4a1c743c383690096187c31080411c0a0c8c0798d71011e00bc08c8dcf0a8e381c30d954b04ba37bc2d78df103f203fc707844104d646542228e030ac602fc30881d51bf90c8e12e85af1be203fc1b4804b0082188430f83231ae2023c01781191b9e0dcc6fe8df505d6512a191cdf1008e151c7038e0f1c0a11046f78255006e186c30f87c5234e223c1918df50eda100429283ea8edb026c6f886ad0d3a12942a6955b2a010c8e70784411bde09546f88047006e1f143dd8813013607e4357826b232a111470191ab0eda0b34b6b94c506451f162a38e0702e205946fa8dcf04d646543b683f52ab51db630d861f0802113e2a68e0886d3383c70284411b5a0da46b880f3089e1db40b4816b1bea59e4703476d84ba37bc2d78df1008e383c12a80370c36187c3dc92670fba582c3b69420889f0da412e86af0d3a55acb9082c5089d1db629284710801113e6b8971b14f10da6ae784991c110976707804b0d5a1a743a9876d1bea096c3e287cf1b5a0da46cc803502d2129407d87d71c0e5bd42278e051be603e4ab58e0f0882010430e85a70b6a48cc0418e0304ba012466995088faf1c9438e85970f0d1f3e3b687250e3a35a23e2c76d0e4a1c7483487868edb53a41ab8df88e2f0d84a8946578c361884149948f2e41167e30d861f08a25c2cb0344e38d5a1a7408594c08143188430f804b011e0282098c4cb1c91028601787310e660714091401180161db400881310016183c05041c382be4f0a098c61d09563924020861b0c3e380c25984b91c0a383422694fb106a052c1fe8d710a4a11c415687c9111a04c42a38e07086a070c6e7856302ca167a0e1c0bb009a5bca098c7310e3a195a008c76d001600440988e030386186c30f844507fa11c430e8e4901761a943568e0509c2541c703843f0f9d070e30d861f1c0611141fe8471211a187472487310e3a53ec41a84c71ae2383492581c3035e373c2bc936d0aa904c630780bb00161a94356861d11fa1ab435280bb09be002c09884e3001611442fcc61b0c3a1a12271c0bb0d4a1abc13682631ca638d418082d3150504c605d86a50d5a043426f8eb70c361874098410d8d4a1ab430e88fc80231db405d800b0d4a1ab430d861d080a043438b87c50022137c761813195a6356456840c98e4a1c743c340118e621c7422694fb029603240bd80110c36187c22683fd08e2492c0d7810b03e9004641a8d8f026200446bc40c98c161552008c0eb089a052c2928835008203246b781bd2b421f4c3ef87e900210326045825901d610dc085804301760134271817525be043c08c8d6d2ace05a46bd917b04ce) (ReplayFast.packedGroup 6 0x12c01d808f23ce1c94398861b16e617245b4858b029a13ec927831f277d06de0e882eb01b5066e8bc8de6817b036431080110c3642a405f808f009600ec8f3810f014212ac26684cb01621ccc2d781e30d5e076c1d48543033636f471a8e1f034a02f440387e1269239ac4518e7c817b002c05e82128337012c01d808f23ce043c00885af0c42186c854805300ba002c1e6819b1b5e06940db87db10c2103c2af86091c7106de2d786210c3642a470893491c5a228c717419b80160f3430e8649265a32a44318e190263002c01c861b0c3a07e431387a903363512058c733002216bc02980e5001600e4357861b0c3a38fc7138de91d6a3b5c0fc80b1079a189c324932d16fa351443181d10f520ea40cd8ca0817f115424940b1835e036c1758e9a814306c4008808f009600ec8f380b1021e16bc02c805d01ca002c05f80df0956133426581311c7e38d41e6856901420522098c7310e660514091810f00220394098951f0f0a0dcc3b8826b1cea15a47354131802201743f588651cfa051400583cd081e4cb42b487851dae114c24940bf8022023c025803b23ce1cc4399814502460bac05f810f002216bc025951f0aba08b471883731d26399c96c826b02fa493c74b40bf80220bac166808f0162012c2d787ed102638bc310861b215200ec02d80e506e6386473381f904d65ca40be823701063a7c22386491d2502863f58865081d004607a80f70b6e151c72a808f22f2396a005c00b1052002c050859f0021026630d86211cc642a494a40118022026412780c92e06398cb8192952dde38ba04cc01101920264a7483571d19029eb818e6281335c0c94a401180160284a7d93ed0022186c30f80991d72029c2a6954b1b0e0f3caad8de4814f02640988eb10192074c008800b014253ec75c80f71d9a4fb430d861f2ad2370401a94410f721fec3e4887b0fba02fc292840108e212642798d870956029a05fc0991b820044ab480c90262074c00580a129f63ae407b93ed017d0266064800b014253ec9f681310022186c30f81b708e210040dd809903a605bc292838704221efa04cc0a1001653ec9f680c90262187c30d81b708e21004292854d037602640e9801102de573c05f816f1b7a364493687528133074c008816f001653ec04c8dbf006a4e7a0ddc00b29f6004408695cf2a9906de00580a129f600440dd80a1001653ec9f680c9026206dc0e9801102de0e1c1568369042207bc165c7b924ce0b2a0f7c1d3002205bc1c3821100ca21a40f74369801653ec30d861f2a9612646df8dbd0966573c6c842ad8142002ca7d93ed019204c40db84ab03a600440b7861b0c3e00d43dc80650f7a499c3ee88690ff6029c0f78499080214943df41ef801653ec6c28d832b8217b46c640a78022002c0d580a703de028c1568293035e02140079263025e14941a0814b00f603741d88d9c836f074c008816f070e002ca7d861b0c3e06dc29284010932553410887b900ca499c43484f31b0a0b2e0d395de842300d401b80330eda35b20e9d703076906de008816f001653ec0db821114920266008816f001653ec02086ad0d5e186c30f8eaf0092158c6f180bf1b7e552c2a181d3013102fe0d280be8423002ca7d801103770394086954d011e57ea0dbc16f0b36222443081b701ee03d40868eaf1caa10542d79260836f166c44787c527ee3aba098c00b0142186c30f84452e16423205fc1132acd02860508011034e02fc6c440a1801606dc226861b017e187405081310d0a002c2268011092635e413783c11af504c605f81b700161134050849305be06ec30d861d0d0a4c2c12380330022151c0b7861b0c3e002c22683fd0296149430e8131008e1efc21a84fb1c921eea098ce2b078238b2050c61b0c3e002c0db844d07fa141438e8725042202840dd87310e3a002c0db844d0296155429280bf00221c9430e82cb1b1e35e41b48443009604c43c38579232a0e4ca6a42cb9cc6004405f8547037605bc30d861f001606dc22683fd08e21cc438e814b0aaa187401982ca814306ec05f861b0c3a33ec263804d00a218f4492892112360b5405085630cda0fac6c144c78e621c7400581b7089a052c2aa87252c561e1a1f5ccfb002206ec0b7861b0c3e002c0db844d07fa11c4398871d0296155430e803301de0b2e16595192466138c1da918a85970044077816f0016010408c81730a86054c04281af05950da635786a506120c0430d861d1b1e35ac6ba82d315162a343348a8e837706dc005844d0376124c72b801107821e0473741bb8e621c7400581b7089a052c2aa861b0c3e0ff423880bf1b0e004407795df24ce06ec0198ecd07d6138c71c8dd725820da41ac8e8287d706dc05f8d870376138c7668eb10092004407780330c36187c005844d07fa11c4398871d02961554020804f0cae369c08085af1cae022412c80a307d61f24a6a84c70ea1195e07780330c3a188415687c90482131e123826106d251020ddc61b0c3e002c22683fd08e2004430e8e490262131c2558da71d9606ec92541b79d8e004475e800b0c36187c34e80bf0d5a12941fe844508a210bc04084010a4a36640b781b70b36223c3eb80f70cae00cc7598049234e096c12a8e712a86388a32bc61b0c42360c02487df0cad1f5e005861b0c3e1a7435684a507fa114476a41b78022))) (q (ReplayFast.packedGroup 6 0x114c1fe84c70b3228922cfc309239916661088041007a560401f885b09ae19ec4fd89cd146a1b842bcc3cd141d131e3a4803f0082131c2a48a2b268e25f22a4c2110a8f1af4b4244c78422131c271d39511e213363d888b8898f1b0436d8759007e0104515948510b5123e01f8041144a1914368897488a70ff4108803f008227a43a389ef0c86191433386d112da105636d8a7f082747649ca43fd87fa104c95889f28827084401e80412b024ab42e092b1142a28044e98461262a100636d8a4087fb0ff41088759008200f4ac088df22321e848e989fb0b92283a1fec8df223208443ac91d313dd0fae29490f6879f00f402085190b4a155a1e6c461262908461088a1a876b185493742118422010401e83b525161cd449a8195290e26f21dac95f126a062c50d43698d925a0a170c6b90d861af43d38a2485ab3e7c0d48f08859f07040de8fe8857b3d8c0df8f44855b4eec7ef4299987e3e8211fd0532b5a3e82109c747268d084606589f483f33b8c0d38f9883df05b47dc4087875648ba010c08701ce0084b3e41bb938617244e341b78d7a1e4a0a6c14d0ba217644ee414d928a17344a64095808e010c8078ff31ea602540dd81b71df607e40f786cf1c8a08147f7901b04223fe414c897712de05343139013091e402a108c0ff285d07be0218f53201e07bc8098137820204da0f7c1ef2036053410841ef83de07e40db8efb037602540218f53008e3fcc13186330c6a402c7f7847712d20a649ea8ff8842307e40db8efb12ee273c04f892683df07e40db8efb008e3fcc8078e45040a3fbc80d814d144e273c31381ef2cb6402a0fcc1b71df602540238ff3201e1b4c3688205203607e422381ef202605344e741f9812a1b4436980431ea6403cb2d900b03f2508c80941f9a01e011c7f980950da2081480d86d3036e3bec0a68477139d06de0dd809500863d4c0238ff3201e41e4265901303f21b4c15e86d11fde081480d814d036e289a102c2630896196434241f9808642547a941ef888e11148098477201506de313900b012f1114b2d409580863d4c0238ff3036e010c7a980950202404c07d8efb01fe3fe403c80471fe6403c11e82430a56081432c8fef058a406c14c814d12ed02560218f53008e3fcc8078deb1bd206ec04a82ef040a025c11e414d829a1bdc7fc4097a01e011c7f980970cb2406c6f580431ea606ec04a84231bd20bbc13984cb2026097c7fc86f7131e27f43af8a470086011c37482e1235e1e7204bd00f008e3fcc0dd8deb00863d4c04a8de92cce0bba04ac0df004e009404a80970cb608fc21341bb80863d4c0238ff3036f0bd4803419b867e521a0a6c0471fe6010c7a982e904be1c4209bc4470996141a098c101088e132cac48426821b03b41b140db8f220eb2060c5390a921cda05fc2a92669014e0298aae817b2aec55b874b152a2ae4058d43b00b7237c02cd1192729014ea4a8ab28033004400c8dcf00b2002c1ee86ad0d3a183c6f180ed1b26014cae7401980b6183c00c405b80b2016c00583dd0d5a1a7424f95cf1d7a03b46d4405b8c0e0062029c607093d006602c80110162045405e801100b200ec072861b0c4202846ca80eb011637cc85480bf1bde33ec00c8051045a111c02e8599059d006600580111c060f34707805300b600e46f88cd303f200643d48859101e4cb40608236817b004402c802322f23822058ce0501da03e46ca8df3147a37e2050c03b0c42187c300405d8e4a1cc4050859080b302f4008805900ba182c2fe8e0880bb03cc008860d1c09016605e80f300221c9439880590b22163c2ef814d0bf6381202cc0bd0022036c058805d021a01646e786051bcd043670386051d8d017600583dd0d5a1a744cd405981e2039c008805900ba002c30d861d0c1e36546f98e03017e16bc1e6856319a6104c6618d3510c20fa4444859a816302f407380f30022002c1ee86ad0d3a128c7028de31b4a3ae40868ebd0bde02c4760410d83963a52058c05d0161036e05e80f101ce03cc02e800b07ba1c9435687330e561a7430e861f0e3a08b421692e90946378c6d28e551d72135476080b10d5a187430f9689276902f60088d710c0e3622058c5610016186c08a81bf25022da41f48b408143111ca8c401180ba002c07780e900220284aa68d6b017e16bc6c78d750162360c1e68649017a35bc08a81b101b6104ca28951e81b702c46c185690ac636342f88d86817b02840778d7d014203bc00880e91ad616bc6ba954d017e363c0588d830c92002c30d861d2dde35cc3138d7f03a207a45be40a1802203dc05081370219028607480a10c0636a2058c4cb02990286025803b011e479c00885af017e188430d90a900a6039439980a10162037c16682eb11ae02f40a6813101b63862098c10f001618746e88dd31bc20b540fc83cd235632a4098880e829b187430f835081b702f404780b1002248dc025803b23ce21bc0a8822d0012002c31385af0c36187451e8e8b1c5e39f467586491a8902f6008808f01ca02c406f82eb017e3a7a058c0a1011e004405f80e5016237b40db8e9e81631884008861b215202fc047804b0076479c08780a10956133426580b1036a1884008861b215202fc047804b0076479c08780a10956133426580b101ca002c0cd81b7017a002406d814d0c4e38620a6c4cb099a) (q (ReplayFast.packedGroup 6 0x23423fdc7310e4e1cb438f902e8fdb178cb4447df8d925a4a3d3c6df0f4d1f760bf94428983171c26047db8e6a467a3ebc0372d851dc639e96b08ea71cec3b847118d761d4a2f2c711001511be2f2846e8a5b1cb4296430d89d20c323e4c79126890436021810c8bf311542fc47bb8d86502a354c6a9285513f623384fc8f5f172c912400d82be003206ec10101b91eb628f962689a31d2c26843678e960d9a04ac04501291e9e360890686eb1e241ba47718f1258a23b6c73d2c5d1d4e36c92308e230494a0a414b829645fa097c74b237d028e3608a80807b577485240138d7e56d2006c111025d001e23b800d0f92028c003801300791b563b193928cdb5aa497c465780620fe428e832723ea02b4253463d83663d4231ac5190b4e1522314c69b0d42137a26cc4fb25f6137440a944689a7136426986b6808300c40288425241601021b5c74b06d5054e0bb815302b2161ca3c40c182fe0304a214237808e1eb411b42cb80660b2a300c1b10291103e3ea8865018e004c20740e78066039c3d740dd899603722f8c5190ec64a322dbc0d90de20ecc987446f80621bc43b284230cca5994237823b24164b840a885948b5f174c2ec8b668a931d242aa4539887211048744535806a00cc76d452d82fe14e4a2143cf8a22171ca5b43158dba220443984e926390c3622e86dd09750bf608582fc85c30b4c84141bb8d8209d4186829e836f00c4397923d244101d63698287015a0b12039c165029101c629a87070a5901be14582fe8083109429384290ca6138201fc031009a4a1201ec03908ee10e49894031807a1524170874b006206dc01f8041133226f4037897f061606ec5178643148a199c36f83cf296a2314384966080df00c4170807100de010403980751ed628c40ddc549007a00c44de81b72862266201ec54905c21d2c01881b700e201bc01e803f00e601d419b91432a2e0eac1c39717133225fc49a86cb061609d42d789d7062a28c439d879511ce23ac40d888110a20a8c14f8a450dbe5b740dd45af85c21d2c01e803f228600c449a8549075625fc0db899906f6206c473939c8af3239c3cc4549806229321fed6a528750b860188a45149a06dc4cc967f006226b2109c27b2531021e3a1938480771aec374923123b2481a018c031036e01bc01d803f00e6021c19482131e21021e0438a4106220b82018c21300610f3e01f80410f4e190c35c945c8427021c52082e1036e01bc03983290622084c01e8fb30c0e3e540d3892c8427021c52082e10622084c0d583c72d762122109c087125900c6043892d079e021c52088fb05c206dc037803b00620104039832906223c7c1fe897d042628ac314862722a63ca446188cd0f021dfc88c88511e363c948e983c704a605a421d875703da0dda1fec08714820b84188827529a25aec40b43cf810e290417081b700de00f401d807306520c4476f42e1810e06dc4ca41bb8d7600f402086fb0c4e3ec2043c1bb010e152439c873d0e760c544f4408787fa06ec17083cf010e0cdca8b83870a921cf419a896c879f0f3c39f854991b60b821fec1bb05c206dc1fe89811306016c8b443fd83760b841fe84c713650ff617086bd08f10f3e0dd82e1098e267a0ddd2ad0e920f3c1fe82e10db617044e389c303761d5c91143fd87fa524c17043fd91be44643a483cf24220b8436d81b7130a0f344c442e1836e263437483fd13de0b8401e80412b0215e44fd42e185c20ff401e803f008227bc4e689a709ae289436185490eae56044fd45498e7e06dc4c686e9294511e613d93b285c311e40db806f00e627344ba832907fa27bc01f84d7144a1cec3a582e1036e26348b092b9136911e61fe81b7007e15244f7898d139a135c512873b256a26d419b9517061611e22a4c3fd036e00fc4f7898d139a269c13a84d722660c2c9688a24891f08d4b6843fd836e1d6439e879711be4464a41898c86270cbc1da42118e7a1b249789212836f0ff41088041036e0c4c7b580870a92290451589b90eb24e5430a87410666123a2a4c1b70626021c3a583fd04221cf41708549285a26d2263c05b07cd11e61c3970887cf1cf4b1643138b5e06dc1fe821106261cf41f389b9066e2904a8b8401870e0cd21f3c40104210c4e2d783e7036e0cdc189821113721006200962487cf08442d781b72a2e0e1c1898a41066b0c5c9269394862b00fc02086cf0c890c4e189821111b6283a189d30111ce220418a82110626236c5124315836e1d2c01f8041098d0c4e1fe8211292a143498088eb10a2239441b885f0d9606dc1a082cd00621d64b17943f0f260cb4a8b838707860f1418a831308f214cc29783e702de0cd402283768b5f0ff4108897d0e7a236c4ba4593a49a455a0dbc59307fa06dc3a082112562237c88c939507fa08444d38759065e58bc50745998db61bea2c9c9ab036e29041fe87410c2a08443ac832f23a6123e47894cf142906de1fe8211007e01040db89a30e8e190c10989ab134e199c4b3873d0db652d20dbc593036e289451580b1042106de1fe8745042200fc02087470c8619ec109848f12e606dc4be45938422164ca198a408b2700fc020913311ce22042c98747098f191436784c68b270844a198a24898f0a4c1fe8525042200fc02086d50e8e190c33d86670b26114e36d8a7e842700fc020821287fb) (ReplayFast.packedGroup 6 0x1d648e988f10f62524c5ea439b86620e6a4b3c7370aa20f74005495fa9424e2a4a8c077072d252e37295308e1f082c1c3836688eb1b6c13c83170e1e18c4a0888c308e916763ac85798666516c2ce85788f3f09e43cf493584d209bc1b5492d81a20c84b1a412f8cce04ba48ed32711bd22a637086db26e90d5e1ab822683fb0a0c0fe48a586b25352450c2812cb921ae24883fa8c6f024431b4867a54e229a422d5e108ee51320cfc115037a067a3fbc3e511760f0a3fac7990f2e1a1c38192228fe31b44a1347dd83b64fec0ec469984ca0d9a318c2790db60c5cade94d08907120c13d87890d7a1b7c188879911ce23ac41288810d3221440ff82db103e454cafc83c7078603b4257824f2b9914c63c6966c869702dc05c802327210a863b487dc835b1b041504001869600040d685310c62288a298c5310fe2272c2e088a08fe321ac4f646578b8e488a0d6c6bd035a15e646f879888fb086c32b8550835b21140d680590c6228b20d6d119035a14c423e92f7272a275223ec867035a14c4333805913aa4bf490e8a0511de27920d6c037035a1cfc49a943a88f700cc01b8976835b1af40198037035a0c5c14e881b0af106b60d6899d12d624540d68dc7032a26c20d6c73d11524c7cb16405787264652000c34b108a000448e80570b82271450686c9006600e401a879911ce237c474887122321fd423e848108f606b44ed845b09ce07944a58a190bc61d5490f9483130d015e48e85b3006600e401a8057138a1b24506879911ce23a443887f508fa11ec0d689db09ce078c0f286110bc6252a02bca0d0b66211401c863114120fe497b84d725fa48742a9868113f2276c2158057081a26841b090cc8fbf11340d1c1070a0d01c6133839680af50ec46f9119240e286202ad1d111e220f43d887970e1244ea001c4e90fbd000648e834b13ce00cc01a87f7035a07949c588e510be1cf4001800100aa015c01c803500e2366c2d088890fe2068ca3f80ca8fef1fdc475938a914300e4367874d07f22544868486b8e7a22a442f88e5271514c6364892c86970d2c51f85b313e216ac4ff850b0b2e211401c803510d625ec45088f511e622ac42f89750a6228a43a289a90efe4daa450c973108921ae4228317006600dc4508972869721144b7834b10d627c2450c8f510360a72435c96f1496211451f895f13fe177c2f8840510d628a433488a51142232a435ca4b147e284c0198039243a274435f93a5295621aa4afc96f1496211451f8a130dc200cc01c92a511ea22ac43888a5145248744e886bf2749229635d895e8697292c1a58a29147e00e44ba94ab11490d2e4bf89ff0a4a00cc01b897311ea23cc40d88b3105e0d2c51f89a912fa177c3b18a4b26d63dac3338681120a4adc9f18993080a259a4bfca4b0dc200e44b988f511e222ac40d88b3110228fc4ba8a2912fe199c53f897b23ee142c52587550f16185c01c800b006e32b495b89a91326089450985c924262744a3a8dc710220ee470d497f8a16292c3aa878b0c2e00cc01b8cad13524dac4bec97b12ef0c5c14e49758e8204d24b9d207149525be4f0896f12e627fc4ba91e5149525d647891f72936284a1a5c037006a0e241978745069525ce51f884513c219a45148a4b272a23d4478887123ee11f44e892fd13e25334509447d806600e422e86bf09d211f24b7c9e1108a00dc01c8a3f12de28a435d862f114a44643ae8a4b2c72284a4b8c1f103e6020a4b7c96f147d201e40388ee92df292c42289e112de255c9ca93e311e2101420691f713fe178450985f1299a27c24b7c75d0e8e1b8c30b803314961e2c9ca93e311ea23c42068871110227fc53f897b142625bc368846313e24bf44e886bf09d24f1a4b7c50d032e32b44db8dc7135125b62eb8147241a5a824b4d6410ef10de6442850b2b2e0de42b749678de24bea4afc037007219a43174845908a28e24a8c033007200d41fc84d71e6a3f2c15c836129220094014967322cd22a628695d2908b21144ef88a912e21b2c50591fb1475248e3cc91b3293522a64a88ca91416065449146318d864ac4454863092a325446e389a492a300dc39f9361126b239441793fe908b21145194631806e00e439d8630908b21144e48935141521164a88ca9108a282a4a8c03900161e444af88e712a2259c4c59475260225c24b3c95f11ea484451d495188ce1af401c800b0e761cfc51089a50d9e371c3e4897113162544a4682a092bf119c01c800b1102257c39d8a210d9e25443e4898a92bf236c51d42a1806600dc15049518dbe1af439e873f13d6269497b8dc70cce585c4b849358d7a24b601980391269211651986bd125a21144758798925b44bc4c58a330d7a00cc01c892d139224d6230879923c61202496c197102225422a1c16502d63e42018c0310a851d46018875087e700c41f94927806247c2492c0312aa91d3e018874e923700c48ac44a1806212822a0c0310a810676018819c8aeb00c42ba491380625222483c031267123f6018933691f700c4a0748c18062500a43ec031228d21be018937e90cb00c4970486380624b8a430c03125bd2166018920a906b00c48fa432780620c9a414c03123cd2056018917a902700c48b8402f806200ba041c0310105203e79390b108ee42aa2acc7310ab2002a403d1e923c91ff630a8743065e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7be0b381ee9ad705bc4ca4977866625da23ac6bf08e918060b086008b5f17342d749d3820635aa435c16713a500b6134802c86af1134435426784ce0d5a296c7270a59088634182209bc31b7caac48398e7e20e2165c0ef0595377e39f96d8833b1e440ce4dd5a00a06fc8704dd1836a3a726e4cdc9034a382a6dfc1a71b1134d60488d349b77425415784c49b5f01240218f7c9b4b423c1a1906a9b4703d407b90b09b3f4cacaf185949b3b2e4c25a8d6c9b371ab435284e0833f022c0cf4d998e4a1c8c69acd3522bd289639787331449364e22086749b2303a407a8f6e93f327e480f825320550f4e1e98097229d261e6c88987159e174c5744d9195de2bdc2e38ad89b1f0f7400582fb05e612226c2d1d323b216626c1c61f0c3a1ab4352969e9ae73b446b98ed328ed3606ae7922b212935fe83190350dee416a6bdd4c903b12e46188831717210c86190831f010535e67e181a5208935d67ea81a520bd35ce79d81a720bd088611087f09ae31b6c3ac8d6fa9021bf26b6cf4103523b625becd6d036a2df26b6cfe7037e417a6b5d52528cd12e625c90fa889311248304a4d875e0eb415c836a940b28145264d698d7a1afc56344b989723dfa6acc1a7034a3b82513ca27034a069c7744a27944e3e724fec9fd1f89273e0bf89ce9a8b02b40918d358da60abc35b4a2d945a4aa23bcc4670ef133eeb8f8d9499d7012ca3b808f0245277e36982c68e031c044ef4cd3914214ac1624cc3958e32b62748ad699432a0c8224c65817207e261fc13d023628ca5ebc2b52b1d290652081b303623d22520cf57037a3f6214cca41053126767e781a520b118f64ce863d25792f5633f808285c30b848524bd3874a0eba5c9cfcf03523cda5bec1b1202d2d4699a946a961718541ba4a8da05a2a347d64ad3a1720f0484e4a8fa02243041b99086951b06ac78e4a8badea127a541c1a71e5d28b60d281a71dbd127e34e86ad093d0fc65169048852b20d41f8829482471ccc39881229503553c6fc4a4d9fd606fc8314a49a87213824ebc04513ad27fe50289ff13fb06c44fe4a45856e46c2520c1a5034e3bb251fc1a5034e3bc251ed71b1ae2069c0d28d6c944b03041aa8a2494773eb41e08fb481ff09b407f4a3987823caa170c2e11eed017e05680af00bd28d61b082c4840f097c1034a33831e0eb2164c69d0d5e0b224e7c9cf2b7528c602f80b2945f06947df4a2da05a1bdc8204a2b8d424d6a514c69b2c2511260d28fd688573e940d48f0e8577112421542ab85560aea513c1a91e0d28960bf926494471b4c2524a21a14e0f048284a1b8db65c02168c6a12bf90a56017832707b5008614a82d10041285635e86c12cad283e35e94ad28752836024804700863d9a504c035007200cc77349ef93de28224ebc04913ad282e12b82511f4d27be07a89ee941327bc07c80f11e0d28160d881b5203528060df8fe293ff1bdc4ff4539886614e22acc71d0ab1048e091882893ff06c40da901293eb01144fa470181ea1c024efc9df0e0127f60da8ff893f70e7439b49f984a2095c81049df81f2277a423c0370c4e10f442340e781ce49ac87f49f5808e010c7a349f380863d420f7c63b03dd03fe02580fe849b093481249f18e960e4c3c349ef93de03bc07b8f2293df3bfc079903093db21648a74701a14242647b6426584ca09ac1b546ff8e021a1c37f49eb862e0c445c949e98db6279eb2c87592d4d279622883d1012e19ec21349d582ce27524f0c28d25de0c024efc0eb1ebd2776219910093b70144222808293af010c7a749d582d6057c7f249d382c205bc7c74965862e0c444b245b58f0e16d42d3815691f720d447d49d18da218fe3a3863e88af1cb439184570896162a4e7c355018127360e8936c9397011c0218f54938f271c84789c984a241b24e3c25304ae41aa4e2c9c5138e0964125907e938f271483b824f21212716126825b04ae41f24e1c5810ff525b62bf87fa908b096c91347db8eae25b2167c33f0fb50af67ad81bd1fb907e695181f8855b0ab40d981b11e99005600a82cf036206d47a94015859e0af2007d27d0a52003c00a8844937b082443240078872001a315c33715720cdc55d87590c56237c88c91d3156d18ae19b8abb0eb20cb43158aaf0eda2aca315c9bd066e170455d87590e6a1ca439085b30aaa26ac1a983dd07f21e1c55a86670d861cec55b96c50c5526f619b939d15550fc61f8802e93731444983949a936f1ff447849b58e8a4e8a4d9c835230526c6140861b0da21ada0dbc733036d0ac613282b1065526b608a843f002d26ae39087350aa118ee0b5816f02e23e5a153c2a7056e0bba016c63b005a45524d4d47929711fd699388df0fe9269e37792dc8adb490c1e2816102de15b2167c1b3059d269683790bd06863f1a4d1c50b0ebe4dba4d0c7410e8a2a824cfd04f034a3f1a103c207048126760a281b12579266ea318b3e933306a40d38f9a932b10fc2d140ff81fe020a4c7c6db2c75263679d81a91fa9137e23386ed09bd013e02782630105262e28084ff0105262652d85d10bb22b3a4c3c5c90b9a2b32316c7410c59158e2b18016930b1d8c90d49838ac2005a4c0cb0b174e062c535497f8c924f724bec6db079925ee313843d27d125de1978c3a92eb0bcc96d86b692e71b24b4c496f8e7e51fa4b5cbd317ae) (ReplayFast.packedGroup 6 0x1ce497a44698d7a15e44918d510c5e1af44918f0108d2318c6a588cd0cce23bc7ae88ae919b4dac97b8bd1199e0c5c466882c88d31cecb579669115d0de61bc846906630cc4657446980ea0de450d8c75190a11a464e4c759436491c3ab879d11ea23c447c881b10e622cc4288757032a58246a78cf7179e103440396af061a199c6a48ccd25ee4dac68c8f0d18c10de63ab80751eae32a41bc8c9b19061444b2743798dc21d5c7b388f511e623c443988b323ee32042e9840d2936201c18696af1136199c63a8c9906f24bdc6444c819ece32042e487b69eaf01d43ab8f571eda1b9c02a4f5794363d5a7b6c19519e93d5e3ab80548ccb1b844af407580ea19947a9cc971df7065469946658cca3b7e6988195192919963328d2f11b233ba50bc67b1df64dea332c6bd0b3a32448fd8c7e8c330f74332407580ea1864354d5b31965199633389d08c3318646438cb10d7a248c64f46198af213c435e89230c3218be0958d1a8c331af44918a1d14321b743b087490b661864667939d09d2120c47388e5184e220441b86ef0df2199c3c392af070e08c43af833306f918662d98749143a28643b081af0b82425c6a5873b238e309c0cc85090aa20f7444387c30cce4c822bcc19519f101d62bc875700ea18646428c8d0dce174c3ce88f123ee533464e461980ea1d5c3c592470c321b9c8f288f511e223e440d8851032a34646a98f0d18c258245e78f5f1ea518660ca8cf680eb01d46428c9d08d71b9c234c463262901d603a8331832a354a03ad2470b661d243b087570db61e7447a88f111f222ac40d883d10a20654b048cf7142e56345e783311c32186432b8ccd184a170484b86ef1a9211a439685490aa204e409d83dd110e0fd4190865f0cca199c11d862f041601d2234c6ef0e921d8430e938708d611a4354854104760c9c4b34e198d7e1aec66690971a91195e440882504f60c4440f9655095e07fa30cc45d062a59547ab4331a48e1d5c36d879d11e206545098cf7107a23cc41b88f50ec21e2c3238e1918c20b34377833107360c540c8818d04fa3334ac9929b212e0c6411b8d490e8618622bcc5790cae1b6c76f8f67a54a479464046579906195c64d4f5f844a5b6a2bcc7570af138669238c611c3230927aec7b129253d6697b8d4a9eaf1bbc6124f558c06289a7a9d3f90ebe0ccc0ca879d1a3235243a093cc8caf1d5c37386569e9f0c5c1ff4f4d8dca0e8a463c8c722a5157e2b0855f20193d261ee8f478cd21f0a30cc6190a26234a7a2c3891bbd3cd6220865c9e571bb49574f298ebe0dd2762c5611d893c968f0887111ce524a471c23511c53c8e30b83749e3f146c9a74f1b8dc2564a32ec0ed0cba4fba788c5c922510e8e1bd83a326d13c3e2209586919b2314466881910a2582218ac6bf06293c362858e6a9e13082c26b4f07861258fa757c7251d5d3c1633388ca9e030ccc35e8389107250f277fc4e70dfd3bee44389d09dc71d843a393829ab335647714ef38a221d4a735c7451cd53bc682c81a71e6d1f3e3e78e089c33386446a4a3b834a28ea777c3112b253ba606c86f106424e22772c7b311d2524a4ccc9991e0a069477248b7916e0762773c3ad075e0ce410c836a9db33b648234ee39f2e06a47804e73878239ca75ac7351d69039e02180e69dc31a9c35884e09dbf1af49e54a35946628d45e94edb837e3f72751cea320a13b6685d83c1213d3b5e0df8ef29dab21ac4ea8f9e9d87524c9c58b609d6f1c74398971100153ad648383a8868740ec7d0834320453abe38e87330e62259a293c3d122a90206040807d0a4d27dea6d89f71d5b09b43c3444d889a4caa293c8150a4d06f67bc81bd200d3aae0b2816b02e23e2a753c443087e44326f4c7850c0237a2178c0dd004e0bc2089c1bf1fbd006e089801b2bad3a963b5877702ee575251cca391e393a8e0d890069d4306cc0d88f4a883319f43b0841926413a560b28ea090bb041c74a885c9d4305c47ed4e9b82da05847fd4e95a66a1252749c16f02c24052748c0ef01d23b62745c71b0e461e1a73dc7270aa126c637889b09cf31dcc3b387368d531d843544e778cce4f8a737c1631fc9314639e873b0e7e3142736c6a3060139ae19892fe8f3f1b2c3cf4e29872a38a202bc057260925ee12a897a85070a0c0174e698e924d3a733d3a9261101d603a82949ccb425405b885d012613826c5ce0b034e362a730cfc703523cca72bd2a72905395672a8fa303523c3272ac1a5034e3bba4e4c2571391394eb0a9016807b00f485e4437886e10f48734e51886610e48734e419c8240cc0788f0a9c8303d40778f269c7f002c01c80191bce01140b1811511391db63ac832f0ed938ee2e8879ba2421e6c34888f122ad38e6025805109b938d60d98f869c671d544af436986d223c2718c7592c9d38be9089207184138b63c58755262248e2715c75912bd38a61c9808291b347e43cb88df1126446446c4e1f8712219a70ec7b7114d386e9088c229c3344c49de4e0386d60ec24fdc0db13f60eb2700c6bd23be524a171c2e305da1ada1ffc6bd07fe524a6ffc6db0db22e226fec1c11eb937c63e1896a9bdb10e43eb4deb90b2568a6e8c46725ad0efe1cf83be8c0304543004d7f9ba237fa109c311042528066bf86f71401001e07980069bcb05f4b974a258e4228926f1c25f23dd)) (q (ReplayFast.packedGroup 6 0x4794479883711ea21cc3ab86e72b264a6c184823128e608346a780bb100e103437b84be919b3bbc630483f8dde197a40ed55b03b11fb63f6881d107e318c69980cb1a36287c0048d550dba1af4a1d88e7116622044668c2703360ecc1448d5111de5abc3338f5885131d843778289136523362d9874907fa199c97b8d4b2d5e3544445c7610f0e0e1c47f483f901220e69b0949318bd207667c8c4519d21d5c39f945919e91fb63f6881d199e318c36493730e7e239c4728871110220bc0658d1b1aaa1b7427480130df20f7433394d71a96189c9ff481d8fda1fc4404c8df223247949ca8d2e8fe3524c9ce8cca8fdb33e465a939d11be44649ca8cf48dc73d5414c467f8196339a2eec757294515ae37783028a2b34c46748bc319823c94697451393b2280c46c8a0689fb144435e8753079e3402278c86909ed130e0799586883320741bd43d9912e16fa0aec6171c5904ae0658d26819b2eec1bd8cba80eb03340958075196605744088c79192a327428885c9250e1ecc47b9395195d0576066812b196601d45fb83d9195e04ac03a80cd192a057420c8ca908e21ba43ab84ab035e0c44a4188f5104a220464e93150d2e1a2c16e9153103e19bc32e4419991a142c37487570bc61bb43e080bb193a17243ce88f511e220948fb85bf0d2e0b741888cae87b32fdc6598c9502ba32343748c79193a1d5c2e491f282bb32543ab8c9d0a2217240ae8ca9277a23c48fb928718f24874652803b195d057664e85c90a221ba43ab85e30c3a1bb49de88f511e623c4412888523ee4a1c63c846709f6170427e87c125f602ec20288ed0ad62ea42cb86d3144618440e58e9d1a6a432a095c0cd00ea04ac1ec84e70de2204406c815d07a6130cad943d38de21d84aff841882bb0f4c40883d909ce1bc406c971502ba130e0ca87f082bb182427f85010de220442f18761047257fc4c5815d09864c843b985dc89871bc42e180d90986578c27881d92ab635e2278c7612bfe18741d783ad05260d043a58e290f0e1964b1a8a4517ae0ac47058ec91d5238f47128e9108761f5a1ecc3d3102203642f184dd080a170c71c86f107b2078c20c9715032a144a20cc6f1083208e44b843d98bc603646cd8e390c221da43ba8514825701d406683d32e2a0ccc095875928190f4e1ec860f07b2078c1e984f10de2204406c85e309ba10140ca8d570a27354c6a787f127c61bdc38243d987a603642f183d9009a07621ecc3d30b661d2427883d910221b8c28085e301b21bc427f9163016611b435686a109fe14043a485b3102203642f181d90a26532439487270aae07e4a8183af075a0894714836a87b303642f196650fda48cc1ec867e8fe333346a98d4f08ea516c35f86db13d22f3c46186670cd21bf46a483090fe24574b1a46e381b2178c71c8d9b09ba145491987270cff35ec2ab44f187a6065427845dd8de257fc30e80d90bc65994aec85128a2b03642f1921f0f56144a11cc2390cfe4aba289c6b10de2204406c85e303b25324a3c947b10b2588c03b8ee70f6a07e2278c6f10ec257fc20c87490b66204406c85e31aae34c46668d530ebe0ccca2d8e190db611d441f88c3179e20dc28981d9028a13c41bf921f070e2022289c1f112e20c8411c963489e31ac437895ff0c3a0514a3c939b10b2591c63043d3825609ec1e981951aae4b2c62643d38dda1d8413d81951aae354c698875723a638641888de111e904ae0ca8c24819b233406684f11961033646680cd025608660658c8e8257233406680750956524c47388eb1102214410c812a86eb0c84b1f42198b661af464b875f193e1444a49881118f60dd437888e7116621c42f1821917560ebc7328317013e4e947978f1d07ba181c88b9141231a055a10cc5b3102231ec06c8c97193e14443af89c10bc6144c6538753065a086428a84ff0c06183c1e98d7b0aa5145606c921f09ba216404b918c84330864a2293d3046247ac65445139ebe3dac1ee923318ea145a1bacc3b12ee0eb41c483751d0a20e43038df6825714944df89bb0d7a2fe41db83e50622207c22083c7078603dc0f5838b0f7e561c23885b3034e428c8638bd71e6103364668075019a3bec095966e819b3bec37182cd01b220445218a47273a237c8a5875f0a4a178c25581af0b66320428885150a26287450c91bb032209f43d4888b0fa2227c06685dd1f0e3e1430386031ec635ac7c04c81a73a237c8a588e711020ccc35e8753032a352c8dd929d0d262f449b58f6b1ebe199c91986f918eb139cb5b4a47832a333a521c1951e02318a371d5d1032a286437149b982ee51ea466c5470b3a324c3b88c9a9137524c3fad45b11bd1dc63ab85c90a221fd2371c1951aaa287424146a98cce4bdc66e462f8eb25b321bcc6670c7d01d61bc80751ea511a627480130df20f74333866929ae34e203ac3791dbe0de403a84688af3237c88c923911ce220445987550c961306258965888d311a46498c7f2dc23242234c469032a34ba234ca1b08d21d5402a44699a5a2364676437986f21aa41bc807508d234246b1840d0dc61d6c5218a471aaa14442e38463293613044dc8899112e1ecc43988b3110a23a425d88ef113615bc958844101da093c0b293e888d311a46438ca9193e103435e85c72936226443988b3061a5abc4778771079e31ec6538667191e) (q (ReplayFast.packedGroup 6 0x5b241d8832525d6427a3c6c0cd0a271b6c2898c2488d31e2c2348c2b136e4e52234c6db1ddd0f4e6a18c711ace1d7c9678d570a220f4c6b2878d18720ecc8e685b7040e11a418f828f04811e361c48311046a0f0c419929a87a70e243768761019a30e418883c3109e21349b1831317c65b246af415781761014b6940cd8bc60f4a002c075019a000c8e680050b6e097c8919486819b001406681570f1a1dc460c8c591a761cfc3aa933e8f1b386c47988371846317c2478d4c82af1e246378d411ac61cfc6aa85110f2e23941979584819b03342a38156819b151c066461988820e2c1c6813583da561a066c0050006000425581af019a524c475885111ce220441285110d7a1d7c09a8c331e462fca09ac6df0622207c8a9961b07860f1c07b838d0712211463587d3046a4fbc16c40cd8c32309a002c005000601d42f183d30dda187409a8d4118323164374873f0eb2513c0669203178904d6376861d0f1a1dc470d88f1026a1ec490188cd18bd1e363768c6f186e1cfc19783890ebe50745f096c91aaa3bcc6ae40058006178c03a800507a70ecc06c83d303b9001635e80052d0a055a33fc05b0f29055e62e967f1839001603a80030d7a1bb430e85e30f221e341d883250cfe1e6446f91192c3e536484f8005213a181c2ff909b0ac23fd4a6a8157151a01dc5a88e648cff0c9437687612bfe178c4f5867f000a1f0497d80d5083e51a4017478d8dda1e34b6487ec8fe31d7c18947ed8ee2144435e87ed17e630b43af8b0a8fdb1d8435e879911ce23ac440885101960f9418883c30cce0e1c1c48c530b661d243c3478d8dda1874901867e8d53032c609467f826a19fc9ca8c268cff5ae430cd67f18c5171e920842c8a2b1b949b445139aae3bbc6a944fda9b230dc66d95f117c112fe60e8cc906f62f22234c3b10741106647f8c12826b23c43d887f0819b19b4662400380ea000c19b8135019a11a46a197151b8e2f8c20c94871871106668584630b8e14443c6841919ba12fc44c881b0d8e357c26b820b0376359a25fd49b1a15106620c928688d30cdc3c892471b8e11a427e8bc7097e521c60d44bf8dce118c3c6915711ea23c440d86c723ee0dec69b94cd198e186c68785bf25ee142473c4469a48e0cdc6788bb9290e1444b188c05254a09d418588f511e223e440d91f710a20f1c2df868b2379033609a878d00ea000c19b84690196371c0668463097e2f2468888b911ce144ca438c1c8a27206c13a830b06f61b1c9b88cc91e1234e225fc9230d961af45f040cd866e521c5dd88b911d62144473881b0cfe301c13a830b019a4dc410584d728ae3402234c13500ea000c46c8dc70ee22ecc14b949718010a5e3ac96ce826b000c03a81351aae0cdc6e38cf71a62491ca4391e511ea20945e786e70f163094476830b184a220440d8bcf1aa60c9436096870dfa06ec25782971cb217b472f43b58b660ed209ac075000604d46e38bd10d96032c68d83371aaa1e6447388ad04ea0c5c67c86dd0d96206c440837b2d0e06ec37e86fb199e026c10584e70cce1704254944709ae221c6a5865f256635421dac5c10c2104d63ac813500ea000c1da84690dce2f0cb678c150a2a34bc25f895f1a1912fe8cd85b30b8249e446d873b1a5511a68f288f10f620f6645c949317990ed65da84e319e904d60018dc700e9021e1c587be800701d425f8003010e04d46a1971518e2342c5f185110b8e1d7c1978d6708c61e3436e831707b20ed46af85bf1132220441686a914fd04d609a8c5b08d6312209ad24708fa2ee4a198d06810f000c1d88075097e04d40438ba3189631743658922810f04d4065873f26c2239c47288df110220bc449846929362f246888389065e4ffc043820b1a72135c664968f1a8111a639f8bbb071250748c08c06826b236409a8b9d188622e428887570b92247209ac8d90e7e44b45d9943319dd000e03a8003097e11a46a18d0b0a22294463897150f1a1d242d98d670ebe0cbca4d8899112e21c444083b51abe1b44289813519b9144e36e84e900261afc30c86f888d312fc923846918b6312427ec51127824792234c4bf248e11a423ec46307120cbc4538e1f11e623c441791f70b7e1c1c0d2834888d312fc9238cf10eae14444f1878d1a0e587c47988f1105e47dc9438cb90da64edc3fe8ce519fe0a263a485b3026b170426b83f908f9000e03a84bf0fda000c6258c5d12461af46374003a6c2237c44984fd2936144c0658d1126c2239441788e7110221c4455873f001216cc6a086dd0d7a000c60e819b07660e2419793ff0692082c09284691992170414484d70aa634f469c83dd026911a610586bd0dba13a42348013141e34f431396db1a71000e35e8d110b661d249b088e711021cfc00191531992199c97b8d390cd2222c69e44fd99e614449b088e5105e1cfc3c68d090ebe0cbc9ff936509fa082cb6d8d048fdb01d425f88d90fda310c3ab85c9131e488a3f6c075097e4d8446f911911b21cfc896939519dd12fe25f87ed18c2355c5e794331aa51fb63f68cf918c62f440658d1b1aaa44cc472882f11ce220439f86dd2d1e52d4667866725ee352c10793fe8fdb1fb44048b9f18aa1b2c9e591e490132024466c73f260250ec5e647ed988a2ed4a198cf4897f1fb46ab8cf7248e1b9c6a988cd184a0ecc6988c61050a) (ReplayFast.packedGroup 6 0x349a05fc0050ec611c41f881af0c0e16ac30185c10b8e07e424c82e5045e1e448c0919106de2a0405f82e3909a0b8c51d93e51eb612d432e436f800a07640a791810aba02ac2478e67116e01c440a8701048e13d442682a905c6115c0b3c1671f3205ac82142e3887e10e486742a9808e010c7b2422f800a0fc430387630b82171c0fc82e5093a122c24c86030b5611c42ae8a81109a0edc11782a906de0b8c6fd81a51b6d0dbe3c6909914764f947ad8f99207e410c25a81690a521f12154c1d105f6249a117c7810c7e08bc4049140845f123c05587630b8e11c415480f706de08bc0b3c16f02ce3f021b7c48f015602b4140884f223a053c1b79633258d08be2ae909522be08bc45b802709ea091c1309633084e14e4506845786ee561c86b84b51ee50b96303800507e21d8c2e085c703f2127424585ab03b652fc0ee8151029e425407d808f20f20284140884f10320b9419084571d150aa61548f98909f4c24038911c909b28bc82048459f1a06a477a4839aac637e21edc02f10ca0f6a411cfff06e642021f8c5e100090aa681f90430a520fc205fd469064a468c8e082a9017e029413683a70de60cfc41143f187e250da419d4ff02864f44a7a888290631d8c3bf94e110261642411c9250fc50d363a2812d136a20c41a64819947640f2404c14f26111fdea6a94df0b1d1fb621f939e8f4f169490c478d9f6a069481b4619834a3cfa2e3c14302824f449ed45bda6ae26f4a6145239cce53b41cb4513988e524c62444fdab0239242f844698b1a4b1c2c7844b07c5075e0eb8468817f041405f946a897f20e4630448f80f22542244c17b2b7511a61d683b1031e0a3c399833f1365116e2448552883f06a47e843f7a45a446ca4142bb8576171a1ecc7470d020fda1e9c69b0c8107260d28f40837707240dd43b581aa02921d1c3a30b9a172467743a399ea174c697437ba066069c79342dba07606947dd425f84be17245c88c1884bf27ac61141bb838a1382066c0cb1a3502ee13a83d2813b520c8d7928e800701d400185e3000a0b6c6e3825f017606ec454875900024bac255809d1836309461a899718622e642e486c10b2635c41e687050c32361204ec8a90eb20ed41bd8471013a34fc5ef8d610b92238a04ec4ab23a223d447c881b104a22cc44088512c3603343608f932d0e114c91686fd04b602740f58f0e819b03345ed437b86f62f7c6b083a319b10dee3ac83d923a223d440d882506f657bc66a43b59a9e2f3c71791af0a2906ee6e385e304be4bac19286ed0ec20ed40dd8c1b184a172485341bba14e06ec2e48d3f083e2f1a1dac61d0ec213446e385e304be4bac192874b0f220ed422d8c1b184a30d44be8bfa88b71bb422d81ba876b1d84376861d0bc60ed222dc45b1a7e2f7c66c875f1e21116e37483d9083f4d8c47a921087b32f1c1e68bb083771ba46988d53179e1d5c8e8936311e902ee03a8003000a0b6c6e385e304be4bac192874b1ace30e45f186df04ea02ec6b295ef07464acc411882119ba357c45888190d9e4adcab081ba817701d4001800505b6359c5f186c104ea1b7c004874b0bc61bb43b084d1083e393c8538e4d1aae0f643e080bb03fe20842de9124883f1d843768d670012178c3c883d9076b13ec3e092fb212a072c20f83b5145a467429143d99aae4b3c5f18cdd1cca027c6bb809f08c21e9a1e9c8e711d6206c428945485b7001416d80750006178c6e383d304bf0ecc06c91cd04be16da1e9c00307a61dc41ec854718310f661ec829717890f66b54949287a70f646118c152926209c1e943d98dd2116c1ec875923a25b3c47a8bcb104a22cc44080cc87b3116c376876107b1116e6978bcd0eae5b3a1ecc3d911ce237c9b191192d722f0a1e9c75723a6386a16dc0050006178c03a82db07660364189d1cd0b6e225412fc25f2d2a077216dc0750e960b6c0008dc729b20c4c61b8be11ac61b2c28a968310410c4e35e831318662e6c06586d91826309c3cc88e710e2206c44086fb23da199c616921d17fa027c14e93a504160f7432143138dbe1af4255879907fe239c475881b104a22cc44088512c361bec1e183c7088205b412d81ed2b0e11c41bd84bf17ba1d7c06642db80ea371c2f182db186e2f8406586cb1a4e1e6490b88e703c6206c27e84fb07690b6ea6c80090ec21344376874b0d7a0b6c5cd80cb0f32304c47388eb0b66206c440885107860f1c1c381a707c65344333959e85b71af43b082db04ea22e46f088e685b71af406587991782239c47585b3110221443fb40cd862208d416c82db0ca202ec346840518ea1bf2002c005000601d41e9845b1a7e31b418991cd019a0c2478d8d6086270e243ab878b186a48447c988f317be20dc2478d610dda5b246a98d5b0a220c4a22dc075000600141e986db08b6316cac983090622473460d445b80ea000c00283d30db6178c3c6846918d24e5447a88b30a260a2c1d98a8908b61fb2289d39511ea209463486db17e20c4411a880905b511a603a8003000a0f4c36d8469239a0c24ac9446980ea000c00283d30a261d5c36d961f0a22172447988f108d220bc8fb92872b260c449db8bfb243a30423c6c6db0c3a1bb43b080cd0f1a2fc49ca831111ea4d8c5d096c9240633446f088098d2e1fb698a8c608f1b033437687570bc61e3428885c908d2)))) (q (q (ReplayFast.packedGroup 6 0x72ca4381f103e600fc31a858d08aa0144307855d035e0354323841908360f8c1b7897126122054038824713ea13d405082710f8a2ffc1888ce281430dbc21b834d291603e437b86771122019402fc54302523f42027c05d03e207cc01f80050c6a0ec42f0860d075a0a140e383a9232e11541968721051e07140a88145009a1d8c30781af009e017c2558417084621f442c8ee912e2091496184e1048e1e3436b80a105c21e04055849d182502ae21b834d29161bdc61a8c3718461db45f7405f88aa017c24280ab2612205409682e1041a30446098c0911b22ffa242c7872aae112c20c80b3004e109a22ad08d0442276a096d0bf086e1e04984807113a20d34170820d00be1ef40968fd51f563f2c7d98f410c4e1bdc25a8cfc80bf12a441a805e809f10141c387870cce112c02784191026572413682e1041a11541c48be888ab0e1c06593e3134a2fb221bd1051f9e14a4876434d9fae444c29490f884e33fdc12e90b283af30841888d4c82633a9c2209112814343047dd90c31ee200d40b5843f008603b48b7405d8aee00fc00285e10c1202846508d7929aa0aa402e81db03b216343918765212a573c725813105f64e1a050c0050bc202840d1d4d50ec60aa2050c03f000a18d414c83b1056a0ae415f83ad050a036c2f08d750aee18241b681a30096023cae78dbb0ae6121424a857b23221b5c377819b03b60a3c2d880a1028a23ec202803d070e12fc0eb41a38c120db414c83b1056a543c00286350ec60ae415f83ad050a036c08385e103ba07641ce83b3009a053c13881a30b0212ac27f81fb131602cc48287b5048e0094376824506990db60058dc51c1254ec763434d89ea001431a855d035e36bc1a68781089210dc1b681eb09e607b4a2083770fa64fbc7c1436da0ba3e8482a902912fe414a1a6c2db07823d84814823f06860b4c5f441a3809a1d8c083836d08aa1e1c055834d034602b42de4455820e115420c81a30de61252138c763020e182438e871f0ee61ddc2c584470992020c27d8485092a09c432d86f28f8b1f141888c110d52236460447c59a4a349c46c8d168f7b2f945f58bf117e647f45f3478d856a228c75696748cfb413c0d38f328c8b06947e8463b887e10cc87e4577807e00142f085ab0c2112e62bb929e896312c425c44f3834a3f32258c4b1096a3df221ec9d51daa05947c4436f89e60dbc884843d21d5171e37b84f88a73010c1bb43db834a069c77542f9834a069c76e4209911a1ef42cd804700863da2050c2af0142023c8cb82f904120f6a17cd5cf011e03ec17c94651b321cb42c544f3887e13ca0f7c1ef0c7614e22ddc2450486009403c80de87e316ec52442a9a436171a113d58b2085024e0b78e94807f00fc2e180050b4e0fc43b185190fee3adc3a486450c0e573c3c6803f0c8a0fc400285c30be21d8c28c87f72b02180c04b8985029e05442d385250c0e573c33e80b70172563c049884d004a01e4072848f02ce08f41138ee30552000451d904313f210fc3df467d87a2025caa28221283e276c054802e81271d2405b80b90126123c90f89e50b691916303803f07e200143b185ab0b86261428c85f10e9205440a794d52b023adc04b867d04420e5c4ed85b513ca033c322878d93f6077233ec3b10c8b53540fc45398a2640e2291c0ab1029144e0b4816d1f3d13ce21c844121e9018e031804900863dea031c7bd2b0e21ec03195c1096a3dea245c377024210ec8784469886a10ec87243b588324aba1b7c43b088643c2172c43f09e64964335422f84b2048206ac763258e02ac23440bf904642da01fc3f1007e119c00287630c0e16ac301937d1022170471c80bf0932035406d83ad07620abc1da82b910fa188419e9183041216f436b823127ea0f8c3c3858f0b161ce40a28405045e0b9490788f511e222cc3d896010f2e31a2117c6d7045e0b8e1c4832f093908be0658389045d035605f80050b8e38e44088471035e122ca34887d01aa02b41b7832505c5122e00285c7076e115e81e81a51f7902fe00285c71c724df423381f9147a0eb41d891830da60ed4142946d10fa0a3c19e80bf043642343e381d12da502fe162915b041100fe00283f1017e036c1d683b10c0e16ac2e086d3050a00fc24c848b015e0ae405682b508ae365c1d99487270e076c390832d232e1b5c37781450c8a101428982e503ae288424e45138766076c0a28389097f521c196849d2e2a032c9b08d1f1a4e348c47386690eba5aaa24ec75924e2483a22bc48b0b56181c3b1907903b207740268151029e0e74414946b0de60d3420c83e30b16196c1048924883319f45ea434d8f021ddc05588150b021f8a01fc00507e21d8c2e085c70c0e395401f81d785ca263c1a6403f800a170430383f10ec6171c01f83891ab100fe1f880050ec602fc2e085c70c0e39541d683b1050a1b4c30185ab0f021ddc055803f0a46399c03e814f19a64b1c95786d703ae0b941a6d20f11e21ec425f85cd0a250b960658c5283af02fc30183b1000a0eb41f886070b5617043bb803f050a0b9201fc3ad091e02ac1d886d30766521c0ed81d7232e00fca36958321190b960558781070e00143b186d30b56148c733807d029e0b14669858f258e082c28492af0dae51b41ee834d065e08bc90788f311f220bc4288345034a0f12117cd290832) (q (ReplayFast.packedGroup 6 0x241ee86ad0d3a128c01c86a50c3a187c3c096f92c0a1c5c04984db2a3a1e142d184310f7e222407082470fca54540968759045a235c17292472d9616bc50d805518fd0b966f48e0c845b384c721420580c208142d8860d00c208142d887c10c1e085e00583dd0d5a1a742538731251600247638d891b8a3b4475e80f30a5205ac23b8cbd0b9a1724172420580c2002c1ee86ad0d3a180c031c4a300c5018600583dd0d5a01842d985b9042e04fc0118205045a040c3058a30845b081403085b30b72085c09f80230f82187430f85ab2d3a08b43048a8a845b3b44aad86a50d5a573c05984e503b2005408384b10fde2d3210bc2050f9e183403042058bfe018205cc4ab0859029e94a81d30409018e00583dd0e624a2c2e140618f82002c1ee872b00c2181c3078eaf093e274cae78da91d7a3b1c6e28ed1038212d407693ef087214a40b5926c80c31cc43e0872500161cac03180611d5e1844aad858f045a1e145be8ec71bce10ec08a801680c3018c3e0860300c2032405385c12b9e366ca028430814f018406486670c06018c00487c10e4a1a9435687310c36187430f955b0b1e581400184db0f0a504c00a8b6f16da2d345b48b6b0d861e646ff857880c3180c03187c100160f7430e861f0f02550c05385250b82573c6cd8431085a109c2ae8985034601ecb818031114a0d0405c9295010a0a4c10484691c0e383ca908def00c2594c10b446982de3a0a104d54100160f74aa880390412381c7078e051b2a03b40904209aa82002c01c801104124e7c3e98ecb1d724d0c6d3443180121cc4392858b0006055400a878516de043e5a68b6723fa2d02053c60300160f743c0955100c6550c0be87310f821c9430e86210c3e556c3fc813f0b86163c08784710006532c94a80a7085a12ac0e9820503d60c7670381651b9d081600c800b07ba554401c95871d724f9c24541d3808e01146e940a78d4a1ab426d856328260c72031c7cf0e4a1c74540878d0e62002c1ee928b0f82186c31086030b8611c410287872aa2029c031826703a6383ca90956b1b5a544468e42678572099a0e9d7032ad2004423887250e3a1e3400587c10072187430f81d3212a366caa0842d0aba1fdc4d78ecb1d7212d46d341d3aad200440288471001600e435286ad0d5e1cac310861f015a351401781d30aba05443fb84ab2826550418089af077a3a5a0e9c1770861018e00583dd0e4a1a94356873119be162c0e984db002255a4001941300c5081638e87310f821c9400583dd2516170c238860315021e3426486a50d5a1cac30d861d0c3e1e04a7194f903de1f8c6a282b90ae611a4a029605040a12ac2ae87f71c0e381407c86788fef004433c81a51b8119e60058039135e0b940238e3688d31c94398858b0863000c0ac406588d210c47584063801600e403280631d710196005803900ca21fc3df85291b9619e46de47e38e66186c310948f1c051f16b7c83288f8317b43e045639d0637642b18e7c849709441258e108f831f042fd800b07ba1cac2f985f71d5e127c70487cf1d0e2f5c3fc94ee8f8317ec2f687bd9b7e38223bbc5e100e91db600281f48de71bc44b4424d84ae093200fc01f00d204fa36bca391e051ade9b6836a8cef0d6401e4469887e11a2336c1a71e3119ae1938554883f107c79c465b8e52289231bc5bd06e63c5c0d390268c3328a41608a2b239608aa2decfdf034e3bda2d8d4f71c1116461978dde8af718647ad4577a07a06c47ff42f985f241722b9c9f9034a282a2acc441087e27722abc0931d3639bc81c45439c0e069c6c34523a30a109a22dc55908b513266d881a51be512fe17984d283af008c98281d68953218c1d44485ab0227942f844558e02272c7cd904b209a03540b587ec887b10fc92d866a886f16a42c6442b850a4cd21edc519009e52ea16ac3db05a9106e64d85cd19050fae67d8df2812328fc215403f857e024401f83d7005d0d3637482dc85f3069c79c42e1812e1542154c039006e41c2147c51912ce1544b21858c8283050c0a08077240109c602793528493041c31b4245a9aa0aa2106c5190b21075e75b85570e360242096c25104ae092c832412990d610f206ad01d204a092480f405d85f23bf201fc2af057e1ada002c00500ba00fca9794d50bc22612055c4a92afa36043e0404f8e321c7c2c7403f809e017401f80050aba183430781e321a63f0c86a93e502d602ac444866a815706bc93587e5119e40040e28f75014303b425a93ee80bf3f541f59110809f01741d680050bc21d8c306804f0b1e1cd4a43871f0b1a07cc0f880a10846017c29193f50f0d017e02e83b10c1a00142f0804f0b1a0144050841712e208841238423000200fc0f881f30c6a115491584ab075a0a143b1858f0e6a0ea40e594870c1e15740d789f501561e04984836f00be04a406a827080bf0dbc21b834d291603e437b805f24ad02ae02e83b10c1a00142f0804f0b1a0144050841712e2088401f81f103e618d422a922b0846183c1d687630b1e1cd4a43871f080a15740d787870cce09b454780ab025203547fb90b31f520972094cc0d1822304c43b8c0a81ab0c446928cbf1a4e314433640aba91602ac06593e303ae30c43b68bec8157032c18893e31ac2319c3b68d4c814301741d683b1050a00142f087630c1a013c2c787350752) (ReplayFast.packedGroup 6 0x17544d1400b88ee03ccaf0887909f100260e2936c800f01947438061000e183c00387250e561c7400487870c0e3abc3fc800a8013001c004810900aa1ab4398872b0c36187430f826d00ca3abc249807f276a002caad952b106217ecb44800e8017002438e87250f1a0194049400980121cac00386071d5e002c1ee80070c0e127c02a80308013001c00583dd0d5e1cac34e80651d5e127c031817b0e2e274caad82c500aa1cac75780070e4a1cc42fd83af2df200440048ed10b1e07d472d8d970622097a031c06500c61e04399861b0c420dac49a82290572024e00385fb042d0196303800680c71e04003872b2a26181c757952f00160f7424f872b1d5e0154a7e800b0c362a8454d83e9152d001e003806180aa16ac2ff86090be6360c00740578eb62322018d5390023002c30d8ae315f20fa4562400f930e3b42003c007001e004406486030bf209a40324011801e001c39586031d5e1fe4743400f800e180c1b6400780220324399800700620d9c13486210c36523c357869d00aa538cb7c94f9001e018416387c50c3a1a14ae480930d4a1ab4398872b00ae3abc09c85ed105221848a684db2a8e034ca6489871d461e1452f4057aab6015a030c73306ce186c31080e080630044064800700aa544c01880110192003cb7c94e30e4a1cac38e883302465cb409e40579bf237640d8800b07ba37e4b9195e51af9006630994c88023001c7438007001e550c00c861d0c421e04a65929500160f74356869d094601542e18df92e463a3470b80610a4a0044487884680630b2400583dd0d5a1a74251861b2e46385c5618a97041e29b200cc00f2a8605f4003801900160f74357872b0d3a3abc24f8123069602a4aba40198f021abc003800f2a86002c01c869d0c3a1884a6580190586425438095411cfe3a347238e1700c21bdc4bd40198f0218743108007001e0064a6580990bda550c02a800b07ba186c30f8105006214942e081392a8a573c05980571b36021422c842d0aba0824053816f1c0a3834b9880631b29029e6cd800b0c363ae47108ecb1d9a369c3138063896a2b42030c4691bf100c63c0954300160f7439287310c3a187c00f955b0b8658ac018858f08e2116405c80a68033550c0be800b07ba1a9439886af0d3a37940a1810503ae170416180b6801f001c0058df91d0654ec6da4007801e018406487170126006403184930896019400583dd0d5a1a7425180550d4a1cc42f6914d09b6170c4c385251d82363473a8e2704a6001a031c00f00c2032438b801900c601963958eaf2ab604b2031c6af0d3a1c5c16294f900160f7435684a300aa1c9435287310e66187430f85ed076228d42e1813910c227342c7960509b61e144c38acd157e2bac2748ec080c30064030800e8063113c18e4019801e015439287310e3a1e3403280c929c65be438b8093024617b416f8205003200c411694c880331cc43568063001600e439286a50c3a187c00c858f03a658148d384db0fd6261c172412380160f74356872b1d5e5694518409381260c8c70340658e560d643fc8eaf091e3792031c00b087210ec75c400f8e62002c1ee928b0e4a1ab434e871d00ca1e3425180630192124c21785c3001d018e00583dd0e4a1c74032878d0f025544031800f80aa002c7638ebd1b8a003c6c4406380ca002c1ee86ad0d3a1c9438e878d00c501961b6873100160f7494586ad0d3a019425185c280cb17b4398800b07ba4a2c02a86af0e6604cc06487e3149a0ae40c981af1b2e0b7c46e83a9040a048c6cd824b280a01920c9c13301921f8c3338733149a1abc16f83a90e6629341d585ed0e62002c1ee928b00120154352861b0c3a0ef4b1a85c328264bec202848b27c6268457f88db160104ce02a800b07ba1c9430e86210f02554409989f10482398c0c98247075e099c74b8db90bca3a7a133c6a50d5a1abc39583b725aa58d4ae781d11a89091e0d783ab1b2e237484a824a8327002c01c83dd0d4a1abc12382ff2aca1c04aa08e971b72064c92a42478d4a1abc1dc83bd07565bf2099c00b07ba1e04aa8862104ce1cc494580550d5e1ccc30e83b1075a091c0d78d97299604cc46e824b0752048e02585c3015a0744091424b801600e438083eb2a8255a43bd4247875a1abc39983a900160f743c095510bda1cc4945800900aa1a94357861d0c42170c23894cb077a398c1809413048e12ac97d855d080a122c12580112ad219e475c8ecb036a1ffa245c61d15c22b7c9f144318872003a125c00b07ba5cda123c72b295e33aa030c6af0d3a05f4aa1835900c108b6047858b1b365012102c24b045904b600c800b0c3a187c7638e091c4639c46f3843b04a6151408a81b10fd638fc96c855d2c0a3aca070d0a92ab901861d893090589015602a860d00aa01842ff87bc80ab015430780e100c21ef2070c60300ab081403087c100161c94398872b00aa3abc308955b02f6163c001800903ea3b1c6c48ed11d7a379c07e843b0b5e11dc0df865d1b51015630382050f821cc439280550b1e00c42c580610d5e20e445280c9280a4b0c9b6409382e205bc6fa40558f82002c1ee80610d5a1a7425182050e4a1abc30e861f0e3a20e42e1852500aa1e1c0be954306b230fc1d882c504d6551c6cd842d0861015600580610a8610ec41c87330f82081400181550032))) (q (ReplayFast.packedGroup 6 0xb961728e1d0b3a106c63b94a9273a482465442e5832a32c20aac74902aa4b141728af3158a2c145328aeb0b964a243d988f711c22c1a172c74902aa4b14172821705c6354a10bc21719962ddc4b98d2e85cb1d240aa92c51aaa2e346b38cdb1a8208b636485cb03df4a248d9879882ab14f40aa8af3158a2c145328b070ba217b48fe91d515aa48e44708aff29522baa0aac1550bda0b920aac1550bda07bc116821705c7062c5c5422d96ee08b469742179c3a17242e88b6c83df35545c68d410b960c72030c77116d9017600385c30e92017429e806105fe35a40f785e10be2068c3b18985080a13440a282e30db6151c5638ab9272a0ccc23a88f5093a29ec44083871ed65a5c10b86672952330cb2c434b8b3a2aaa171c0070a7a068c3b184d11ad224cc5848ac9126e2aeca49848311ce237c4758a93116622048a5885123760d2c13986932b361bec56c8309295258fc58182310eba19320f7c53d0bda0b8c6b492cf16122b2457b81ef08c2261c09294c90fba527446e832315520e242c84323800e13446e3876114fa22f45814319a3f600c455e42ff8b86017429e80610e920014001813b0bc21d8c4c282ff028a0c6419186db0a8e0d9c0ca8ccd272a1d6419986bf28b63134479940d1092230c1398837184a0d2c1c2959b0b3208c47838cf686cf1d2429e876302760bfc2f88405193a4e542e688f511f232144598851295232a41a588ca864714f4001814506321d243b1800502760bfc2ae81af0646355c50c8a1d199e176c64f9493113e239c46f88eb1036452c428960923760d2c5e8818d032209f47b587a91a960f7c3e143238e9214f40018763000a04ec17f95cb032a524c475885111ce220445986bd0e9214f40018763000a04ec17f85f1080a31ec1a5959b0646321c3ae94a919510d2e00387630e92199c3c3838724ba0d4c1e186d50dee3a02191d59b190e52a4b388ca8863317c420287490ec6001409d82ff06321b6c1918205193a33343ac9395066611d44218c4d11e61274a068bcf10ea09cc41b8387184a0c341c2969719ee08c4225837486471b6c191915711ea23cc4788873116620dc8fb819518f20c349438759190a1c541bf94a9070e32a4782969686471edc9ca43198be210143a4876302760bfc18c8d57199e327ca4988e711be23ac40d88731166452c4289609061a46ec5e88cf90d263daca548d4b08fe354218cd5cb0be210143b187492926239c46f819510e622cc4498c7b061a4a1c643870d295232a436c864b0cce19a43c38ca706b6216a030c5c300ba17b403082e5a6da261212fcaf7032e2aea0e7d3e3170d018612f85ed0a7a018417281550bda04940e7406182aa04940e78061000e1d243c8812516e22dec5c7851129261af447388810632134439b8b35065a3d1218cc6bd0e521d843b393411712185c7948b351b8e0d8458e885b0cc5073e18c81cf0a8e092a0e7c18b1aae34cc667814703ca524c7f18fe111d211dc0e743198646062c102964d06310c8e0c58d33063b051c18cc1e51fd10bfe003879109a24992172c06104db2dec0ca8b3e80c31b6c2a3823880bb170c3a492c500ba000c94585ed04da01844c342e38db60b8a030c0070006147439387350e5a1d2403082e512662c245648aef126e2aec9ce848311ca2a4c41b921f0fba21640a289b90ebe3b9c9cd918f15510b9636d826711360b7a030c1af0e6a521c46e86df06220b8c4998b09159224dca4983ff11ce23ac27684ef110221441f283c3078e018412d877a85c7151c13342df95662aac1e68ab080bb170c3a492c500ba097e12f826d05930a2457785cb15ed0a262e885d715d109b60f786db22ae23c43d8949304cf2bd456383cd15d9097e5308a5914ce297c53485c9006107be5848ac915de2bdc97992890e7e1cec3d98aa915fa23a47b58193917229f2043c3190f7d017600385c32516097c2f680870e5a1d24962805d07c63a940038a05002a51dc51381930dee083c1358a2c80bb1e04945872d0e924b1402e87fb000e0054a3b83b90325017694587350e5a1d2496285251d6a1fec00381ef002a51dc50482d5144e356421f85a3111e0ef417a88d700ba27bc0239536810f001c28d872d0e924b14292895d16e22dec5a48961171e1afca49892311ce23ac5ab887110a2065459f88fd120e021c1b783e3070e3a941e183c502520c6c18c81a5034e1efcafa86f71fa5021ea4988e7110225845a4895d0cce1e041f281ef1656099c16a8a271ab210fc277808684cf1bc4ae78bd709ba1dbc180425f8b8617b436d8749258a151c11c820904971744b244247a232483a11ccb7916de0f345a3422d83ca175ca58422985c62a9a10bcb012dbe2bea107ca05002a551c4fe89ff140108260558e54840b524c46f91192d69075e52e8a67098e29a20e9c1b51db501960328ea283273a8c08981b10b7904ce8ee959a826304c40da8dfc826357dc828412d94aa295c53383fd14c9048ea498ac482131cf4a2c40e18db61b9c56a40c981962b9a055d5cf0156005205cc0cb16c902ae0ac95bf02b5002e21c800a815311042e340a789f602aa04ec6d305110266374809c810309bc04040939c7237aa03fc4e7026101960da811280c7146c734406182e2144a02ac6ef047100c68ea88bf0e061184386957b0b7d00463a485b4801f) (q (ReplayFast.packedGroup 6 0x1419b812d0262338c39e8759267e521c6014131a6fa2044690862f185d04b600287550dc204b4408895f19c504b6370875512be303cb678dc7177d04ae7618b5311be4df488c92071709049e33383872d2d048e07b958681c3004c2e0807d01c2081468b93c92715038670e807c818b1d2c19b84a8817703142e885d9017633d42638ce081774df42a380ba818b03149be8e1d040a33d468b80cf8dce38aa062ce1d040a02ee68b8d4d0eaa1992043c1e510cd01f600985c12e2a004c2e080cd02561af43cc818b0172032c002812b032a323ca4b8dc70d522f04a6c80ba80c3000c00985c100c25c5403e8d311aa62de43ab85d72d6a52644798bcf105e0fa468c93b705c901f600182e300061b6c0c58b6316de0c741b6850d0eae4c549938697102e20ac42493b71666371cb018b1a80c3000c03e80610a8e345c6978b772716209c47040618a8e062c030407d800602e40c580cc80e3001c3c8889528ea0ef2009c0130b85017635e86c91589004e038805d0a7601f41ee80870bda17c44c28405088a025c0a28013018a2b1c55c8b050db611d453d82291ebe4dac73b8b00818b0d2c36480e123f60314a54859d155903162ce8405156e32a402d88b927c650ec535866726d62a52009cb0912662b2449b8af715762c1c364846104be03142418a6911ce237c5498151029e21c48a5801309024a7456c809b14fa487c19082d104362162043c07100ba152c03e8087019e017403e854b00e2021c2ce8ab70db60b7a070c59d1565021e00383dd161224cc56489371576021c58394930906097c4738a9314d221c40098ad901b2487c3ee84dd0d6211b42228429012e56dc4dc8ee2810f2c2456486c915ee2bbc2e281ee80e3001c3c8805d0a9614ec2a6807d07ba048c2f680870be21d8c4c28445012e1344a3c8145029e067414880e100e252a4a4e8127115208a2038c4fd090a3b8c247881500e20f4c1da4127a95252744548127241d03865848ac915ee2c1c55486c908c250ec47388710026120456c809b2585021e07080cf01c2021c4c3949d0eb223740939482810f021ca4e88dd0dd2455c093c8f10f620312070d2cf15de2c245648af7160e1b2423080e1130e527446e83232cfe2aa2070c6c903dd021e0708ac115e62ba456780872d19038607081270d161af498a8aea824f47ec18c8ad48247001c02e854b0a761e442a6807d0bda048c2f88763130a025c2c084d128f24c34771833d2c32067427e88590cce18cc14887c905de0ef4098812c8247048c06780b7040a2bcc562833115d5048e05b8aef16122b2457b8a692512225c3d9883711d24e845548dc70325033e58286db04cd03169ce8122816f0b241448a6881572bb42358ad6810f46dc009407d8b8617b403e805d010e001c0018985029e0544002853b0ec613442f880970a9a1494055822126d608949148781090a033c1b28ee710b2487cb2840ab800e0014001876309a20ebc0b381f9109a0f7c11395cf016e03b44ca81dd010a22240d183b6810f017429d854d0a4a17b403e8087018a09b405585f1012e049c1d683b908ad049e2f884050ec64dac1128f5f0cce1e04242836b0e5e0cb425089b10356049c0e740ab815609b2062c3af03f221341ef822702ce02dc0768995010a222493580c7018a12d416683bb2195021e003805d0a9614ec2a685250bda01f41ee87910412371c04380ab0be21d8c4c28405012e4afcb3d9479065a0cf40bb96971dc6199c2428859136222a40d5812716663cb4ac941ab970a55fc59341278d7a524c47388b31102232c2cc8311164902ae055836d0a8e085a043cb8d169225744b08b8f16f62cd435e9493065e0e2447388eb1bbe21c44288127274a145c04d80f3035613b416a808707950826003805d0a76152c3c8854d0bda01f41ee820904961d8c4c284d12cf60ec403b8c64849702ac1b68baf2d0a085a104cb8d16922e3c58e8b7b142a524c04f91e32749068e93582cd018902ae0558b8b1c3a2dda055c205034502462f0800280fb017403e85ed07d602aa03ec5c3000e017404885ed0f2207940d785250a9a14ec2a582090aba17c43b18985012e1604a3c967b067a0674986807d05225a5c7718241090a149c319800110b20bbc3e483bd27521152104c1af041204a6125836e812302441ff85ed015706bc1dc81312b9e2662048c5c3000e1e4402e83ff0bda06bc2a58091015606bc1048217022735542e58d408123001c02e853b07fe17b42a585250f2206bca4988eb10a20244055c7630be2261495f947907a2025c19e930d005e3b8cb4b829109fa18cc42c82ef0f920ef40984091800e1e440f281af041202ac371811302b60cfc73c96110121044e16a843f03ca14d40fc81af025200540898ed725ce0e741de80f3008a158445a88d705ea09349cf43ff80ba0fae2a685c287d3062c9d38c9c87cb5294a4d43df83f2573c2bd437f959e1b9c90742898512297c2e48a6086eb16749cc436f9a86172c6ab436d96de17245bc436799d2175c5a7431d832a2cf2172cdc718c1068e5c786db047105560c5899a80bb001c2e1805d02aa0b945798ac5160a0c74583833115d61464ac08763034613442ce8ab6866317248ea88a6863b2c142f18ad523fa2c1a172c00702aa001400185e10a321d8c268833105ca355417fc59d1935) (ReplayFast.packedGroup 6 0x6ea1b7c90903ea05d41ed436586ca0e146128b29031623721b2d21d070a23741b28c1f185a1dc460b43658e761b0c1b7837f03160d921c2c00311b90d965918b2b163e1cec1b2437f983e308c6138c150e761b6c2ee436f984630dc8968c1886cf1c6c396855486cb1b6c3ab85c926510d7e1af8365032a2a421b2c35f243a0d94616889b18510d9639d947f032a2a4a1afd21d184a307c39d947f184d0d7627d846714462e621a6c5a503f50a0e1438282836706cc7d181c11e7906ce0da81b31e850d2e07684b3081d0556a318abb02aa327a198c5e900250c162e48b2c82270c140894319860a0c645b6432380060c765838aeb15c6525457943198bae17245bb43058ba2175c69742ef860a0bbc18285af0b9217445a642ff969e2d9c4778b748127148411d809285df16bc1b342e5a5920bec12642e3950e2bc216fc1991575004e301801285b3062c18e4007800e12fa124c007049100fe003803e85ab001c25c42d1800e1222162c0071d490aae0038e78854f001c42e42a1800e273a148c00729850a2600389fa84fb001c3da427b800e51ea136c0070555099e00389c284bf001c4f0424d800e25d2125c007135108de00382a68453001c1504153800e054a113c00709a5085e00387c88427001c29640c1800e0302107c0070da90826003967a83ff001ca3a41f9800e215a0f7c00706bd075e00384d0839f001c26241ab800e0d720d1c00705dd067600395b88327001c2c04191800e4e4a0c6c00728f1059e003947682bb001ca3e4157800e4e1a0a8c00709290516003916c825b001c8ce412b800e44fa093c00722ed048e003873681c30ecc2db91cd112a5bda05dc6bd2cb101f69b6848480c30f7428b40138026018403e8af50b822b7457b938b11be446405d8a6124222374408837e81774d3490388e1159e2bc49be8ae880fb018400985c101762c2457280e1157201f456b85cd255645243d1407d9612065c533881115221ba413d84ab00fa11c4582831102461724576932f16021d54095920682470c44374850d22ae23d44788825110247dc0ff85bf0d16454c79a881e81c317045728b090bda14340708e3115ad038658286db024617442e48a6715da204499780e111ba2c0447a83110eb204b2091cb050a1a049c9978b010eaa4c9c4618123028a2372091c00708ce1e440914145a47223d43aa86db02a1049e2558b050db611c45768757262a587c99386970d1623d44618825024e299c40888dd0622207c8a98f350699049e0038b0515da587c47988850eae4c9c46188f5024e1d84376920325f629ec202845326c615bc33388dd028a01541078ea2824f001c5768757264e230c23387911602049c5808aed2c3e23c48fb88f5104a1d5c99388c30db64c543458697062200ec8a987a52bda2bec333864920ae1d1c9ec412791ba048ea3a87c914f61b3c8f68afa8177004c03080bb024617042f6873d024e1e6c2e688db15a9049ea4a873d024e4cbc3cd85d102ae20444548e2a82af075c532412791b62baa091c5c1122e24540918aaf032e236452e8acb10222a142418ae2824717042f6812315b62b8c35e86db23f62b2c9978ae10eaa049c2e88a5d102223748e98311025704b447a41278f6e48e2091c7570a22172489693270e7e237c54d88b91b8e29c205dc0610026170406440ab870e0f2203ec5e30bc202aa038c195166d018605d807d00c2004c96785c100e2048c64e83e916f200140488d530db6049c90788f511e623c447c881b1166220441e88512c122f3c41b86db0d2a284c68c87630eb244bc6268333031a0644139868d04fa055c6a4874111a61424095850f0b1e191c0a2849d070a0e2c11b412b99ee353c09586690982232a0abc6d326d63dac112866709320b141848d848257353c68c8763025635243a0866902ba232c284933082570f647b592c70932556c72a41279aa62de464e937d1022353c1098c24824702ec009807100c201f40938cf70dce04ac5bc80050e96371c5e78d53241e4764091412b802601c405d806100fa049c67b934d11e620bc6a985c11a321d649db949918c2371c5e74127a6fa353c6a9812b16f20384002881111ea1d2c6e389eb024d04ae00387550f2252649038bcf11f251d442894eb184901c605d807d00c2004c2e080710256055c47891f7032a3234a668c8482af1e8c9ca8d068257062c9be85df025623d418e881111521d640ca8ca9195e2fdc0a8c311025904ae9be812b102222a4907412ba40e2e1a038c00700c21d8c05d807d002617040c5812b11ea23cc47888f9110220bc8fb885100e20544002874b09a214246e38e311a0e048c5dc415196c653345aa4071a6fa00044408071000a20443a58dc725d6049e9be88a90bbe22043ac8127025a35840918bda825b22cc41282350ca2055c16c4127986a2e64091c335024e114a038c4ab08e22d8c4ac8b8b170e1b6c9db8b3300e22c6c18b83350d82114c1e386fd071a0e2c33781228257062c0308763017601f400980e1000e04ac00284d10a124e547188d0682574e545c540e1a6fa481c9ca8d60817701f403080130b8202ec070812b025a151c17f41318b3a2ce2096c0bb025606542a3841b1676322c9be8811195222a4719412b8256151c5bb8d172716237c3ac911912be481c373813119e904ae2e685470256))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef447c88511b8e130a1ffc3ff1a31130e6278005071222d45ad437d96b60df4644818915b90df61ff874b0eb22d6c6e38bbd0986483ca2788f30e0e1c2441b888506fa34542628d0d16b2051c91a856f0c92105468b44c5898a0e1c3b185ab1a2e1e1c3338414898b0cd468b437d8dde4b749bd87610462075c1be9235070e34342b88ee289871b6c68b41458d561a8c080814488ff2994533847f11be44649ca8a68898317b430186070bfe0dfa23fc47f273a296223fc8b9256211fc5298a63226e4e2c52e447fa6c2295a026c04d02ad007600e847e86ff00741bf4331803a0cc2141c01d0505004e00e8012818b007406244bf803a19aa01fc01d007d106600e8418813b007404e44b9803a25c2254c01d1d69128600e8e28864300741904295803a0a5224fc01d13d9122e00e88fa88df00744c541b7803a06da1f9c01d08dd0ca600e8750864f00741f941df803a1d3a0c6c01d1235053600e854081df0074aca4083803a15d2036c01d122501ae00e88c080d300744374067803a2192028c01d10c5013600e883480970074193402f803a00ba00fc083003b012c028801d009a137400f84a901de01a4033806b00da0534001894512b6258cb70894c829b03bc2548955003e000a026c4a900d2019c035806d009a258c04880ee809b03bc04885c5003e00742548051009625544a486db0eae01344a2894d029a251c3ce83cd11ea250c44084df0ef248744a9893d0e22253a0a6c4a9003e25244a6949512b501362fa801f8952014402681df12aa007c0c6858c803f12a4034806b00ce01b40ef896301de169400f83290be617fc306814d1ae90ca600e848a83bf178424f418d8952256c35e806900ce01ac03685df12c625348fd8944803b0ca4254895b003a01a4035806700da258c36d894d2dc2251427d8943079a06344a4401d895203bc4aa80910952255400e860f03bd0ca6077818d00050076307801d095203bc1948941032a2532194c0ef0096013404881d8803b0ca4025804d03b212a400e893f09522554034806700d601b44ad873f11b6258a00ec04b009a0764254895501de019c00e806b1b8e457c49d832b062e180c1bd432981de019c00e806b097200141d98dc70652457c25085eb06f512e6254806900ce01ac03689630952255436d85c509ce5ad447a88f111021ec48e7893b1b8e24fca1d895a895312fc25c804b009a12a225cc4b9097f01a403386548973012c0268014896303048c744a98bda18f2253c6db1add128e35d93de831b18242fb818c894325944bc830b1321122e2ef8e3887cf12cc9fe40ef926201a4033804b009a03bc48081f5055a03bc1dc892907ce24e407789012d6a23c43d8943b1216019c03481f5009601340358dc712060cac18b8a4087cf03bc48089390ba2247a077c9391252012c026939511e223e43d888512876242c1f3890d292e03bc24581d903c60f1a1f3c92912724e5447887b12876242c41e88f511021b6c35e8067003a1e7c3dd83e7120646ec490891904e61b449b58225226e199c05994530b3103be4948939272a23c43d8943b121623e442888f51102209440d81af0db61af40288dc7292e240c24588dd11da4d5453f96870dfa48541c5838d0cce03bc2f98558893f0144026877c893351249a985530b161d3404b44958eba252a249c4b12da9122e18888dc89133fdc85a85612165121633383ea82f30c4411a88bb02f112068979291195511fe3a58541024511de211937a846b1d7418892b7046a22c434688c6832318ac0c8447588ee130a236c58d009e1464b2293188363400c0d89046836700549b681b281471b6c0518a7e88d71c6473d44699312296c57b85cf15b1116608c930c88af0d540914455800a2372227c5611359112e1a9820e886f31542eb8c6287af009c1eb8a30885b076c0ec907905e60bec0a8441b84de204a207c517236a4a221ffcb5b0372313a1f5c5ab2d2d03be02180ef00661dea1efc6f10dde392211ac6e5046a4722198c5ef0661063602692cc80fb169c3b1874907be0d940c6807d261a58621efc5a7009a0f7c303801287bf4db41b343dbabc610dc6cf415b831a056a1ecc30b0e1656c21e9c76303ad028e23a80a287971cecb1643bb8d7e566a165c0e901ee12f2051c6db0d8209e4318831701460f0c37e83c704a611040b682ca876b101441f436f998e33241b78cc483731cfc3cb875911ca237c4758837223221449cd88a7037245121c2c3890e7e564c1e18687267a212a1b7d39511e21ec41b7943b18790dbe1c28b410eb20dbc6398abf2932371c5d6436f870a0dbc5a0438580062afa1bfc0130c210dbe0c48abe86cb1d8c3a4851902450a7e475885111ce206c14f870f07850d7e25786ea86bb1cfc9dc913286330c640898b8c83770d7c2e084fb06ca4df428c85df0b4a07ec0f1837f06ba23740dd8103212a0dbcb5b8005130a16240eb8bf517f232a418b8704837717041b285df0b4a07ec1c284fb08ce44e4a2387ab01fa07d40dd8984870b05ec0ba827086bb48741bf896b06ca2e5c9be8b950cd2177c2e080a707ba0e143e1835c870b48741bf896b06ca2e5c9be8b950cd217042d281fb0bbe13ec081909506de2e6cb5b840527c50dfe1b284fb0bbe38e42e085a503f61eb42338a23015e02b446e836f000a15044c2820f0d4e) (q (ReplayFast.packedGroup 6 0x26447891f70f6245a4a668af48147008404c8ae523fa2b7203ec0a301321b7435f8b0915ce1cf4ad791690266121c57e88e70cce29f4438868f13a1008626081530b661d2404c845d0dba028c0f4807d035e083c98c855115de2bdc4c3850925123b3c010420f96120f741078aef15ee261c207420f8b6611c43b186350be211b472489e5012e27c477196d71d1252f203ec1e902a62c240518471041e085c3b1807d2435085e1ee847f15de2bdc28b91b52cc5083e2d9847f02a62c243a4931915de08b457b41e98b8a054c04c845d0dba028c2fb81e915de083c0d78af72512144475d8021913221cc44080210979083e0a981e90bcd08360eb83b883d3178423f84d315ed054e2d987490132028c0f48763041e130431a820d0bc24e5447a815326da066a107c5c5098208360f485f108e2028c04c845d0d7e08348fe85b30e924c6423689e5012e4dac061420d841a173457a420d8ec616cc3a486dd22ae23d443988810976596420286670be20834b4b83310bc2116431a41538ec616cc3a4845d0dba1afc4398881062a12ecb2c86a7080a199c2f8820d2d2e17840a941e98132028c4c3820f15da479454388f5160222043b083150dde07a2107c09923fa028c107876105c62ba2107d1fd15d247f48f28a8711ea2bc444080bb0cce1b7422e88730976101499081e9ad362372099c6bf026645a20d6cae7001e29c20cdd3191c920832084c5fd09a1030e53a800f15ed026656b80990b562b6406180a308e2003c9ca80b114de23d44788a9911021ec43a580bb22d2199c565936b0a3217c426082e081332b6436d80991599030e2e28acf00622b62051c4e915b232b435f968481330f34567400f801e23c49ca400f899a028c0078aec80b31dac0f7400f80b2003c20a86db0186237420991cf15ea1b6c3ab948311ea209447680ed103606b42208099049e011c28885c90eae520c4798885284a15b43bd40c381860a2c007847f07660a4c1d240c3a72a23c441e929d1571003e007805980b22122007c0a3001e138c576400f8eae003c08480c2801f50cc553874b0db65a84478883d253a2ae420a8667062e0f0c1c3800f15f619a458087610f0e075c2cb85090fb5003e36d96a111e622142eb87570336142c08481470ade10149bd86db2d4223c441e929d11e6221447a88250eae2ae4580800f26d22b5c46e8af526062b1c0f3c6cf042d066e36d96a111e6221441b84150d820c5c3ab85d7094e110433380c3125e24ac572814725ee2b1c2778af50f5e14441bc87bf04b6093c1c140c38db65a8447a881b082a1b0418b87570bae129c2209459078e0f0c23d87070e12079c0f4825b2d4223cc41b87570fb6592c3df40a3862e105433380c3014619a490388f910a21b6c47a8881239e139c0cd8ad715f61d1c1f583870792078c2ef837c8337028c90388f910a2105433386c1062e1e4c1e18739070e0faa051c0c3082a199c18b86db014608ec2ef819b078e0f0c0f1838706fa0fac2738739090d066e36d884b10921ec488c91c32601028e0cd80c301462ab20cdc4150cce030c36d879f0475028e06184150cce028c3c8875928662a6419b820f159611a456793250475028e06184150cce1b0418b82930db606bc9ca88f511f2206c412888110a20c2c200938d1222028c556819b11ba09d416e8acf07b208ea200c421061717849ca88f910a223d4440881b11665ab405184150cd21b6c8e784e7104a030ca19936911ba0c2c556949715310c2e06c921f2be613743d586b1080a580411885b7156a2a54185862b041d08ee56b938d1601030e11d88dd018611fc14983250db61e2c2f0840111ea4e52200c2750d820c5c412888105ba473c25784b51cbe1baa061d34d235e030a11dc23b08fe1b042ec84150cce1b6c3ac943308020fac39c874b26522a9a1d0c337041d08ee11d8763082a199c36d920f11e220f494e80bd0b5610043c3423b87660a4c20a866704760ec41d084010b56586211dc4150cce08ea210c4150cce50cc551823b8e9610041f5419b8766066c1458765264258cc210823b005e034c06294870ad61c8488b930907d513b608a898289bf137c57744e59b8e137e576859d15610b9e17392ae89a7146431a8763160e0494584819715761e440eb836515520cb41c4873f277250ea236c51908da535424c44d18c0a004a264caf701962b9c002818b16c9119e2ef85ab2951056e0ad935926da512221bc51d067e048a10bc467042d0c161828437165d0c162e88304898b00145794191952a2ac40c88aae855f2fdc5fc854717e905461578150898716cc9e8406d815a01b20d9cd731aea04940d943ff8de224b2010c6bf237220b4010853086fb16ac1bf437983ce490c1e4430b880a578c1bc88ca853f1a0c1119426852f346c14b8c890fea346468b86bd052e322423c8c090db658b4a1d92b10e061c246278d130f3e2ef4b07936b0442230c56e837d0cce1a0400180912cb212e42d584e706fd0a5e56e83ff066e0a5c2618c091a3213145de830b04ea1b2c68d96cf053e4e5a262cdc707ff346c3ac84c31812313c0028b5b03ca0e2472b429795ba346c14b800507fd0a5e68d84c318120eac68c82971779130e68d8add09862d6c002919b1a2e00141d58bbd0e96000c19a8415090b0e1c24244c395ba345c3ac9499272a) (ReplayFast.packedGroup 6 0x95c21d817108ea1efc2948eec815b1a6c736405f800a0992020c607050a0e9c39a8729067e4d2c101810303ea060c2c79579091a1e440b387211b8e04aca349219008208aca0d911d0da6009c201860f07e2109402f4041850a0e9c39082030f22371c394812b020607d40c192190e6a0cfc9a5858f2af24f3ca3486d10586183c3688167015a02cc13e802704020fec02083bd093e017e24982ef00be086a056c0ad064d080e101828513be1e4414985ab0b6616e42e187750ed2183413d87832002411493f86d68407080c160828528d2371c1d3861904d2586210dcc4119c633940588ce684070b04a53828504060e9a094c12906da2e3a0fcc04513e502de6988d330eb234cc18c80b728b234cc5b3818919221cfc1828dc7293207da035c21b00d507de0fb81f90ba2175c5e141f997a2172c5e441f7963a2c542e48b1283ab0d4c0fc41d194fa074497b8667243a425c5378a77100e4bf453941d194f625ac39d88db14f1073e3348d8483570d941aa8634813302640cd41a987f2135c10e8553231a04ec245417f801e29d209cc74b1e3e1b4c3a5933302fe0a1c1418139097d05fe369933305860b1c10f80ad015e012c1944163954e2aa454f814515325b845524149884616ac3e3414589822a9c0a48145152a2a9455486db153e1cf439d8a9b1542487454b8031079a171454e8161813226120a4caa511b62aa20a2c145152e2a9454f8aa9154e1af423c819711ba204423f4145954e2a9435f9685155104fe5638021160904863ac95a682031d8c1ed40fb800e35b2054c71f0355020607c80a880f301e404040718e5a01c207ac6b3028903ce3c884368183173423e408f800e3672042c36708b501c638f826680cf001c0338d8b1d123724705879101b6491406040678bf6183c6d58ed303821ac4353879109c23afc25a8071169d001e003808500ce3a640b34067800e019c84a80f3000a0b7404282b50cee267a033c085000e425400288950eee001c079808503b6000c6d9906f212a023c07d82b5214a401474c80050e960d040d7829303e203d4080855d1d3206ac0338fc703ee233ca0b855a82031d8c09140f58e521cd40a685950b1e182c1e883d681e7021486440dfa6660ba4a224085800e425404280051b8e0edc00395cf010a072c84a80050da60bac17980df058635e41ad8ad32089037e00380850396573c0ea81d101be03642168d8f05d60bd40029095052636cc07a80f31fce3fdc0d28f9107820d647fe40f3800a0d04079903320a64164811843901f21f5c0b1815f20760d647d040f3800a0d046d1816101e641ac8588ded215503ce0d28005068203cc89a8fab06b20f0483640f390021f9407940f5a0ce41ec7f89029210a421c12880f5008a05841b187eb01e7000c2ae860081bf001c04281cb212a00147448dc91c160ad4060c3591ce63972042d16b02cd00261f482d8800f06a40798ca11b16001c1ac9305023a046c148400781e6370c00481a9000e05fc00186a1010a03cc00481a9194200141aa874b03aa1a6c6c580c10c220b5426d40c18012074404284cb1075021607981a9194200141b08315001207441858163022a01140d78084800f03cc6e18ca1001206a400381cf035e00140e8836106160c54022811502c602160908101000615740a4813f01be02141b9834b1bc60dec7208253006e1f9c3f59267234e10bc2838471054a0302090c0f30012074418581a9194207546c5861100060a843b2813f0b7604820e7c0f31b8600240d4817fa6da0c2c1de813f85ea04861b9834a81830f047854007801203cc6c58dc3024232840d480c1000d04860798ca1001206a400281d106c20c2c18a816304a603cc0d48ca1000a0d8418a8037001207441858115008a0d543a581d5035e44e46c580030aba05243f587e5039e3bc4308817f05aa169409f802b28de39448d3945f0241073e0e7839f27f5001e0e68611000e0efc11341cd899e09340a281ce81e700240d480fd02f60b5a004c00905ba06a4864800929aa0d54aad8d8b0705030632d87690181002600490c901e619f2090c0f71e1503ce0d480fd02f618340fa81cd000a1d2c1b0835506b2000c07987230e5a163a079c17b01fa07d40e6860d0b1a157430781ab02461d9414780d927ea599c80290bd21be43748718bd3008a058c11b8f33138e00cc0798120851f05ec0d581230eca16341479467005600a4a85842680eb04542ae8016801306a41ab867d01fa0f2491f8009200204541d291750c1e18340d7807521aa15743c08ea7002d0e961d2867c879306a433e835706b20e9616e9083200a0dcc85e438386ca53221abc1a929aa0d5c1d2817d07050e960d4813d0352046c08e83571b16535414883838c6e370a1abc35703510de64c0819503122c521abc17b01fa1db21a5c66d20510c5681181a71e250c2e77c81a71fcd06ae393851903550b6616c8b7883530a640d481cb1cc106a614c81a905c717ec4c641a9853203f416e81a905c6183c5c941a99f2206a477c42e3853207d40c1820f083d0b862fd829885bb03f40e2970c84cb123c0fa424f81da55da11dc4330695085e0df84ec841f06fc22741e98b564d62016c4710059054ea1a83568267146424c40a384ca0caa04cc7630a3218d40eb94d480fb1b6c36e8d0a8043008403e93950146))) (q (ReplayFast.packedGroup 6 0x183403f80a1841e3e1a040c7d3083603b425a824f222a0b34a2590b505a609648458261048614ac4ed86470552542202cc1af09d2085c7c391150102005c85a87d328960b34127401b9ea212d480b4017911a06bc08a8165042e005c2d18f871da642d42ae8525011612bc001930900b20324b48834100363f5203ac0ed035e4fbc32e87d30fa21f64402888d0fe621a427b8781014201d480040a1835e04540b28217002e168c88a855d0aca149437a8003019247cc0cf40758f02406437b8ff71bc609ac1588ff1072e0cac03a8fec80ff019c0d791111f06028425a80ed0fa61f64402886909ee43543c091130dee42cc6f1826b056242241cb832b20e601d61a0840880cf18ec20d807e807f05242d59205271a053c1bf826308dd00de01b80230bee17ec2f985df066217842e280071ec2416482e843f007e3f9c2c2905509662d3c1338b54807f00dc2fd83310bee41642f9905d087e008c03a40378bc20cc400380230bee17ec2f985df0b8a157401b803f00ce16149b6820d09e618ec0d28f4109662d3c5aa82110cb9019e2ae85e1066217cc2fd85f7004600dc01f8067000e03a44d682f921aa069411d8fd10b0615f43fc813d2186050415a84ea81d340040d381a51df23e443fc8ffd07823fdc08282b5222e0f8201fc007220a3dfc778899d21a605bc074936d0ff2404486086250fd61f54abb82cd0782373485840378bc20cc403380230bee17ec2f985df0aba149428c820d006e40448828ef1133a434c12e8ea7087610d487690fb0a9e39242c18123025a194c09e83ad07620cf401f40379d26146429280070aba086c2c18525034a069c07b8007006e3e0c17c90151fa24354312813d0fd61f54abb83b1056a437c8598289061e153c08690f2806f03dc0fc843f0b3609744448ef91ea240047c8926b027a55dc1d882b9056a3fb47fb8037061e1fb210dc63b047605bc10d423b9f0640541f390fc8437166c12e888f1ea208ec806420d800e15742c2936d09e6267421981a51fa23d040b7859b0476223a011c1e50b8a178419885df0bf617dc10d941300ce08342908023005618f40e490590b0e16140c5801d20aa12cc6228e1f19f1086e10685fb0662171410d811904d1083619880070bee17ec2ef83310bc209cc31e81c90afe161c2c2936d133a35e44cf930d041a0ec415c81e520aa0d0c0c584b3188909ce2fd83310bc2171410d936d0c7907267b0863d26da0722134c0070c79099e07684b307de19745ab87d9006213c2132c5190ec60992049c467240a108c2ef809284cb00042d696bc84a7447c3c3413196f204c45bd41c5838a5adc202842327c632a20e2c1e3038a03640a482af19520c4438242498b52105cb4081c50b1901ee03d842882ef05dc104424791023bfcad4423da27a1e82085c10b14d907360e682e4842b0ee44cf41cf847a2bba063d409049102363aa81ce80770b342608049042a0a4c192803b062e1b0436d93950eb223d46c28881001e473ca4c867104ea1b6c3c588250e265acc076808d018e1f4c3ec885310d21194238845f08e6104485780972155085613a86150d821b6c3c58215103e2314461912522324a5cb5a84b72d65085613a86150d821b6c3c5821511ea5ad425684b5224a2084476421584ea209436384af2d65012636d800f048e104c22991cf08820c5c3609433272a0cd447a88f9071a0e2c40d88b310a211ec151829d078e09dc0f682151016200c4488dd70f72364c0249600848f0c5c12986db078e091c42442538136094c00784c11505094e12982930761094e3a58547062e1b0419a8759070e3614007866729320fac5c08003001d09360cb847e84831734253423d801e29ca11bcac9001e29b2115cf0b2a5a3c9a113c3170db623d447c888110a2473c22983c70786110407b825b2c3902de0d785d70ba202da0ddc8110375087e24887de843b16ac2f08fae84370b844c64203866e1ada100c1bf03823d420e8c0071ec1060e81d81b5218905a6b3b90c480431d8c2d58ac70042177c9ca88f51166003c53d88f10eb20ccc0b4858b0be2142428f8ae51cd61a540b188d126761d0457d41698ec616ac56380210bbe35a4202841708462c0424a8b5d2c024f8c46e82730462199c33480d90de20c0457d832126d627443a3814f048a4d4c0804143887e1f3209ec74b08ad04ae3a5834f0245046e3b487830961042e0e88a7081f72b040108af281cf177c21185ab262e13742c6947106fd02ce0af80b281cb09ac34c40db88de063405fcb0700422b22059c045006a3852047d36d26a5017e0c0805e80873ce42b08f3a8053181c0c18f390c1e3cdc0ba8ef9041e17ec79d4001800a07d408580fd01ca55e4246805f2a56183402194d5027a050c08d811d233200ac01485250166036c16883650ec256dc000824113ae28cc1de808f0de60bbc30382ab138a43148888ea702e21efa059c029000a4d041dc80bf047a46b412083030ec21acc0914043800a55e424680ef0086181c171408f87620ffc2f340438c0e183400281f502160394abc848d01de017ca9595570086023c18c4043aaae17143b1863524e6010c846890507a21b3c77190ad084d023e0ac82ef095603ec5c9849b083e023c21f82570622039c10b8ef8811f05c40b48fd08087282407d8b930936023c95d841f0086) (q (ReplayFast.packedGroup 6 0x16641e3838d071603ee33882cb0ef502fe0258b09160a003c53d939511ea014c35d86150cae237414086d3110222ac33395c5061202fc071c163075a1d0c9c782c2817f012c5828b09272a23d444086bb0db6199c37c84e72b8a0c243b3800f14f616cc2608139017b16cc0258b09160a1b6c02984c1189a1a5c57a93a70b9a11fcb4884df0bc206ac28c858f017a0df2025c0e3009612ac07d80c901b602fc04e810d15f903ee02980fb12de058a07dc04b0956038c029854702821eec57c9137158a47f407d41418a8e014c571873d28fd012e029859d009504ee408824c8097012c3af875d09be2b64581963d0191012e56c80530666038c499813b1606012c57e873b0ea6142423384df2cd6010209dcad900a6038c49b8b070906524c36c88dd11ce0a04459804b15fa19a48f58e0104620c24b1f81548097032404b80db0e6a012c3c08f6b044a14fc1b540e381c6014c45c88df22964a72071ca7d0a8e29e2029cab900a62adc5598aad2dc22aea05ec1c71d39014e0a181e315762ae40a084df156e014c55994950b9200c455780cd284a06ea029cabb0282137c23f85d7028655e455c8ab7001e29ac2fd84c100a604ec05e8ab3292a00c455780cd00c61b4c85684d901c656dc1258167077206f20a1c05315762ae40a084df02760dfc2e285e3156e2acc23f96a3292a00c44788aaf019a1ec490e92b11569014e0a084df15762ae42d9805282832aec09d809319521d5455c8ab70bbe16ac1bf87630aba02f405881631566050423f85d1287e13040188aaf0322038c06641418bbe1d8c2d581f3049212843c38667038904ee55d80bd1572139c28084ff156e04ec26f85ab0ec602c49ca816311ea128444087870cce02ea09dcabb156e1b6c27d8aab079a2aca099c33b067205341e88294822b16cc0d4410d960e039c076c04b012d039e0648667012e142428c8aef01da29f46e380e681db2c24361873b09820c5c98094b50f86239c349881b1102091c151950d0dfd039e584873b05bd036e04b804b0192146457785090b662c1c58483e3070e036c57e873b03322aeca4f8dc714f9036e04b804b019216cc1f18387160e2c249b58a7d062e4a84a49404b81922bdc28c8aef0a3a16cc5838b090982058c39f943b11ce23ac438885100960f8c1c393050aa60f7406d8afd25ee2b2428b92f309ce17141bf81e30789036e584943b11ca146457785090f121fc2025cb07161250ec472851915de14243c4804b0fe22bf2025cb090cce0ff446e943b11ce2204459873f0a322bbc39a872d0d7a19ec58186d911de5b0437d970715b229f418482310de207f4368825f0095025e5848b07019216cc2608549024a025c0b1873f28762394417807e812f130406487490b6615441ee80db0726039c04b878681b7032426085b30a9204ec3a4855107ba2c2406d80ed0cce1d9c22881d715761f0c57e83f9017e2bdc0cb847f0972178c1bf40ed819213042d985490276036c3a48551160e2c2404b8787070e07541ad96d70d3e3a3c74086410dee5c2457e4097819216cc26087490aa20f742a48b09160e1d8c3b094c9160648cc04b8f4715f9025e57780c90b662c2426083f9017e2b2457b822d08fe178c04b40e79612199c34187c315f9024e04980e6819b31ec63c854718ed02865d391fb174901fe197960c80832bdc02080a1000a03b4086807f012203342608bd106fe1d2c9a9813b26321d8c2f89241022a27c49b5818d2a0504561ee8d570cce464c3e18d4b013a0a7c23789e481d703ac0e8410d80060282076c0a101d316ac00140a196f60104074801301da00dc06680a102664db45be40a1819a4bf46a58d5501421d2498d8d57256223ac42887c30cce1e1c1c388b481db0104074801316f6079406687491c1634cc5bd815b028e3f9a074c5b30199038e34f86b106ce242417e84a4812f025c80a855f202d025e04b91110ad243f204bc55f26a1022e2fd848880833554066808b00062dec69993c5028e01045e8952d062e13047fb40419aae2decb638c63278a078c04b8ccf013a352c95888eb10a206241e38c9f0bf60c241d5804081431d246ab87270ec235447a48550812f34cc5bd814703c6355c9ce88eb10a206241e38c9f06120eac02085ef2001022e04580cd0a321d8c0eb8155019a1464045876303ae327c01b898502ea0b746aa85f10e9616940f1807f03e6071c5e884c1090201d42a88c2706520c7c1ef9388811700dc13280cc80ff2bdc002800300fe237c8a580cd253a327c040c791074101fe0018d5727560a5c6aa83cb273a352c97e8cce80bf0d6402f40758b661d242f093190be2276c110809680e70a2c071406783a606c202cc00f14f5010e78a86491e41007e078927a8037437c86d80178a523f1a005c00b03e60604303860d0c1e441400b842f1d4e09bc00f40178c1a183c3039105038e40442fd82172215002e0e581c703e606042fd86070c1a019c03f800b00ea02847a8400b8c1a181c2fd818103e6072c03f8067038e183c249841b003603a425a911500161bdc02c801710f5002e303818103e617ec30781cb0926106c07484b5222a03b4045860d00fe071c00d8165022a12ac03381f9035e02043f480730aba000c44390f70072002c0a1804304aa096483a82b3216903a630385fb038e072c00d818103e6) (ReplayFast.packedGroup 6 0x16746aa4023802e0a5c01f92b10f2a351c36480571995005e01f80450eb2008c00b81af0e7a0c649c0868712bd011601180170a4a00fc6aa818b0639008e065803f002e38ec39e879711be44649a6920715e633d46a6802301260424307806c802f149401f8017008a02ec065404596da00f601f8b8d0ee22dda00bc03f0a4a0c8c01f873d002e2c1c3cb8af311be236488c8ad5240e484457f83f311b9005e2f08525000a130400b801b007a4924aad8dc8807b0014065803f271623ac42880170036237c88c92070982239442f874b0b561d8c2f0855d0e7a149401e812503de556c1f5877d043a155c28495d30a5e14cc21d85a1111e01a41c58759008a0a6c8d3837103da3f9a022c047008a28dc32c8ff080d342e47fe903b07860d8402281ed1392469a01ec5e1000a032c01f938b11d6214400b801b06fa139c26088e710e216ac2ae803d070e1e041c98395078a0f0c0c6846f03da07ac03486c92bce112414c8645013608bcafa8a10807b00143a583eb007a053c0c3403d8bc20df42d5852501060a6416d950f02a60f0411f401b8e9616ac2f081f103e6071c005877d043a49249f083eb102602a449a4017800a00fc9c588eb10a213043a585ab0ec6157439e852521923a6486f801b03c6183c0ae83c7078a43747e3801704ae05c407c843f006a10f41bb86c904fe284200dce990e9616ac3b185e106fa006c1f5803d0106053c0ed401b8a4a0e4c1ca87f902560634226801a80d300fc66588d9196d015e90e92fd00ae0e8ca694057813a4bdc84b92fd0cce015c5e68bd9176e0f945e2405780d24bdc84b92fd0cce015c62c8c5f18ce0f946234057807e1b2c01f873f212e4bf497b866701c222bc47880571a8248e469d4057807e050c68480571a05050e47791e51ac5038639f933c80d3170408a403f9aa6050c0aa8caf00d2051c260803f0bc20ecc87040699aa601a40708cae80d305340a481470ec62c14002874b066e01a20a4c147029a1784260803f160a00141d58148829b354c0a1c143171500fe6a9803f1a0e17346b3403f9aa6359c2e88b8b029a00fc65781559aa603860ca8b04807f359c3ac8d530ba22e2c6e38bdf007e078c0f983f701c230d201fcd531ace17445c581471b8e2f7c58285ab098217141be81fb007e140466c8d6101c23d3461a4149864a4bac85a4147828e05245c5414d800a2c120a4c0031609051e6a9814383162c120a0c031163504ee1e68b78821f016c5c792d316de04e48f288f123ee2de4288927480b704ec09c810f00b6050c8f2814111e1050e9588b68821f050c84b810e828704ec09c81430d7a47ec5b341438276043c09c91e511ea23c445991f702864bdc333949b05fd050e09d813923ca23c43d88141a3ee4ac4a4d8b7282772dc4087813902762e0c84b813916e2179c177874d0b822e2415d840d220504ee39d86bd079e2dea087c1390276043c5bd8ee5293504ee08785250272479447891f729362d0c8f288f10f6223d4440887310e2174c35e84e9150e0c3441683bb080e102c12c849725620fb44068674821f043c5b8413996ae2d4c2a38b54819f0d9405dc0bb019e04e446c8b4a827302ec067873d11b2236c5a940cf852e033c5a740bb817604e490388f10f623b0a05dd38d26fa024c33384e71d86239c455888108ee02ec5b08b7f0d8a2d1209ccb5f0eb21cf4a2c8b84821b17840ed410b9d420af2062c0c5031d01e603c8a72811f000c3b88a72806304ec09c8a7d0282023c08685d10f3604e408585d1006208b45e24141821a17443cd813914e104ee53a8139821a04e409d818b052e131c5e6413bae3a04e6086808f03ee04e40c58040827308140c58bcc811f023c28c876303ae04e2047c1390ec61d2407985190b4a130498c8635011e0f747d785df03364c141f58ee30cce37c209cc3790095046e1d781d70761043658e8b150ee22c4c46c8b0f0eb2046c58b86e1240e21dc4af88f112d62c443d892fd0219046e3ac8477163225ac39d9458821b4e7458640fb800a0082071c11b06fd02fe8a88306817b000c01040af8402394a042c0851ec2070482f4085836a38d2036c007035e06cc0e081c8805f1b4c999806d005d01e62928a7902161b6c1e68a7480c72bec33392f715c9008602580530f1e13045848b0500c62b1c03c84df15ea1184010824c80f3012c5848ac712fa2bd2031c04b16122c140078a7b00a64e54478883d00c6027403c88dd15ca47dc57a813b299a2b5a03cc74711aa058c7af936b16021d9c3bf817880c7012c5848b05272a23c40298afb00c62b943a0861515ea0ccc3ac94ce80c7012c5848b05272a23d4440800f14f6014c26080bd15ae2bd4031831103760932031d22b07ea1b4c89c80af0b66018c3a486bb0b3202343338b010ec21bb49be865f0cc21e1c40a807902fa228404240bd80962c1435d86151612003c53d86d3272a23e442888f1107a23d4440887311561b6c029892f1256195c46e80bf017a058c1cd869715ea4e9c2e680e30b2616641e3838f072203ea071c2810d76012c184814101c502f6029804b09822c24582800f14f616cc9ca88f50d76185432b88dd017e23e4428888110e61b6c497892b189a1a5c57a93a70b9a0434184813902821be427380bd2d221d8c26f41418cd21bdc58083b50975043635d86db0b26)))) (q (q (ReplayFast.packedGroup 6 0x128c119831b119610cc2b3889d02be0d2201ccb8f0eb2474c47a888100562e0400487910e960cdc01d803900861d845c391ed1b8e0502021c365021e12ac5b7847f171e474c47c885111e6221447a88810db625644ab81230a122de409483cd168e07fc58d831708a6473c2b6823d0ce619c409a4039971e1d648e988f5110222ac0158b810d7600245b1803900de2e1c021866708a601b2037c6bb23da19a4036c1410c5a1b141059161168d010e01d8009066e1d2c5c7802b0f221d8437792af1b8e2c6c7228335070e0dac3c3812d0c7100ee0158009171e0ef4594889500762c6a01cc009066e2e3c3ac802b17021aec18480471b0a2e1c3338039112a0c9414583a880730ef417682e68057005c0368b1b171e1b6c3ac91d311ea22048e784e7062e1b046c28667116620940378b870a2a2ca4015823122ba1944a139429080a1a6c3508b472d1e04e431484db2d7e0bd419890a480572e3c3ac801723a623d40368b1b11020c5c3608d850cce23c48fb802b02725a3c5a392f716c653345bc402b80562e3c3ac801723a623d4412806d163601bc5c3851516521b6c44091cf09ce0c5c3608d85001200e437981e716360c5c5c7895912ae2d1c9df8043013e089a01cc06d002e2c6c5c7943316661d6436d91d311ea22048e784e7104a01bc5c3851516520024015803909ba2de40388779168d01c65c780170db6177c1e68b6e80730cdc46b402b971e1d6400b91d311ea01b458d806f062e1b046c286db1102199ca198b330e9601c401c8027005610740ef823880732e3c3ac801723a623d4412806d163601bc5c3851516522204a198b330e960c5c3608d850cce01c437886db239e139c00483370f2200e40eb876324664f6431f807b168e02b49df84c1101d00e65c78759002e474c47a882500da2c6c0378b870a2a2ca4440943316661d2c18b86c11b0a199c03886f100120a2c36d91cf09ce0cdc3c887270072020c03d844526460d940a5407b8e9618fc32186a1298e088c270832b024e01ea041c6f109820c040d180d709aa034436780b5168e203c01f932280e304e4724968f2bb62d1a037c01700da2c6c5c786db0eb2474c47a8881239e0c5c3608d850cce20943c5806f134e3cac1de8b29064a04e44768e4d06bd01be3238b8f0eb2005c8e988f910a223cc41b806d16360c5c311823123b62c6c5c786db0eb2474c47a8881239e23e442883170d8236144ac8957001e0cd41e3838b03da2152036c017171e1d648e988f910a223cc41780091b8e2ccc19783890db6127403686d12b260f1426083090636078ca0d820b068e0d143a28125022235e48d0406d8012371c5998791171e11fc036839d077a01bc4178837276e5b445b18231134e0d945c38b6f0dc2027409d8b4680df01bc5c7406d8012371c5998b8f0eb201b494d883700df23cc9ca801680db00246e38b33171e01b418495930db6005a036c2310012371c5998b8f00da2ca437495930622005a036c00908fe2e3c03786f1027203045bc40098012008202ec3d12b6e094a02bc06d00ae11546e3806d002e4e544c9899708aa017419b879117324bac47a88810db6473c27388f910a206bc11383c70122078c071406d91ba130404886a902c2000a02ec3370f22237402e86a906ca000a02ec8dd07561d2c00b805717324bac3ac86c1066a3614242800280af151c00b404b80ae012c6134057816e2c84025c04b0ba2172458f404b9656172c60e40478d760232022c5c1069900fe4c28100807b1cb405440398e6a01c2011c039135d005e00b803d26f2008a00bc045002e00f401185d1007e229c47891d50f622b14958805715f1011601e818b0045005e01e8023002e062c571403d807e00f40258047000a005c02e8759008a0cdc6e38bbf2d9e521c607405d808a00f40238005066e000c3c883648097011401e8047000a0cdc0018791002e0d946934047960e011c56a803d0bc6011401f804b239a0ecc06c8309070a0c4c0a2404b807e005c571875911ba520c47887b125622be402e8798808b012c03688f10f62005c0228c8a80db012c03680171916011c641963d19620dd401f406d817a00f6043803f171a01b459d8791007a2db4041873f16620cdc0674087808e04e400b8b61007e1b243618b45243a2dfa041cb8d002e2d840238139007a2db4b1e8b850eaa1b84a51803e80db0e640254069832a0082023c069008e020c0368be1160e371c0024083804600fc46c8b8c80d3008c01f88d90c9d012e011803f032a012a023c08309822e3404388df2296011c94e8cb0808f01a43c880171a4e00fc3b1851906ca18d40eb832d024a011c6374087917200fa041c023007e1b2c8fd406d8046236401f406980062c1a02ec05700ba00fa023c38906b9011601f92b1273a328c02b8c768047008c5bb804500062bca011caf31aaa01140898017052e16cc01f8047070e008c39d8d4700ae3b8c6658d4d06d248e2011cd55008a34bc01f88e1104e008a023c0450226021c6aa4045802e00fc14b8519008a011c5bb876303ae317c0dc8040808f3554022803f008e01a4611921111e21ec4011873f1b8e317a034c045076622542624047808a005c14b8519179a011c03483d318bd01a66aa8045007e1cfc1c281210612473467a4047979a35543ac803f2d9e308a022cc9b007e) (q (ReplayFast.packedGroup 6 0x84009800d26da55e40ba848d01de007a006c009001a01846ea402d898242d2006c00d00860022006c013002a059c66b800d003f181c4c6400d802600540b380fd03ea00a42469547030a335c02a800900ba0184755809503c6183c0b490b5202e095c7ea80f1011200cc0068293003e10fcaf4400d875e0ec41ce834106d6003405987e1088610ec21f87cb221e43bc016960a80c3181c009405da1b2004a02ac0130c1a130488840538012001c1644043898202ba01cc013002a05d401c874b041100e6004804302c6014c07640279ba2068200ad16b1d3a004c00481c1037e377416e8da0802700240098791077235fa009c015004e00240098084802b002401381e90029009e004802726da00e402e806100aa084c3b481d680c3371c261405d8012009c9b6801316f9016e0b180b101d900e6013936d07720122013c167004e00e40098299004100e62d58038804f0174084800916fa00e42d5803900ba059c084829909ce0184013805b039a005c35c81610ec603242c586db0e3e05dc1f5866713cd009e2c4819301ba132c062802725920bd417d83510ee64d9a030c10925b6002439087290e6a0cfc19b87a7059e4c340b180c901ba132c029802725920d44377813702ae27dc08d8ed880bb0df401c40558762019a01cc039001213045be403980724d641bf403980ba01040b3800902120bc496d829902c6015403281cd0d3601a41d38061295e0ec413682b700720d0c1e0818280c30424030406980820bc402a806500121a241ce806680cb4ebc024405d82ce00243a584c1053200846e3805d0c22005c03082c5040601a42aa8065039a12a2034c1cf019206b43ab8059287e05fa032c5550aa60f5429b406196fa002202ec4c100124d645be405b859e0ea402ac6ab0d6a01cc14580f509b5014e2e881b915e9012e07f82eb2751012603281db001100463b185a70be21d240088049263249041be81fb08de1a0ca8140498ec6169c1b285f1002226ac72489e5083214141be4041875a010401080fb0012012c2bb94d50091012e07d83b8809313046bc40418bf60eb486c80fb00120704020404382ea0002020c02101f600240df800102ea05ec7a58ddb02ce211201ccda51f6500962f0837c803b00ac00480410e96130401083af0b66024400185f100721d8c31a851924823a241ef874b003a048c0ea802501a60a3405f9618808300ac020832500420ebc0ca89eb21250106192802b055e0c441d7909280570024021802b076e010439e88db0195010602b83370f220c9402083650006030c023800f011d011e06d866701ce08d457e867b1605010618881ad0092000a015c0090766010c020802b0006014a015c3b30bc2012c023805510220fcc27f8501019a32a436c81090d7a1d2c30784a107d6199c37c88c5118621b43d8911922d2481c647802b193d01560238109009617841d9860f00aa00e402983af043e328202ac6bd00b61af402a83170e061cf46478297048231f202dc0a11755015624386db0431012e27380478bc2006c1be404380821d2c00480430db6011c1d98ba90d820c5c3ac93951b0a23d447c8667110221448e784e7009617841be83eb03c602aa025c0410012012c02140478012010402180470097000c02c40478086130402392eb064a0164024c5e10982006c003881d2a1d011e02c8091000605841db404399661e4419b971506ca000c5844041808e0c5c02382790d82010c1cc8049076e4a74420881b0546010466e809f0041010600488110082292c527807d1a1609e4360878f08c6567442588c5078e0f0c37d86fd02da03dc12d8441032a1dea024c0470db65892023c043179e0e6403440438b3a0e640108195008100ee6bc829902a20afc06340398b4a4c6423585530e960912015c5a526320dfc27380608013005c01580090f1200ec59a873f2876239446f882f106e224cb3f93ff00fe0cbc1c48b2b0416049426080b90b6618d42a48b7100b60104284875f0de21fc49d894b317062e2426b92dd169208c49448ec5070100ae0158039167e00ec00b403980720cdc9a0403b8a8e002201cc017001200e42a380b880730eac01d952d0c1a183c2fd8141062e1e4426080090356016c01c8b71278a022a01cc4c10f2206ac1d5952d03c6050418b800908fe0cdc90a804300961bc402380391cca027c1154047aaf20454af984d9014e012466b8185025e0172021c317216900ee1d5847f098200ec2e280370bce12ac0a0831700121b2c23f949311ce237c40d889322324e540208b710a224a242df86970d220a8c7a78e01034e110432e81d080770eac0a0831708fe0cdc3c884c1001200ec05c86db1e9e139c308878304520dac14c82b32a1d00ee1d58141062e002423f8791035616cc02d837f09f6139c01c8f4f29261a4c366403980122d0c1b78771169100ae1cc847f032a04c2004c01700562e040048b8f0eb21e2c8e988f100722ccc3fe87430a1200ec5c3804316c61e443b0874902460cf45c78b3328660504142875923a623cc41b96d104620e24197882f0db6564c1a483091e5a0494a39917300aa16ccb75839d0c31010e5c7875923a600e45998389065e23cc417929308fd00ee5c7875923a623cc41b8b33273623c43c587fd022e5b443a18389065e20bc47a8881116625644ab80470cd2) (ReplayFast.packedGroup 5 0x1304010800d0bee26740168d79053200dc0118031085600541ce80272a1e1bdc3c8896d0556112200ac015001100c601084c10429008e26082990042059ca09879127f6267a010c4c1000e00c40198003000a024401284c11af24914a879651003e0ae40ee863502a615746e4802105ee00e4011803b07820b6a01dc4c10006157401280310c6a054c019802d000a02440748d79248a007c15c81dd2ca2372401082f72a1e00e4011864502de13d43c084a10892111c6d7822e804756647d09053139603540b58022807336440754033812200146e3801e805b00b408384c10c1e0a62016c02d0bf607cc006402d805a00c62608298805b01dc260810300520024006803702b209a2014c09106fa000a013c105056a028c1d84021853200ec153401f835e00ac7e4400f802e009c01c800f019200cc010400f804e130401c80211b8e00c40148115001e007a014c021004e371c11b8027005a00fc01c8009005208b4061401f804e007c06d403f95de13940e74039807206bc01080270192025c6e3802b095100e601380211b8e00b40148039001e01e201cc1cf035a5254061402d804200b401c85e1004e130401486bd1b8e05840d6873d0cfd00e6010802d004e00ce0078dc7006100b6013802101020322014c0211612009c6e38058804f01040b1802911ba016c0168aed004e2c0457a8b090f16587c47a88f3116600e409f8ad72d5e201c019806280732c24b0f88f3106e1b6c9d095930b3e0022013c04100b62c240168aed0f1600a446e8027050a1e440b1876115ea587c288803911e61d2407987f115f61b44b6d806b142d00e65768ae50a162c243ab86db0f161e44b0f85c911e647cc3f88ac715f607fc50b402d8082016c584878b00522374013879102c613042d5939515ea23cc47891f7005a04fc56b86d300721bbc0db8365299a2b9201cc763160200cc5728749013100ce3a2850d276100b614285df001a521c1d991cd18ae0fcc10340298dbe058c77780ec804f016c02c8b08803f039c57e401587521a2415640138026181c0244013a1c2004c00481e10092078c00a80030042261c06c8057002e32ac4249119272a011c07640158092004c00481f103c215742d592490ec626140ce801500820d04802800703863f1a00ac04f27c201441d44013835e0036004800d037e0054009860d0982183c00f816701fa0b7466b805303ea09c42c68029004e00fc0038f91202240542189008803f130400480af00720036009800d02ea4db4abc848d01de007c0098015001a05d4a95802d0066005c0f18317278a4d2c08f80311b8e058c1b28e1f099100c60188a7a8067))) (q (ReplayFast.packedGroup 4 0xedc9fd85030096147c290835105ea0bec12f93d31249004e0058011000a0d543a580030122000426085a5263201141bf821f1b160d92000c01100161304307860d0bf605ec02f800d0002466400181f30ec600f41f5858b043a04f408d84192ab60b7434f86b11dc201d492085228023002c26080110c1a17ec0bd800d000246640d7800303e61d8c01e858b043a075caad811905ba007498c807524820294017813301ca276a008c00b002200640488009098232847448167021500462608e8900160034002800300260764aad81190021004e00680050e96000c2608ca10016573c009955b0b4a4c64022821f06fd004e00680030016004c08e821c80270034001810d09823284002801f2b9e1b4c6e38e89076e037c17d804c802305cc22580108017005401080050006006c01184c1002a0084001855d001617ec306860f004e0ad415c801305ba3f1c86f90dd20de42947bb803502d610fc12880f90a71009e26090c8804700b40058021000a008c26081af075e00ac8644023835e371c215833700560ea2005c00b0006008601180148017008400a85fb0c1a00b402787630b1a4f84011800503e2009c40983eb0016005401080230bf6130400381e0804f24d44f840238bf60032010c015005a54d42608e60802b008400484c104d2) (q (ReplayFast.packedGroup 2 0x130400486090bee00340d78005000607640ee874b06b20facaad817300564c642f880750a022792004c009000200a2004c00100164db426080088027002c260800100264db4004c2690011004e0008011001606bc002809100061d2c1b0835506b2004caad810d03b200ac1d586d3004a0fac10e877d2492) (ReplayFast.packedGroup 0 0x3c00b84c1000e004c00080110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39426 : (runProg 6 (evenMask 217) (s39426,get4 s39426 0) p39426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h27 h30 h31 h32 h46 h64 h78 h91 h96 h109 h112 h124 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s39426 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R (R Z7253 u30 30) u46 46),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4614 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5259,Z1763,Z1763⟩,⟨(R u112 Z2493 112),Z6318,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3710,(R (R Z7588 u30 30) u31 31),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R Z4772 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R Z5534 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 Z2706 124),(R Z6548 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3976 u78 78),Z7825,(R u68 Z367 68)⟩,⟨Z1178,(R (R Z4896 u78 78) u126 126),Z1178,Z1178⟩,⟨(R u112 Z2065 112),(R Z5742 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2885 u64 64),Z6782,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4206,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1365 27),(R Z5045 u126 126),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7024,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,Z7400,(R u65 Z26 65)⟩,⟨Z903,Z4673,Z903,Z903⟩,⟨Z1805,(R Z5287 u109 109),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6382,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z249,Z3756,(R Z7650 u30 30),Z249⟩,⟨Z1099,(R Z4793 u78 78),Z1099,Z1099⟩,⟨Z1972,Z5572,Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z6602,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4028 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1211,(R Z4929 u109 109),Z1211,Z1211⟩,⟨(R u121 Z2125 121),(R Z5779 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z6822,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u13 Z624 13),(R Z4281 u109 109),(R u13 Z624 13),(R u13 Z624 13)⟩,⟨Z1495,(R Z5086 u126 126),Z1495,Z1495⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6068 u31 31),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7078 u46 46),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R Z7447 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4714 u120 120) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z5363,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,Z6442,Z2608,Z2608⟩⟩,⟨⟨Z291,Z3823,(R Z7719 u46 46),Z291⟩,⟨Z1123,(R (R Z4841 u78 78) u109 109),Z1123,Z1123⟩,⟨Z2003,(R Z5672 u109 109),Z2003,Z2003⟩,⟨(R u53 Z2757 53),Z6662,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4068,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1288,Z4993,Z1288,Z1288⟩,⟨Z2173,(R (R Z5813 u120 120) u127 127),Z2173,Z2173⟩,⟨(R u57 Z2954 57),(R Z6897 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u13 Z720 13),(R Z4420 u127 127),(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R u32 Z1623 32),(R Z5156 u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2385 112),Z6150,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,(R Z7132 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3642,(R Z7484 u46 46),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R (R Z4743 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R (R Z5395 u109 109) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,Z6482,Z2661,Z2661⟩⟩,⟨⟨Z332,Z3874,(R (R Z7791 u31 31) u46 46),Z332⟩,⟨(R Z1155 u31 31),(R Z4863 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2027,(R Z5709 u109 109),Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z6737,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4119 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,(R Z5017 u120 120),Z1331,Z1331⟩,⟨Z2196,(R (R Z5864 u120 120) u126 126),Z2196,Z2196⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6942 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z757 u77 77),(R Z4545 u126 126),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1720,(R (R Z5189 u120 120) u127 127),Z1720,Z1720⟩,⟨(R u112 Z2434 112),Z6206,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3417,Z7194,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7268 u46 46),(R u1 Z9 1)⟩,⟨Z859,(R Z4625 u109 109),Z859,Z859⟩,⟨Z1773,(R Z5269 u109 109),Z1773,Z1773⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6334 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u13 (R u1 Z180 1) 13),Z3725,(R Z7623 u46 46),(R u13 (R u1 Z180 1) 13)⟩,⟨(R u117 Z1062 117),(R (R Z4776 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R Z5543 u109 109),Z1957,Z1957⟩,⟨(R u53 Z2722 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3987 u78 78),Z7835,(R u68 Z377 68)⟩,⟨Z1182,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1182,Z1182⟩,⟨Z2083,(R (R Z5749 u120 120) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6788,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u13 Z602 13),(R Z4222 u109 109),(R u13 Z602 13),(R u13 Z602 13)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5050 u127 127),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2235,(R Z6014 u46 46),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7038,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7419 u46 46),(R u65 Z31 65)⟩,⟨Z913,(R Z4685 u126 126),Z913,Z913⟩,⟨Z1815,(R Z5299 u120 120),Z1815,Z1815⟩,⟨Z2579,Z6394,Z2579,Z2579⟩⟩,⟨⟨Z257,Z3778,Z7662,Z257⟩,⟨Z1105,(R (R Z4798 u78 78) u127 127),Z1105,Z1105⟩,⟨Z1976,(R Z5577 u120 120),Z1976,Z1976⟩,⟨(R u117 Z2744 117),(R Z6616 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z453,(R (R Z4036 u78 78) u120 120),Z453,Z453⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4935 u126 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2151,(R (R Z5788 u126 126) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2938 121),Z6827,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 Z657 13),(R Z4305 u126 126),(R u13 Z657 13),(R u13 Z657 13)⟩,⟨(R Z1499 u77 77),(R Z5113 u126 126),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u112 Z2273 112),(R Z6086 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3614,(R Z7451 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4720 u120 120) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5371 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,(R Z6455 u30 30),Z2623,Z2623⟩⟩,⟨⟨Z304,Z3829,(R (R (R Z7737 u30 30) u31 31) u46 46),Z304⟩,⟨Z1127,(R (R Z4848 u78 78) u127 127),Z1127,Z1127⟩,⟨Z2009,(R Z5679 u127 127),Z2009,Z2009⟩,⟨(R u53 Z2761 53),(R Z6676 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,⟨(R Z1311 u30 30),(R Z5001 u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2178,(R (R Z5826 u109 109) u126 126),Z2178,Z2178⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6905,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z738,Z4493,Z738,Z738⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5164 u127 127),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2413,(R Z6156 u46 46),Z2413,Z2413⟩,⟨Z3375,(R Z7143 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,(R Z7502 u30 30),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R (R Z4750 u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5410 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z6502,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z339 4),Z3878,Z7801,(R u4 Z339 4)⟩,⟨Z1161,(R (R Z4868 u78 78) u109 109),Z1161,Z1161⟩,⟨Z2033,(R Z5717 u109 109),Z2033,Z2033⟩,⟨(R u53 Z2821 53),Z6742,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4143,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,Z5023,Z1337,Z1337⟩,⟨Z2207,Z5903,Z2207,Z2207⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6966,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u32 Z766 32),Z4566,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1729,Z5198,Z1729,Z1729⟩,⟨(R u112 Z2481 112),Z6222,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3425,Z7199,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R Z7279 u46 46),(R u1 Z13 1)⟩,⟨Z885,(R (R Z4635 u109 109) u120 120),Z885,Z885⟩,⟨Z1788,(R Z5275 u126 126),Z1788,Z1788⟩,⟨(R u112 Z2502 112),Z6350,(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3732,Z7641,(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R Z4782 u78 78) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R Z5551 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2728 53),(R Z6570 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4007 u78 78),(R Z7843 u46 46),(R u1 Z389 1)⟩,⟨(R u32 Z1191 32),Z4911,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),(R Z5760 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),Z6794,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u13 Z607 13),(R Z4240 u120 120),(R u13 Z607 13),(R u13 Z607 13)⟩,⟨(R u32 Z1406 32),Z5064,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7049 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z7428,Z35⟩,⟨Z917,(R Z4692 u127 127),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5305 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2585,(R Z6414 u31 31),Z2585,Z2585⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R Z7674 u46 46),(R Z275 u78 78)⟩,⟨Z1113,(R Z4817 u78 78),Z1113,Z1113⟩,⟨Z1982,(R (R Z5583 u120 120) u127 127),Z1982,Z1982⟩,⟨(R u117 Z2749 117),Z6634,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z462,(R (R Z4044 u78 78) u126 126),Z462,Z462⟩,⟨(R u57 Z1242 57),(R Z4948 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2160,(R (R Z5794 u109 109) u126 126),Z2160,Z2160⟩,⟨(R u121 Z2942 121),(R Z6851 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u13 Z706 13),Z4381,(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5136 u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u124 Z2278 124),Z6122,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3331,Z7110,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,(R Z7458 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4732 u126 126) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5376,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,Z6462,Z2639,Z2639⟩⟩,⟨⟨Z317,Z3835,(R (R Z7744 u30 30) u46 46),Z317⟩,⟨Z1132,(R Z4853 u78 78),Z1132,Z1132⟩,⟨Z2016,(R Z5696 u126 126),Z2016,Z2016⟩,⟨(R u117 Z2786 117),(R Z6690 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,⟨Z1316,Z5007,Z1316,Z1316⟩,⟨Z2183,(R (R Z5831 u109 109) u127 127),Z2183,Z2183⟩,⟨(R u121 Z2982 121),(R Z6913 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z748,(R Z4505 u126 126),Z748,Z748⟩,⟨(R u65 Z1689 65),(R (R Z5171 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2417,Z6178,Z2417,Z2417⟩,⟨Z3384,(R Z7163 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R Z7542 u46 46),(R u68 Z165 68)⟩,⟨Z1018,(R Z4758 u78 78),Z1018,Z1018⟩,⟨Z1924,(R (R Z5417 u126 126) u127 127),Z1924,Z1924⟩,⟨Z2678,(R Z6518 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z346 4),Z3882,Z7806,(R u4 Z346 4)⟩,⟨Z1166,(R (R Z4878 u78 78) u109 109),Z1166,Z1166⟩,⟨(R Z2051 u48 48),(R Z5723 u126 126),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2848 117),Z6746,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4169,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1344 27),(R Z5028 u127 127),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2217,Z5970,Z2217,Z2217⟩,⟨(R u124 Z3088 124),(R Z6988 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u112 Z791 112),(R Z4581 u126 126),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1743,(R Z5206 u126 126),Z1743,Z1743⟩,⟨(R u112 Z2485 112),Z6298,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3441,(R Z7223 u46 46),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7288 u46 46),(R u1 Z18 1)⟩,⟨Z895,(R (R Z4645 u109 109) u127 127),Z895,Z895⟩,⟨Z1797,(R Z5281 u120 120),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6366 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z225 u77 77),Z3738,(R Z7646 u30 30),(R Z225 u77 77)⟩,⟨Z1088,(R Z4788 u78 78),Z1088,Z1088⟩,⟨Z1968,(R Z5560 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2736 53),(R (R Z6588 u31 31) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4012 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1200 32),(R Z4917 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2112 121),(R (R Z5766 u109 109) u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2930 121),(R Z6814 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u13 Z618 13),(R Z4250 u127 127),(R u13 Z618 13),(R u13 Z618 13)⟩,⟨Z1447,(R Z5071 u126 126),Z1447,Z1447⟩,⟨(R (R Z2263 u48 48) u60 60),Z6054,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7072 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,Z7439,(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,(R Z4701 u126 126),Z950,Z950⟩,⟨(R u4 Z1831 4),(R (R Z5312 u126 126) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2601,Z6430,Z2601,Z2601⟩⟩,⟨⟨(R Z280 u78 78),Z3800,(R (R Z7693 u30 30) u46 46),(R Z280 u78 78)⟩,⟨Z1119,(R (R Z4824 u78 78) u126 126),Z1119,Z1119⟩,⟨Z1995,(R Z5661 u126 126),Z1995,Z1995⟩,⟨Z2753,Z6654,Z2753,Z2753⟩⟩,⟨⟨Z476,(R (R Z4048 u78 78) u127 127),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z4971 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,(R Z5806 u127 127),Z2166,Z2166⟩,⟨Z2946,(R Z6874 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z712,(R Z4414 u126 126),Z712,Z712⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5146 u126 126),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6134 u31 31),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3351,Z7123,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,(R Z7475 u46 46),(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R Z4739 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,(R Z5386 u120 120),Z1865,Z1865⟩,⟨Z2649,(R Z6477 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z327,Z3861,(R (R Z7763 u30 30) u46 46),Z327⟩,⟨(R Z1150 u31 31),(R (R Z4858 u78 78) u127 127),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2023,(R (R Z5703 u120 120) u126 126),Z2023,Z2023⟩,⟨(R u53 Z2807 53),(R Z6727 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4115 u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1326,Z5012,Z1326,Z1326⟩,⟨Z2187,(R Z5856 u127 127),Z2187,Z2187⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6935,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z753 u77 77),Z4520,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u65 Z1700 65),(R Z5183 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2421,(R Z6194 u30 30),Z2421,Z2421⟩,⟨Z3390,Z7190,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3690,(R Z7568 u30 30),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R (R Z4764 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1945 u46 46),(R Z5530 u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2692 u60 60),(R (R Z6534 u30 30) u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,(R Z7813 u46 46),(R u4 Z353 4)⟩,⟨Z1174,(R (R Z4890 u78 78) u120 120),Z1174,Z1174⟩,⟨(R Z2056 u48 48),(R (R Z5731 u109 109) u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2880 u64 64),(R Z6760 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4176 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1355 27),(R (R Z5034 u109 109) u126 126),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨(R u124 Z3092 124),(R Z7006 u31 31),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4589 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5234 u127 127),Z1755,Z1755⟩,⟨(R u112 Z2489 112),(R Z6310 u30 30),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3470,Z7235,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7254 u30 30),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4616 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z5264 u120 120),Z1764,Z1764⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6322,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3713,(R (R Z7601 u31 31) u46 46),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),(R Z4773 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),(R Z5538 u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z2707 124),(R Z6550 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3980 u78 78),(R Z7827 u46 46),(R u68 Z371 68)⟩,⟨Z1179,(R (R Z4897 u78 78) u127 127),Z1179,Z1179⟩,⟨(R u112 Z2067 112),(R Z5743 u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2914 57),(R Z6783 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4214,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u27 Z1366 27) u31 31),(R Z5046 u127 127),(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7027 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,(R Z7407 u46 46),(R u65 Z28 65)⟩,⟨Z905,(R Z4677 u120 120),Z905,Z905⟩,⟨Z1808,(R (R Z5288 u109 109) u120 120),Z1808,Z1808⟩,⟨Z2560,(R Z6386 u46 46),Z2560,Z2560⟩⟩,⟨⟨Z250,Z3763,(R Z7655 u31 31),Z250⟩,⟨(R Z1100 u30 30),(R Z4794 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,(R Z5573 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2741 117),Z6606,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4029 u78 78),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1229 u96 96),Z4931,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2131 u109 109),(R Z5782 u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2935 121),Z6823,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u13 Z625 13),Z4290,(R u13 Z625 13),(R u13 Z625 13)⟩,⟨(R Z1496 u77 77),(R Z5087 u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6070,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7079,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,(R Z7448 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4717 u120 120) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5364,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2610,Z6450,Z2610,Z2610⟩⟩,⟨⟨Z301,Z3826,(R Z7723 u46 46),Z301⟩,⟨Z1124,(R Z4843 u78 78),Z1124,Z1124⟩,⟨Z2004,Z5675,Z2004,Z2004⟩,⟨(R u53 Z2758 53),Z6666,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4076,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1302,(R Z4994 u109 109),Z1302,Z1302⟩,⟨Z2175,(R (R Z5816 u126 126) u127 127),Z2175,Z2175⟩,⟨(R u57 Z2955 57),Z6898,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z723,Z4478,Z723,Z723⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5157 u109 109),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R (R (R Z2399 u78 78) u109 109) u126 126),(R Z6153 u46 46),(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R (R Z2399 u78 78) u109 109) u126 126)⟩,⟨Z3359,(R (R Z7133 u30 30) u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3644,Z7486,(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R Z4745 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R (R Z5396 u109 109) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2663,Z6486,Z2663,Z2663⟩⟩,⟨⟨Z333,Z3875,(R (R Z7792 u31 31) u46 46),Z333⟩,⟨Z1157,(R (R Z4864 u78 78) u120 120),Z1157,Z1157⟩,⟨Z2028,(R Z5713 u120 120),Z2028,Z2028⟩,⟨(R u53 Z2818 53),(R Z6738 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4120 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,(R Z5019 u126 126),Z1334,Z1334⟩,⟨Z2198,(R (R Z5865 u120 120) u127 127),Z2198,Z2198⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6943,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z758,(R Z4548 u126 126),Z758,Z758⟩,⟨Z1723,(R (R Z5192 u126 126) u127 127),Z1723,Z1723⟩,⟨(R u112 Z2436 112),Z6210,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3420,Z7196,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3496,Z7269,(R u1 Z10 1)⟩,⟨Z864,(R Z4629 u109 109),Z864,Z864⟩,⟨Z1776,Z5271,Z1776,Z1776⟩,⟨(R u112 Z2498 112),(R Z6336 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z3726,(R Z7627 u46 46),(R u13 (R u1 Z186 1) 13)⟩,⟨(R u117 Z1064 117),(R Z4778 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,(R Z5547 u120 120),Z1959,Z1959⟩,⟨(R u53 Z2724 53),(R Z6558 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3988 u78 78),(R Z7837 u46 46),(R u68 Z378 68)⟩,⟨(R u32 Z1184 32),Z4907,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2086 57),(R (R Z5752 u126 126) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R Z6789 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u13 Z603 13),Z4233,(R u13 Z603 13),(R u13 Z603 13)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R Z5052 u120 120) u126 126),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2236,(R Z6016 u46 46),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7042,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7423,(R u65 Z32 65)⟩,⟨Z914,(R Z4686 u126 126),Z914,Z914⟩,⟨Z1816,(R Z5301 u126 126),Z1816,Z1816⟩,⟨Z2581,Z6402,Z2581,Z2581⟩⟩,⟨⟨Z258,Z3780,(R Z7663 u46 46),Z258⟩,⟨Z1107,(R Z4814 u78 78),Z1107,Z1107⟩,⟨Z1977,(R Z5579 u126 126),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z6618,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z456,(R (R Z4041 u78 78) u126 126),Z456,Z456⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4936 u127 127),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2152,(R Z5790 u109 109),Z2152,Z2152⟩,⟨(R u121 Z2939 121),(R Z6829 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z663,(R Z4306 u126 126),Z663,Z663⟩,⟨Z1531,(R Z5114 u127 127),Z1531,Z1531⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z6088 u46 46),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3323,(R Z7091 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3615,(R Z7455 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4729 u126 126) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z5372 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,(R Z6456 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z306,Z3830,(R (R Z7738 u30 30) u31 31),Z306⟩,⟨Z1128,(R Z4849 u78 78),Z1128,Z1128⟩,⟨Z2010,(R (R Z5683 u109 109) u120 120),Z2010,Z2010⟩,⟨(R u53 Z2762 53),Z6678,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z520,(R Z4089 u109 109),Z520,Z520⟩,⟨Z1312,Z5002,Z1312,Z1312⟩,⟨Z2179,(R (R Z5827 u109 109) u127 127),Z2179,Z2179⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6907 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z739,(R Z4497 u120 120),Z739,Z739⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5167 u109 109),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2414,Z6158,Z2414,Z2414⟩,⟨Z3376,(R Z7148 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3671,(R Z7508 u46 46),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z4754 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R Z5411 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2669,Z6506,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z340 4),Z3879,Z7803,(R u4 Z340 4)⟩,⟨Z1163,(R (R Z4872 u78 78) u120 120),Z1163,Z1163⟩,⟨Z2040,Z5719,Z2040,Z2040⟩,⟨(R u53 Z2822 53),Z6743,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4149,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,Z5024,Z1338,Z1338⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6972 u30 30),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u32 Z770 32),Z4569,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1734,(R Z5200 u109 109),Z1734,Z1734⟩,⟨(R u112 Z2482 112),Z6224,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3427,Z7200,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7280,(R u1 Z14 1)⟩,⟨Z887,(R (R Z4641 u109 109) u126 126),Z887,Z887⟩,⟨Z1789,(R Z5276 u127 127),Z1789,Z1789⟩,⟨Z2507,Z6354,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z208 65),Z3733,(R (R Z7643 u30 30) u31 31),(R u65 Z208 65)⟩,⟨Z1076,(R (R Z4783 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1965,(R Z5555 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2729 53),(R Z6574 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z4008 u78 78),(R Z7844 u46 46),(R u13 (R u1 Z392 1) 13)⟩,⟨(R u32 Z1193 32),Z4912,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2097 57),(R Z5762 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2927 57),(R Z6802 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u13 Z608 13),(R Z4245 u126 126),(R u13 Z608 13),(R u13 Z608 13)⟩,⟨(R u124 Z1435 124),(R Z5065 u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R (R Z3179 u46 46) u64 64),Z7069,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3572,(R Z7430 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u27 Z926 27),(R Z4693 u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u4 Z1825 4),(R Z5306 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2598,Z6418,Z2598,Z2598⟩⟩,⟨⟨(R Z276 u78 78),Z3789,(R Z7678 u46 46),(R Z276 u78 78)⟩,⟨Z1114,(R (R Z4818 u78 78) u109 109),Z1114,Z1114⟩,⟨Z1984,(R (R Z5586 u126 126) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2750 117),(R Z6638 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,(R (R Z4045 u78 78) u127 127),Z464,Z464⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4950 u126 126),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2161 u46 46),(R (R Z5795 u109 109) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2943 121),(R (R Z6852 u31 31) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u13 Z707 13),Z4382,(R u13 Z707 13),(R u13 Z707 13)⟩,⟨Z1593,Z5139,Z1593,Z1593⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6126,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3337,(R Z7114 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,(R Z7464 u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R Z4733 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R Z5381 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,Z6466,Z2645,Z2645⟩⟩,⟨⟨Z321,Z3837,(R (R Z7755 u30 30) u46 46),Z321⟩,⟨Z1135,(R Z4854 u78 78),Z1135,Z1135⟩,⟨Z2018,(R Z5697 u127 127),Z2018,Z2018⟩,⟨(R u117 Z2789 117),(R Z6692 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4104,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1317,(R Z5008 u120 120),Z1317,Z1317⟩,⟨Z2184,(R (R (R Z5833 u109 109) u120 120) u126 126),Z2184,Z2184⟩,⟨Z2999,Z6914,Z2999,Z2999⟩⟩,⟨⟨Z749,(R Z4506 u126 126),Z749,Z749⟩,⟨(R u65 Z1692 65),(R Z5179 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2418,Z6182,Z2418,Z2418⟩,⟨Z3385,Z7165,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,(R Z7557 u46 46),(R u68 Z166 68)⟩,⟨Z1023,(R Z4759 u78 78),Z1023,Z1023⟩,⟨Z1925,Z5523,Z1925,Z1925⟩,⟨Z2679,(R Z6520 u46 46),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R Z7808 u46 46),(R u4 Z347 4)⟩,⟨Z1169,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1169,Z1169⟩,⟨(R Z2052 u48 48),(R Z5724 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2857 u120 120) u127 127),Z6749,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z574 68),Z4170,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1349 27),(R Z5030 u109 109),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6996 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u112 Z793 112),(R Z4582 u126 126),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1744,(R Z5207 u127 127),Z1744,Z1744⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6302,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7290,(R u65 Z21 65)⟩,⟨Z897,(R (R Z4646 u109 109) u127 127),Z897,Z897⟩,⟨Z1799,(R Z5283 u126 126),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6368 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3739,(R Z7647 u30 30),Z228⟩,⟨Z1095,(R Z4789 u78 78),Z1095,Z1095⟩,⟨Z1969,(R (R Z5562 u109 109) u120 120),Z1969,Z1969⟩,⟨(R u117 Z2737 117),(R Z6590 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4016 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1202 32),(R Z4919 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2117 121),(R (R Z5767 u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2931 121),Z6818,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u13 Z619 13),(R Z4251 u127 127),(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5072 u127 127),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2264 u48 48),Z6058,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7073 u31 31),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R Z7440 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R Z4705 u127 127),Z956,Z956⟩,⟨(R u4 Z1833 4),(R Z5339 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,(R Z6434 u46 46),Z2602,Z2602⟩⟩,⟨⟨Z281,Z3801,(R Z7694 u30 30),Z281⟩,⟨Z1120,(R (R Z4825 u78 78) u127 127),Z1120,Z1120⟩,⟨Z1998,(R Z5662 u127 127),Z1998,Z1998⟩,⟨(R u53 Z2754 53),(R Z6657 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z482,Z4052,Z482,Z482⟩,⟨(R u121 Z1271 121),(R Z4975 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2167,(R Z5807 u120 120),Z2167,Z2167⟩,⟨(R u57 Z2951 57),(R Z6878 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z714,(R Z4417 u127 127),Z714,Z714⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5147 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u13 Z2308 13),Z6138,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3352,(R Z7124 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3635,Z7476,(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R Z4740 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,(R Z5388 u126 126),Z1871,Z1871⟩,⟨Z2658,(R Z6478 u46 46),Z2658,Z2658⟩⟩,⟨⟨Z328,Z3866,(R (R Z7772 u31 31) u46 46),Z328⟩,⟨(R Z1151 u31 31),(R Z4859 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2024,(R (R Z5704 u120 120) u127 127),Z2024,Z2024⟩,⟨(R u53 Z2808 53),Z6733,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4116 u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1328,(R Z5013 u109 109),Z1328,Z1328⟩,⟨Z2188,(R (R Z5858 u120 120) u126 126),Z2188,Z2188⟩,⟨(R u57 Z3013 57),(R Z6936 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z754 u77 77),(R Z4521 u109 109),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1706,(R Z5185 u126 126),Z1706,Z1706⟩,⟨(R Z2424 u48 48),(R Z6196 u30 30),(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3412,Z7191,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3691,(R Z7574 u46 46),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R (R Z4766 u78 78) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1946 u46 46),(R Z5531 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 Z2694 124),(R Z6538 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3967 u126 126),(R Z7819 u46 46),(R u68 Z361 68)⟩,⟨Z1175,(R (R Z4892 u78 78) u126 126),Z1175,Z1175⟩,⟨(R u112 Z2058 112),Z5738,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2881 u64 64),Z6761,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4181 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u27 Z1362 27) u31 31),(R (R Z5035 u109 109) u127 127),(R (R u27 Z1362 27) u31 31),(R (R u27 Z1362 27) u31 31)⟩,⟨Z2225,Z5986,Z2225,Z2225⟩,⟨(R u124 Z3093 124),Z7017,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4606 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5256 u126 126),Z1760,Z1760⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z6312 u30 30),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3471,Z7243,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R (R Z7261 u31 31) u46 46),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4617 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5266 u126 126),Z1765,Z1765⟩,⟨(R u112 Z2495 112),Z6326,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z175,Z3719,(R Z7608 u46 46),Z175⟩,⟨(R u117 Z1058 117),(R Z4774 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z5540 u126 126),Z1954,Z1954⟩,⟨(R Z2715 u120 120),(R (R Z6553 u30 30) u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3982 u78 78),(R Z7833 u46 46),(R u68 Z372 68)⟩,⟨Z1180,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1180,Z1180⟩,⟨(R u112 Z2071 112),(R Z5746 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2916 57),(R Z6784 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4218,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u27 Z1367 27) u31 31),(R Z5047 u120 120),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u124 Z3098 124),Z7028,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7411,(R u65 Z29 65)⟩,⟨Z908,(R Z4678 u120 120),Z908,Z908⟩,⟨Z1813,(R (R Z5290 u109 109) u126 126),Z1813,Z1813⟩,⟨Z2575,(R Z6388 u46 46),Z2575,Z2575⟩⟩,⟨⟨Z251,Z3775,(R (R Z7656 u31 31) u46 46),Z251⟩,⟨(R Z1102 u30 30),(R (R Z4795 u78 78) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1974,(R Z5575 u126 126),Z1974,Z1974⟩,⟨(R u117 Z2742 117),Z6610,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,(R Z4032 u78 78),Z440,Z440⟩,⟨(R (R Z1230 u96 96) u120 120),Z4932,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2136,(R (R Z5784 u120 120) u126 126),Z2136,Z2136⟩,⟨(R u121 Z2936 121),Z6824,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 Z653 13),Z4293,(R u13 Z653 13),(R u13 Z653 13)⟩,⟨(R Z1497 u77 77),Z5104,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u112 Z2269 112),Z6078,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3237 u31 31),Z7080,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R (R Z7449 u30 30) u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4718 u120 120) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5365 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,(R Z6453 u30 30),Z2611,Z2611⟩⟩,⟨⟨Z302,Z3827,(R Z7727 u46 46),Z302⟩,⟨Z1125,(R (R Z4845 u78 78) u120 120),Z1125,Z1125⟩,⟨Z2007,(R Z5676 u120 120),Z2007,Z2007⟩,⟨(R u53 Z2759 53),(R Z6673 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,⟨(R Z1309 u30 30),(R Z4998 u120 120),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2176,(R Z5823 u109 109),Z2176,Z2176⟩,⟨(R u57 Z2956 57),Z6902,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z736,(R Z4481 u109 109),Z736,Z736⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5161 u120 120),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2401,(R Z6154 u46 46),Z2401,Z2401⟩,⟨Z3372,(R Z7139 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3645,Z7490,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4747 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),(R Z5407 u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2665,(R Z6494 u30 30),Z2665,Z2665⟩⟩,⟨⟨Z334,Z3876,Z7797,Z334⟩,⟨Z1158,(R (R Z4866 u78 78) u126 126),Z1158,Z1158⟩,⟨Z2029,(R Z5715 u126 126),Z2029,Z2029⟩,⟨(R u53 Z2819 53),(R Z6739 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4124,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R Z5020 u127 127),Z1335,Z1335⟩,⟨Z2199,(R (R Z5868 u126 126) u127 127),Z2199,Z2199⟩,⟨(R u121 Z3039 121),(R Z6961 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4549 u127 127),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1724,Z5196,Z1724,Z1724⟩,⟨Z2445,Z6214,Z2445,Z2445⟩,⟨Z3422,Z7197,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7274 u46 46),(R u1 Z11 1)⟩,⟨Z879,(R (R Z4633 u109 109) u120 120),Z879,Z879⟩,⟨Z1782,Z5272,Z1782,Z1782⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6338,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u1 Z188 1),Z3727,(R Z7633 u30 30),(R u1 Z188 1)⟩,⟨(R u117 Z1065 117),(R Z4779 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1961,(R Z5549 u126 126),Z1961,Z1961⟩,⟨(R u53 Z2725 53),(R Z6562 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3996 u78 78),(R Z7838 u46 46),(R u68 Z379 68)⟩,⟨Z1186,Z4909,Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R Z5753 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),Z6790,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u13 Z605 13),(R Z4238 u120 120),(R u13 Z605 13),(R u13 Z605 13)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R Z5053 u120 120) u127 127),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2237,Z6018,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7043 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R Z7424 u30 30),(R u65 Z33 65)⟩,⟨Z915,(R Z4689 u127 127),Z915,Z915⟩,⟨Z1817,(R Z5302 u127 127),Z1817,Z1817⟩,⟨Z2582,Z6406,Z2582,Z2582⟩⟩,⟨⟨Z264,Z3784,Z7664,Z264⟩,⟨Z1108,(R Z4815 u78 78),Z1108,Z1108⟩,⟨Z1979,(R Z5580 u127 127),Z1979,Z1979⟩,⟨(R u117 Z2747 117),Z6622,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z459,(R (R Z4042 u78 78) u126 126),Z459,Z459⟩,⟨Z1235,Z4943,Z1235,Z1235⟩,⟨(R Z2158 u46 46),(R Z5791 u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2940 121),(R Z6835 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4310 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z5129,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u112 Z2275 112),Z6110,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3325,(R Z7108 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3616,(R Z7456 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4730 u126 126) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z5373,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,(R Z6457 u31 31),Z2635,Z2635⟩⟩,⟨⟨Z307,Z3832,(R Z7741 u30 30),Z307⟩,⟨Z1129,(R Z4850 u78 78),Z1129,Z1129⟩,⟨Z2012,(R (R Z5685 u109 109) u126 126),Z2012,Z2012⟩,⟨(R u53 Z2763 53),Z6682,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z523,(R Z4092 u109 109),Z523,Z523⟩,⟨(R Z1314 u30 30),Z5003,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2180,(R (R Z5828 u109 109) u120 120),Z2180,Z2180⟩,⟨(R u121 Z2980 121),(R Z6908 u31 31),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z740,(R Z4498 u120 120),Z740,Z740⟩,⟨(R u1 Z1663 1),(R (R Z5168 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z6162,Z2415,Z2415⟩,⟨Z3380,(R Z7154 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3672,(R Z7518 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R Z4756 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R (R Z5413 u120 120) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,Z6510,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z341 4),Z3880,(R Z7804 u46 46),(R u4 Z341 4)⟩,⟨Z1164,(R (R Z4874 u78 78) u126 126),Z1164,Z1164⟩,⟨Z2042,Z5720,Z2042,Z2042⟩,⟨(R u117 Z2844 117),(R Z6744 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4150,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,(R Z5025 u120 120),Z1339,Z1339⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨(R u124 Z3086 124),Z6976,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4573 u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1736,Z5203,Z1736,Z1736⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6226,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3428,(R Z7211 u46 46),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R Z7283 u46 46),(R u1 Z16 1)⟩,⟨Z888,(R (R Z4642 u109 109) u126 126),Z888,Z888⟩,⟨Z1790,(R Z5277 u109 109),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6358,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3735,(R Z7644 u30 30),(R u65 Z213 65)⟩,⟨Z1079,(R Z4785 u78 78),Z1079,Z1079⟩,⟨Z1966,(R Z5557 u126 126),Z1966,Z1966⟩,⟨(R u53 Z2732 53),(R Z6578 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z4009 u78 78),(R Z7849 u46 46),(R u13 (R u1 Z398 1) 13)⟩,⟨(R u32 Z1196 32),(R Z4913 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2099 57),(R Z5763 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2928 57),Z6806,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u13 Z609 13),(R Z4246 u126 126),(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u124 Z1436 124),Z5068,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨(R (R Z3180 u30 30) u64 64),Z7070,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,Z7431,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z935 27),(R Z4694 u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1827 4),(R (R Z5308 u120 120) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2599,Z6422,Z2599,Z2599⟩⟩,⟨⟨Z277,Z3794,(R Z7682 u46 46),Z277⟩,⟨Z1116,(R Z4820 u78 78),Z1116,Z1116⟩,⟨Z1986,(R Z5655 u109 109),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6642,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z466,(R (R Z4046 u78 78) u127 127),Z466,Z466⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4951 u127 127),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2162 u46 46),Z5802,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2944 121),(R Z6859 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u13 Z709 13),(R Z4406 u120 120),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5140 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2284 124),(R Z6130 u30 30),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3339,(R Z7118 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3625,(R Z7470 u46 46),(R u4 Z149 4)⟩,⟨(R u4 Z986 4),(R Z4734 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R Z5382 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2647,Z6470,Z2647,Z2647⟩⟩,⟨⟨Z322,Z3840,(R (R Z7759 u30 30) u46 46),Z322⟩,⟨Z1136,(R (R Z4855 u78 78) u120 120),Z1136,Z1136⟩,⟨Z2021,(R Z5700 u126 126),Z2021,Z2021⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6694 u46 46),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z541,(R Z4108 u120 120),Z541,Z541⟩,⟨Z1320,(R Z5010 u126 126),Z1320,Z1320⟩,⟨Z2185,(R (R (R Z5834 u109 109) u120 120) u127 127),Z2185,Z2185⟩,⟨(R u57 Z3010 57),Z6933,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z751,(R Z4509 u127 127),Z751,Z751⟩,⟨(R u65 Z1694 65),(R Z5181 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2419,Z6186,Z2419,Z2419⟩,⟨Z3386,(R Z7167 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3686,(R Z7561 u46 46),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R (R Z4760 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1928,(R Z5524 u109 109),Z1928,Z1928⟩,⟨(R Z2690 u60 60),Z6522,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,Z7810,(R u4 Z351 4)⟩,⟨Z1172,(R (R (R Z4881 u78 78) u109 109) u126 126),Z1172,Z1172⟩,⟨(R Z2054 u48 48),(R (R Z5728 u109 109) u120 120),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2865,(R Z6754 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z577 68),(R Z4174 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1350 27),(R Z5031 u109 109),(R u27 Z1350 27),(R u27 Z1350 27)⟩,⟨Z2222,Z5978,Z2222,Z2222⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z6997 u30 30) u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4586 u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1749,(R Z5231 u120 120),Z1749,Z1749⟩,⟨(R u112 Z2487 112),Z6306,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3456,(R Z7228 u30 30),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,Z7398,(R u65 Z24 65)⟩,⟨Z899,(R (R Z4647 u109 109) u127 127),Z899,Z899⟩,⟨Z1802,(R Z5284 u127 127),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6370,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z242,Z3741,(R (R Z7648 u30 30) u46 46),Z242⟩,⟨(R Z1097 u30 30),(R Z4790 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1970,(R (R Z5564 u109 109) u126 126),Z1970,Z1970⟩,⟨(R u117 Z2738 117),(R Z6592 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4017 u78 78) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,(R Z4920 u127 127),Z1205,Z1205⟩,⟨(R u121 Z2119 121),(R Z5775 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2932 121),(R Z6819 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u13 Z620 13),Z4273,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨Z1474,Z5077,Z1474,Z1474⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6062 u30 30),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R Z3232 u64 64),Z7076,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R (R Z7444 u30 30) u31 31),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R Z4708 u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z5354,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2605,(R Z6436 u46 46),Z2605,Z2605⟩⟩,⟨⟨Z289,Z3803,(R (R Z7701 u31 31) u46 46),Z289⟩,⟨Z1121,(R Z4838 u78 78),Z1121,Z1121⟩,⟨Z2001,(R Z5664 u109 109),Z2001,Z2001⟩,⟨(R u53 Z2755 53),(R Z6658 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4056,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4977 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2169,(R Z5810 u127 127),Z2169,Z2169⟩,⟨(R u57 Z2952 57),Z6886,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u13 Z716 13),(R Z4418 u127 127),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5149 u109 109),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u13 Z2310 13),Z6142,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3353,(R (R Z7128 u30 30) u31 31),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3637,(R Z7479 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R Z4741 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R Z5389 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2659,(R Z6480 u46 46),Z2659,Z2659⟩⟩,⟨⟨Z329,Z3868,(R (R Z7783 u31 31) u46 46),Z329⟩,⟨(R Z1153 u31 31),(R (R Z4860 u78 78) u109 109),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2025,(R (R Z5707 u126 126) u127 127),Z2025,Z2025⟩,⟨(R u53 Z2809 53),Z6735,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z546,(R Z4117 u127 127),Z546,Z546⟩,⟨Z1329,Z5015,Z1329,Z1329⟩,⟨Z2189,(R (R Z5859 u120 120) u127 127),Z2189,Z2189⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6937 u31 31),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z755 u77 77),(R Z4524 u109 109),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1712,(R Z5186 u127 127),Z1712,Z1712⟩,⟨(R Z2425 u48 48),(R Z6200 u31 31),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3413,(R Z7192 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3694,Z7576,(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),(R (R Z4767 u78 78) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1947,Z5532,Z1947,Z1947⟩,⟨(R u124 Z2700 124),(R Z6542 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3971 u127 127),(R Z7823 u46 46),(R u68 Z365 68)⟩,⟨Z1176,(R (R Z4893 u78 78) u127 127),Z1176,Z1176⟩,⟨Z2060,(R Z5739 u120 120),Z2060,Z2060⟩,⟨(R Z2883 u64 64),Z6780,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4182 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u27 Z1363 27) u31 31),Z5042,(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨Z2226,(R Z5990 u30 30),Z2226,Z2226⟩,⟨(R u124 Z3094 124),(R Z7018 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4607 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5257 u127 127),Z1761,Z1761⟩,⟨(R u112 Z2491 112),(R Z6314 u31 31),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3472,(R Z7244 u46 46),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7262 u31 31),(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R Z4620 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z5267 u127 127),Z1770,Z1770⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6330,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3722,(R Z7619 u46 46),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R Z4775 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,(R Z5541 u127 127),Z1955,Z1955⟩,⟨(R u53 Z2721 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3984 u78 78),Z7834,(R u68 Z373 68)⟩,⟨Z1181,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1181,Z1181⟩,⟨(R Z2079 u120 120),(R (R Z5748 u120 120) u126 126),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2917 57),Z6787,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z595,(R Z4221 u109 109),Z595,Z595⟩,⟨Z1394,(R Z5049 u126 126),Z1394,Z1394⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨(R u124 Z3102 124),(R Z7031 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,(R Z7414 u31 31),(R u65 Z30 65)⟩,⟨Z911,(R Z4679 u120 120),Z911,Z911⟩,⟨Z1814,(R (R Z5291 u109 109) u127 127),Z1814,Z1814⟩,⟨Z2576,Z6390,Z2576,Z2576⟩⟩,⟨⟨Z254,Z3776,(R Z7657 u31 31),Z254⟩,⟨Z1104,(R (R Z4797 u78 78) u126 126),Z1104,Z1104⟩,⟨Z1975,(R Z5576 u127 127),Z1975,Z1975⟩,⟨(R u117 Z2743 117),(R Z6614 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z452,(R (R Z4035 u78 78) u120 120),Z452,Z452⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4933 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2140,(R (R Z5785 u120 120) u127 127),Z2140,Z2140⟩,⟨(R u121 Z2937 121),(R Z6825 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u13 Z654 13),(R Z4298 u120 120),(R u13 Z654 13),(R u13 Z654 13)⟩,⟨(R Z1498 u77 77),(R Z5107 u109 109),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u124 Z2271 124),Z6082,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,(R Z7450 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z4719 u120 120) u127 127),Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z5369 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,(R Z6454 u30 30),Z2613,Z2613⟩⟩,⟨⟨Z303,Z3828,(R (R Z7736 u30 30) u31 31),Z303⟩,⟨Z1126,(R (R Z4847 u78 78) u126 126),Z1126,Z1126⟩,⟨Z2008,(R Z5678 u126 126),Z2008,Z2008⟩,⟨(R u53 Z2760 53),(R Z6674 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u27 Z512 27),Z4084,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1310 u30 30),(R Z5000 u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2177,(R (R Z5824 u109 109) u120 120),Z2177,Z2177⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6904,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z737,(R Z4482 u109 109),Z737,Z737⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5163 u126 126),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2412,(R Z6155 u46 46),Z2412,Z2412⟩,⟨Z3373,(R (R Z7141 u31 31) u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3647,(R Z7497 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R (R Z4749 u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5408 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,(R Z6498 u31 31),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R Z7799 u46 46),(R u4 Z335 4)⟩,⟨Z1160,(R (R Z4867 u78 78) u127 127),Z1160,Z1160⟩,⟨Z2030,(R Z5716 u127 127),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6740,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4126,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R Z5021 u109 109),Z1336,Z1336⟩,⟨Z2204,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2204,Z2204⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6964,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4557 u109 109),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1726,Z5197,Z1726,Z1726⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6218 u46 46),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3424,(R Z7198 u46 46),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7275,(R u1 Z12 1)⟩,⟨Z882,(R (R Z4634 u109 109) u120 120),Z882,Z882⟩,⟨Z1787,(R Z5273 u120 120),Z1787,Z1787⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6342,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R Z7639 u46 46),(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),(R (R Z4780 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R Z5550 u127 127),Z1962,Z1962⟩,⟨(R u53 Z2726 53),(R Z6564 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,(R Z4003 u78 78),Z7840,Z387⟩,⟨(R u32 Z1187 32),Z4910,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2091 57),(R Z5759 u126 126),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),Z6791,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u13 Z606 13),(R Z4239 u120 120),(R u13 Z606 13),(R u13 Z606 13)⟩,⟨(R u32 Z1405 32),(R (R Z5056 u126 126) u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7048,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7426,(R u65 Z34 65)⟩,⟨Z916,(R Z4690 u127 127),Z916,Z916⟩,⟨Z1818,(R Z5303 u120 120),Z1818,Z1818⟩,⟨Z2583,(R Z6410 u30 30),Z2583,Z2583⟩⟩,⟨⟨Z270,Z3786,(R Z7669 u46 46),Z270⟩,⟨Z1110,(R Z4816 u78 78),Z1110,Z1110⟩,⟨Z1981,(R (R Z5582 u120 120) u126 126),Z1981,Z1981⟩,⟨(R u117 Z2748 117),Z6630,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z461,(R (R Z4043 u78 78) u126 126),Z461,Z461⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4944 u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2159 u46 46),(R (R Z5792 u109 109) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,(R Z4312 u127 127),Z705,Z705⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z5134 u120 120),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u124 Z2276 124),Z6118,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3327,(R Z7109 u31 31),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3617,(R (R Z7457 u31 31) u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4731 u126 126) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5374 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2637,(R Z6459 u31 31),Z2637,Z2637⟩⟩,⟨⟨Z316,Z3833,(R Z7743 u30 30),Z316⟩,⟨Z1130,(R (R Z4851 u78 78) u109 109),Z1130,Z1130⟩,⟨Z2013,(R (R Z5686 u109 109) u127 127),Z2013,Z2013⟩,⟨(R u117 Z2785 117),(R Z6689 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z526,Z4100,Z526,Z526⟩,⟨Z1315,(R Z5004 u109 109),Z1315,Z1315⟩,⟨Z2182,(R (R Z5830 u109 109) u126 126),Z2182,Z2182⟩,⟨(R u121 Z2981 121),Z6910,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z741,(R Z4499 u120 120),Z741,Z741⟩,⟨Z1680,(R (R Z5170 u109 109) u126 126),Z1680,Z1680⟩,⟨Z2416,Z6174,Z2416,Z2416⟩,⟨Z3382,(R Z7159 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,(R (R Z7535 u31 31) u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z4757 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R (R Z5414 u120 120) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,Z6514,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z345 4),Z3881,Z7805,(R u4 Z345 4)⟩,⟨Z1165,(R (R Z4875 u78 78) u127 127),Z1165,Z1165⟩,⟨Z2046,(R Z5721 u120 120),Z2046,Z2046⟩,⟨(R u117 Z2845 117),Z6745,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4167,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R Z5027 u126 126),Z1340,Z1340⟩,⟨Z2215,Z5962,Z2215,Z2215⟩,⟨(R u124 Z3087 124),(R Z6978 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z780 u48 48),(R Z4574 u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1738,(R Z5204 u120 120),Z1738,Z1738⟩,⟨(R u112 Z2484 112),Z6294,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3430,Z7212,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R Z7287 u46 46),(R u1 Z17 1)⟩,⟨Z890,(R (R Z4644 u109 109) u126 126),Z890,Z890⟩,⟨Z1796,Z5279,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6362 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3737,(R Z7645 u30 30),(R u65 Z214 65)⟩,⟨Z1082,(R Z4787 u78 78),Z1082,Z1082⟩,⟨Z1967,(R Z5558 u127 127),Z1967,Z1967⟩,⟨(R u53 Z2735 53),(R Z6582 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4011 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1197 32),Z4916,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2100 57),(R (R Z5764 u109 109) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2929 57),(R Z6809 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u13 Z615 13),(R Z4247 u126 126),(R u13 Z615 13),(R u13 Z615 13)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5069 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7071,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R Z7434 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4695 u120 120),Z940,Z940⟩,⟨(R u4 Z1828 4),(R (R Z5309 u120 120) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2600,Z6426,Z2600,Z2600⟩⟩,⟨⟨(R Z279 u78 78),Z3799,(R (R Z7688 u30 30) u31 31),(R Z279 u78 78)⟩,⟨Z1117,(R (R Z4822 u78 78) u120 120),Z1117,Z1117⟩,⟨Z1992,(R Z5659 u120 120),Z1992,Z1992⟩,⟨(R u117 Z2752 117),Z6646,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z470,(R (R Z4047 u78 78) u127 127),Z470,Z470⟩,⟨(R u121 Z1268 121),Z4968,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,(R Z5805 u126 126),Z2164,Z2164⟩,⟨(R u121 Z2945 121),(R Z6870 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z710,(R Z4413 u126 126),Z710,Z710⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5144 u120 120),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6132 u30 30),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3341,(R Z7119 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3632,Z7471,(R u4 Z151 4)⟩,⟨(R u4 Z987 4),(R Z4735 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5384,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2648,Z6474,Z2648,Z2648⟩⟩,⟨⟨Z323,Z3854,(R Z7760 u30 30),Z323⟩,⟨Z1139,(R (R Z4857 u78 78) u126 126),Z1139,Z1139⟩,⟨Z2022,(R Z5701 u127 127),Z2022,Z2022⟩,⟨Z2806,Z6702,Z2806,Z2806⟩⟩,⟨⟨(R Z543 u91 91),(R Z4113 u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1325,(R Z5011 u127 127),Z1325,Z1325⟩,⟨Z2186,(R (R (R Z5837 u109 109) u126 126) u127 127),Z2186,Z2186⟩,⟨(R u57 Z3011 57),Z6934,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z752 u77 77),(R Z4510 u127 127),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u65 Z1698 65),(R Z5182 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,Z6190,Z2420,Z2420⟩,⟨Z3388,(R Z7168 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3689,Z7567,(R u68 Z168 68)⟩,⟨(R u53 Z1030 53),(R Z4763 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,(R Z5528 u120 120),Z1937,Z1937⟩,⟨(R Z2691 u60 60),Z6526,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R Z7812 u46 46),(R u4 Z352 4)⟩,⟨Z1173,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1173,Z1173⟩,⟨(R Z2055 u48 48),(R (R Z5730 u109 109) u126 126),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2878,(R Z6755 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),(R Z4175 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1351 27),(R (R Z5032 u109 109) u120 120),(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨Z2223,Z5981,Z2223,Z2223⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7005 u31 31) u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z811,(R Z4587 u127 127),Z811,Z811⟩,⟨Z1750,(R Z5233 u126 126),Z1750,Z1750⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z6309 u30 30),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3458,(R Z7234 u46 46),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z7399,(R u65 Z25 65)⟩,⟨Z901,(R (R Z4648 u109 109) u127 127),Z901,Z901⟩,⟨Z1803,(R Z5286 u109 109),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z248,Z3752,(R Z7649 u30 30),Z248⟩,⟨(R Z1098 u30 30),(R (R Z4791 u78 78) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1971,(R (R Z5565 u109 109) u127 127),Z1971,Z1971⟩,⟨(R u117 Z2739 117),(R Z6594 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4020 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1209,Z4928,Z1209,Z1209⟩,⟨(R u121 Z2123 121),(R Z5778 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6821,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4274,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1475,(R Z5080 u109 109),Z1475,Z1475⟩,⟨(R Z2266 u60 60),(R Z6066 u31 31),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7077,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R Z7445 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R (R Z4713 u120 120) u126 126),Z966,Z966⟩,⟨(R u4 Z1836 4),(R Z5362 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,Z6438,Z2607,Z2607⟩⟩,⟨⟨Z290,Z3806,(R Z7708 u46 46),Z290⟩,⟨Z1122,(R Z4840 u78 78),Z1122,Z1122⟩,⟨Z2002,(R Z5668 u120 120),Z2002,Z2002⟩,⟨(R u53 Z2756 53),(R Z6660 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z488 u78 78),Z4060,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1280 121),(R Z4978 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R (R Z5812 u120 120) u126 126),Z2171,Z2171⟩,⟨(R u57 Z2953 57),(R Z6891 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u13 Z718 13),(R Z4419 u127 127),(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5153 u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2316 u46 46),Z6146,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,(R Z7131 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3641,(R Z7483 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R Z4742 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1877 53),(R (R Z5393 u109 109) u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2660,Z6481,Z2660,Z2660⟩⟩,⟨⟨Z330,Z3873,(R (R Z7787 u31 31) u46 46),Z330⟩,⟨(R Z1154 u31 31),(R Z4862 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2026,Z5708,Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z6736,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4118 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,Z5016,Z1330,Z1330⟩,⟨Z2194,(R (R Z5862 u126 126) u127 127),Z2194,Z2194⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6940,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z756,Z4533,Z756,Z756⟩,⟨Z1718,(R (R Z5188 u120 120) u126 126),Z1718,Z1718⟩,⟨(R u112 Z2432 112),Z6202,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3415,(R Z7193 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3696,Z7586,(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R Z4768 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1948 u46 46),Z5533,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2701 124),(R Z6546 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3975 u78 78),Z7824,(R u68 Z366 68)⟩,⟨Z1177,(R (R Z4894 u78 78) u120 120),Z1177,Z1177⟩,⟨(R u112 Z2061 112),(R Z5741 u126 126),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2884 u64 64),Z6781,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4186 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u27 Z1364 27) u31 31),(R Z5043 u120 120),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨Z2228,(R Z5994 u31 31),Z2228,Z2228⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7023 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4613 u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,Z5258,Z1762,Z1762⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z6316 u31 31),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3475,(R (R Z7248 u30 30) u31 31),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39426 ok39426)
