import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s26199 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139646432673799) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 8264952087519248678956) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 990873291277369356) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 990910675344359446) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 138552155930629) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 837768494254080052) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573265) (lf 1044956069225103372) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905775456473) (lf 792721499508572192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161191059) (lf 918833285130780700) (lf 14161191059) (lf 14161191059)) (node (lf 135251876954262) (lf 9372062984415078187066) (lf 135251876954262) (lf 135251876954262)) (node (lf 12691900403601495359512) (lf 990900779202691086) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3408159) (lf 990893084902883376) (lf 3408159) (lf 3408159))) (node (node (lf 33537319477261) (lf 1008900880973791262) (lf 33537319477261) (lf 33537319477261)) (node (lf 5033746499) (lf 1144050653250650224) (lf 5033746499) (lf 5033746499)) (node (lf 15839297700) (lf 1044916484390240276) (lf 15839297700) (lf 15839297700)) (lf 3473755))) (node (node (node (lf 1335443) (lf 7516438535) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 9371909854331165917228) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 999883789067042828) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992432) (lf 999889287564787738) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552835723) (lf 138553498271751) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914660876304) (lf 138550545432628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832836819) (lf 7969669057857863204878) (lf 14832836819) (lf 14832836819)) (node (lf 1720444884832141422) (lf 936836688792502304) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10256777027746147745798) (lf 138550947823644) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 1135033563625603148) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558312547386998810) (lf 6789095454835348815892) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3457327) (lf 120958627594296) (lf 3457327) (lf 3457327))) (node (node (lf 53328528793629) (lf 1116991671687872542) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687948871) (lf 1130494776001740822) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 7674539171474529533974) (lf 66528037642343) (lf 66528037642343)) (lf 3539307))) (node (node (node (lf 581639) (lf 138550008913964) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 7896044228741662457902) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 8560027917512914272268) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 999902481704517658) (lf 2023635) (lf 2023635))) (node (node (lf 927820697673220230) (lf 102258473943068) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466515) (lf 8486421110491804434490) (lf 1466515) (lf 1466515)) (node (lf 48934106587207) (lf 6936696425724523053070) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040033) (lf 6936768495413189017636) (lf 2040033) (lf 2040033))) (node (node (lf 5973155865) (lf 1117005965339246620) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 9150593984532266614870) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 7674566191972782178324) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 122060556173372) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 138552155930654) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 138003608895536) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 990882088041611286) (lf 909355) (lf 909355)) (lf 3424633))) (node (node (node (lf 1384581) (lf 963872580610506759) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 138550142779438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092016033906830) (lf 990895281510252556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 999917874867535898) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715087) (lf 94564040146972) (lf 10805715087) (lf 10805715087)) (node (lf 846777897163571364) (lf 1116994970223067194) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976533143) (lf 990888684574605326) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 999913477492047908) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707979) (lf 1035951066443415580) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705583) (lf 138555109081178) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305041) (lf 999895884231999508) (lf 15101305041) (lf 15101305041)) (node (lf 3408207) (lf 999917877820325958) (lf 3408207) (lf 3408207))) (node (node (lf 15503581351) (lf 1117015860944044062) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 138004280361064) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8560117995003019984918) (lf 1941613) (lf 1941613)) (lf 9059942428)))) (node (node (node (node (lf 286727) (lf 95666571690014) (lf 286727) (lf 286727)) (node (lf 15637815465) (lf 7527109346167288709164) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 6936651388628737638412) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 6125039693076896153626) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 138552290615374) (lf 11476787339) (lf 11476787339)) (node (lf 792729753094504590) (lf 7896125296833490157620) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8265082710607389065360) (lf 5903624714399380570126) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1121531562716496056) (lf 6936804522011184791584) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013756563) (lf 98963563118620) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 963882476483821644) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 990910674807488526) (lf 16711885015) (lf 16711885015)) (node (lf 3277089) (lf 936845484885524528) (lf 3277089) (lf 3277089))) (node (node (lf 18144022454295) (lf 1144008871808172062) (lf 18144022454295) (lf 18144022454295)) (node (lf 13624729795) (lf 138003474382860) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 990906277163565076) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375457))) (node (node (node (lf 106501) (lf 16911679493) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 9371954890327439704108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 6789122472035066576908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 792718200973688858) (lf 974965) (lf 974965))) (node (node (lf 7527046280383705464964) (lf 138553901228134) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 9371954894725486215220) (lf 11879686313) (lf 11879686313)) (node (lf 14832787605) (lf 5903651735997144842254) (lf 14832787605) (lf 14832787605)) (node (lf 14093884496544902529086) (lf 1044923081460006944) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14429642899) (lf 112156226453532) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 9372062994310682837068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 7305604288900155785236) (lf 16980386013) (lf 16980386013)) (node (lf 3309873) (lf 990906279579484216) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164750401552) (lf 102260621656094) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127007486173379) (lf 138003474497562) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642281) (lf 8559982887014198624278) (lf 66528037642281) (lf 66528037642281)) (lf 3441009))) (node (node (node (lf 1630343) (lf 95665028186119) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 837765195719196718) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439695047) (lf 7674638245168773726220) (lf 122609439695047) (lf 122609439695047)) (node (lf 1728691) (lf 120956614328346) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 123151745007644) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 9371864826031473524794) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 990879888481452046) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 6936804524210208047140) (lf 3383707) (lf 3383707))) (node (node (lf 14563877015) (lf 1008923970718318620) (lf 14563877015) (lf 14563877015)) (node (lf 11658617006051033448476) (lf 138552827314262) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 193520556703776) (lf 8560009907512451268628) (lf 193520556703776) (lf 193520556703776)) (node (lf 3350935) (lf 120960238354494) (lf 3350935) (lf 3350935))) (node (node (lf 12148056227) (lf 117653784674334) (lf 12148056227) (lf 12148056227)) (node (lf 7047094345) (lf 1130511271226540092) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 999890386807996438) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3187075))) (node (node (node (lf 1646737) (lf 1008908577555300359) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 1135030263077404718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 120955674804236) (lf 62127843434569) (lf 62127843434569)) (node (lf 2089207) (lf 6493992592248802672672) (lf 2089207) (lf 2089207))) (node (node (lf 11879456909) (lf 138550008184860) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163456660) (lf 1008908578629353530) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8191327264458147414166) (lf 7674674275065304383502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195157) (lf 999895885439959078) (lf 3195157) (lf 3195157))) (node (node (lf 12483518610) (lf 1144037459110920220) (lf 12483518610) (lf 12483518610)) (node (lf 1432213954964701214) (lf 9371981940512506298464) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 123709622460577) (lf 990893083023835156) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342673) (lf 999917878491414608) (lf 3342673) (lf 3342673))) (node (node (lf 3288670247) (lf 138553900974110) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 990869992742436876) (lf 6107553867) (lf 6107553867)) (node (lf 2072813) (lf 999902481436082198) (lf 2072813) (lf 2072813)) (lf 112155286536197)))) (node (node (node (node (lf 548883) (lf 112159246352414) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 9150422824656682041388) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 6125012663782550487052) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 720660606935629850) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 16912523354) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1135019268363616308) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008921229187940496) (lf 990873291411587086) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2072827) (lf 990893083829141536) (lf 2072827) (lf 2072827))) (node (node (lf 83417800140907063963435012) (lf 918836583665713180) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 9371909871923351961676) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 6789077440436839301140) (lf 136903762043033) (lf 136903762043033)) (node (lf 3309861) (lf 999913478297354288) (lf 3309861) (lf 3309861))) (node (node (lf 34636831121431) (lf 1008901980485435422) (lf 34636831121431) (lf 34636831121431)) (node (lf 11953832472922519257092) (lf 1130491476929937422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 122060555845652) (lf 128108608413863) (lf 128108608413863)) (lf 3514795))) (node (node (node (lf 1155205) (lf 139646903238686) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 1144008871808729132) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139655) (lf 7674566187574735667212) (lf 44535523139655) (lf 44535523139655)) (node (lf 974947) (lf 6936804518712649908250) (lf 974947) (lf 974947))) (node (node (lf 43433863667727) (lf 139646433361927) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959857203) (lf 1144013269855240244) (lf 3959857203) (lf 3959857203)) (node (lf 14564237461) (lf 693632412101591054) (lf 14564237461) (lf 14564237461)) (node (lf 17114833145) (lf 990906277968871456) (lf 17114833145) (lf 17114833145))) (node (node (lf 2214797335) (lf 1117004865827602460) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648923) (lf 9150593980134220103758) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862871) (lf 999883789603913748) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227961) (lf 122060556140600) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 1116994970222805022) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 138003608764448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 720658407912374294) (lf 16712016073) (lf 16712016073)) (lf 3539313))) (node (node (node (lf 598023) (lf 837768495797583924) (lf 598023) (lf 598023)) (node (lf 103915728511117) (lf 7600977388355065577518) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439662223) (lf 6936804511016068513804) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023543) (lf 999906879751094298) (lf 2023543) (lf 2023543))) (node (node (lf 5435957263) (lf 16911679516) (lf 5435957263) (lf 5435957263)) (node (lf 93091568007182266614972436) (lf 963872580879171642) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653084887) (lf 6789140487533087719438) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260681) (lf 7674692301558441803812) (lf 3260681) (lf 3260681))) (node (node (lf 12416458905) (lf 138552827101212) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021045) (lf 1117015860944044122) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 7674584206371291693076) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342661) (lf 14899970110) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 138552827101214) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 16846127166) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 7674638250666331865110) (lf 1941675) (lf 1941675)) (lf 3383707))) (node (node (node (lf 7379454317793767374980) (lf 1116994971229945914) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1116988373153480750) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 999907978323214348) (lf 62127843418129) (lf 62127843418129)) (node (lf 2039929) (lf 990882088712699936) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 918829986595848220) (lf 14027202705) (lf 14027202705)) (node (lf 16577405079) (lf 1035930176393625658) (lf 16577405079) (lf 16577405079)) (node (lf 9076798001593970114710) (lf 7674692289463813898254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 999906880556400678) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 1144040757645852700) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685025441) (lf 9372063005305799114848) (lf 12685025441) (lf 12685025441)) (node (lf 843875) (lf 7674692292762348781588) (lf 843875) (lf 843875)) (node (lf 3490135) (lf 127558248792168) (lf 3490135) (lf 3490135))) (node (node (lf 3825541157) (lf 138555109081118) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 6124985642184786214924) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 122055857520662) (lf 16980484269) (lf 16980484269)) (lf 7516422151)))) (node (node (node (node (lf 1204359) (lf 9060433950) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 1135019267826745388) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 693631312589963276) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 999887088541499418) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000833945388945089052676) (lf 123154228707424) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688745) (lf 9371909858729212428340) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728707) (lf 6493929531958414721038) (lf 1728707) (lf 1728707)) (node (lf 16980484285) (lf 7674692299359418548256) (lf 16980484285) (lf 16980484285))) (node (node (lf 810731505810817156) (lf 1008908577555300380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 1144026463994593356) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 999881590580625428) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3391789) (lf 7674692312553558081592) (lf 3391789) (lf 3391789))) (node (node (lf 34636696870927) (lf 918833285130780702) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 138003474448404) (lf 1614019) (lf 1614019)) (node (lf 1108016365787996326) (lf 6493947550754970746902) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457383))) (node (node (node (lf 1105927) (lf 1008900883591462956) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 9150395804158429397038) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12322920480632667160590) (lf 8560009903114404757516) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 846761396502233114) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590043142) (lf 139654889193479) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12148170915) (lf 7600977394952135344186) (lf 12148170915) (lf 12148170915)) (node (lf 118761350267028) (lf 999883789201260558) (lf 118761350267028) (lf 118761350267028)) (node (lf 2089185) (lf 122060555943968) (lf 2089185) (lf 2089185))) (node (node (lf 3825410069) (lf 113255738097692) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486385306) (lf 1135043459364618318) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123160269340878) (lf 6493974571253223391252) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391803) (lf 990906279847919676) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 963882476215304222) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 138003608813606) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 990879889018322966) (lf 892971) (lf 892971)) (lf 3277173))) (node (node (node (lf 1384583) (lf 1144013269854748679) (lf 1384583) (lf 1384583)) (node (lf 130304812884133) (lf 8265069182209072152622) (lf 130304812884133) (lf 130304812884133)) (node (lf 8191291231262545068174) (lf 8560117989505461846028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800679) (lf 990906277566218266) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 837764092583575580) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 9371909862027747311674) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 990883187016384526) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 120957285416996) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 7516930076) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 1144040757645852762) (lf 16980091053) (lf 16980091053)) (node (lf 15101321377) (lf 6936768486617095995412) (lf 15101321377) (lf 15101321377)) (node (lf 3391821) (lf 8560262135479863541828) (lf 3391821) (lf 3391821))) (node (node (lf 127005338443943) (lf 136347495645214) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 120960238510160) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 828744798969462806) (lf 2056395) (lf 2056395)) (lf 3506559))) (node (node (node (lf 2885787659) (lf 1144016568994218042) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 9372062977818008420398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298454544) (lf 990910674673270796) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13872496543863466033208) (lf 999890387479085088) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812127763) (lf 95665028186140) (lf 1812127763) (lf 1812127763)) (node (lf 135252279705766) (lf 1116994970223247418) (lf 135252279705766) (lf 135252279705766)) (node (lf 53332287348761) (lf 972855590743687182) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 122060555993126) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025429) (lf 138555109081116) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515681) (lf 1144040757645934694) (lf 1515681) (lf 1515681)) (node (lf 15906414757) (lf 8560136008302017871892) (lf 15906414757) (lf 15906414757)) (lf 3293529)) (node (node (lf 7046897705) (lf 783720900679024684) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 666609714825691148) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 7674737329858134196246) (lf 8523751535) (lf 8523751535)) (lf 16912523292))))) (node (node (node (node (node (lf 548869) (lf 139647037456412) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 810742498443296812) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 999880490532110348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 122060555862038) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 138552156397644) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 9150422829054728552500) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 1044957168736731148) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712016089) (lf 7674638256163890004000) (lf 16712016089) (lf 16712016089))) (node (node (lf 10403111059) (lf 927840484519739420) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1144052856300486714) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987383320) (lf 999907978457432078) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178785) (lf 999900284157624368) (lf 3178785) (lf 3178785))) (node (node (lf 33537050976269) (lf 94565516541982) (lf 33537050976269) (lf 33537050976269)) (node (lf 5570617411) (lf 139654889193584) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 7674728321559367811092) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 1597587) (lf 9060614174) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 138550008561708) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 8559982881516640485388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510795824) (lf 990883187821690906) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552868493) (lf 138553498591328) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 1144013269855060020) (lf 11879702701) (lf 11879702701)) (node (lf 14564352197) (lf 990874390923231246) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902529086) (lf 972865486348337184) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777031044749778950) (lf 1144016568389681180) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 33539064422427) (lf 1117004865827897420) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388194831515674) (lf 6936669407425293664276) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211569) (lf 122058139222072) (lf 3211569) (lf 3211569))) (node (node (lf 10625473221738958618640) (lf 138550545121310) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98530627489893313900199942) (lf 138003608682518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 7969687076654419230742) (lf 62129454243913) (lf 62129454243913)) (lf 3285391))) (node (node (node (lf 1171591) (lf 1144008871808172039) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 837765194242801710) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606508239) (lf 999890386136907788) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023603) (lf 8560136011600552755226) (lf 2023603) (lf 2023603))) (node (node (lf 7600842263877932630150) (lf 112155286552604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 918836586081779770) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 720654009865863182) (lf 48934106488855) (lf 48934106488855)) (node (lf 139654890193120) (lf 792723698531827748) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 10268893333) (lf 138552290164764) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 9371954913417183887446) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287299617) (lf 7969714097152671875092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309885) (lf 1044957171957956668) (lf 3309885) (lf 3309885))) (node (node (lf 88253503491431971867082756) (lf 1144026463994478622) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 1130506872911527992) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 999889287296352278) (lf 811083) (lf 811083)) (lf 3449251))) (node (node (node (lf 1646725) (lf 963872583899070522) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1144009971320176686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 999902480764993548) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 122060555894810) (lf 2040055) (lf 2040055))) (node (node (lf 11879456911) (lf 1035922479140667420) (lf 11879456911) (lf 11879456911)) (node (lf 846777897163571348) (lf 138550948085818) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804653068439) (lf 999895883829346318) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 999917875538624548) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 123152819290140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 1144050653250650202) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890896033) (lf 6936804515414115024916) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440975) (lf 122060556255302) (lf 3440975) (lf 3440975))) (node (node (lf 8486285992611741450374) (lf 138553498271774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 5682236762817187397644) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 846759197478977558) (lf 7584194637) (lf 7584194637)) (lf 94560953008135)))) (node (node (node (node (lf 548871) (lf 98965106622494) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 7896044227642150830124) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 990874390789013516) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 6493974574551758274586) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 138552827486294) (lf 13624270987) (lf 13624270987)) (node (lf 1071953480082866342) (lf 918833286070501428) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 941365585509941392) (lf 6493920524759159963662) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 828750296527601696) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 1116991671687872540) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262794264) (lf 963882477960216652) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14564384921) (lf 999917874062229518) (lf 14564384921) (lf 14564384921)) (node (lf 3178789) (lf 122057602351152) (lf 3178789) (lf 3178789))) (node (node (lf 18144022454287) (lf 837765192095219742) (lf 18144022454287) (lf 18144022454287)) (node (lf 14161600707) (lf 138003608600588) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 999913476418306068) (lf 131407277777095) (lf 131407277777095)) (lf 3408225))) (node (node (node (lf 172037) (lf 16912523294) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1035922479812231212) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 6936696424625011425292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 7674638252865355120666) (lf 958563) (lf 958563))) (node (node (lf 918828891447050372) (lf 136348368306288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 1035926877858742324) (lf 11879686289) (lf 11879686289)) (node (lf 14161584277) (lf 6493947546356924235790) (lf 14161584277) (lf 14161584277)) (node (lf 17114783967) (lf 990899680899006496) (lf 17114783967) (lf 17114783967))) (node (node (lf 963853893275631750) (lf 1008918473160097820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 1144052857508446284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 7674539170375017906196) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 999913478834225208) (lf 3424565) (lf 3424565))) (node (node (lf 15100813465) (lf 1008908577555300382) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 138003608715290) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016103) (lf 6493974572352735019030) (lf 16712016103) (lf 16712016103)) (lf 3457393))) (node (node (node (lf 139271) (lf 138550142418949) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 9150422825756193669166) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 7969786150348663422988) (lf 113813078204559) (lf 113813078204559)) (node (lf 137455463973042) (lf 122056125956122) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 1140973581) (lf 126450682544156) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 8265069188806141919290) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 999887087736193038) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 7674674287159932289060) (lf 3178761) (lf 3178761))) (node (node (lf 10805780629) (lf 1035945568885194780) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 1144031961552912470) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 6493992585651732906004) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 122059749982270) (lf 3547567) (lf 3547567))) (node (node (lf 11611218085) (lf 1008923970718318622) (lf 11611218085) (lf 11611218085)) (node (lf 7047159881) (lf 1130522266342981692) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 6789194535126662774806) (lf 1958125) (lf 1958125)) (lf 3219847))) (node (node (node (lf 1384601) (lf 1008908580172857402) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 9371954891426951331886) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 122055186432012) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 6789140497428692369440) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 1144008871808172060) (lf 14026940557) (lf 14026940557)) (node (lf 12416606375) (lf 9150593969139103825978) (lf 12416606375) (lf 12416606375)) (node (lf 9076798002144061571222) (lf 999900281875922958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277077) (lf 999902482509824038) (lf 3277077) (lf 3277077))) (node (node (lf 12483518602) (lf 126451354222620) (lf 12483518602) (lf 12483518602)) (node (lf 1432213954964602910) (lf 138553498402912) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101272225) (lf 999900282278576148) (lf 15101272225) (lf 15101272225)) (node (lf 3359063) (lf 8560262142076933308496) (lf 3359063) (lf 3359063))) (node (node (lf 3825541159) (lf 1144040757645852702) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 5682263784414951669772) (lf 13893214411) (lf 13893214411)) (node (lf 1941709) (lf 936831191234363414) (lf 1941709) (lf 1941709)) (lf 112155286536199)))) (node (node (node (node (lf 1138821) (lf 113258757996574) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 1135009372221947948) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 6493947545257412608012) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 7674566195271317061658) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 139646433181703) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9371864822732938641460) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 999880490666328078) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 999900283083882528) (lf 2089211) (lf 2089211))) (node (node (lf 10182728842672787832836) (lf 927843783054671900) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515689) (lf 1008918473160212556) (lf 1515689) (lf 1515689)) (node (lf 15101272217) (lf 6936651393026784149524) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 990910677089189936) (lf 3162407) (lf 3162407))) (node (node (lf 34636831121423) (lf 95665028186142) (lf 34636831121423) (lf 34636831121423)) (node (lf 1459205866317692932) (lf 138003474399246) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407143297191) (lf 1044956069761974292) (lf 131407143297191) (lf 131407143297191)) (lf 3359079))) (node (node (node (lf 1220741) (lf 139646432690183) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 1135043457082916908) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 7969714092754625363980) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 828746997992718362) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 138555109187704) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3557187619) (lf 1135043457619787828) (lf 3557187619) (lf 3557187619)) (node (lf 14832672917) (lf 7674539167076483022862) (lf 14832672917) (lf 14832672917)) (node (lf 17114833121) (lf 999913477223612448) (lf 17114833121) (lf 17114833121))) (node (node (lf 3825410071) (lf 138552155930652) (lf 3825410071) (lf 3825410071)) (node (lf 103916399583387) (lf 9371954909019137376334) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862863) (lf 8559982885914686996500) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277113) (lf 936852081955291196) (lf 3277113) (lf 3277113))) (node (node (lf 11208532131) (lf 138550947823646) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 936838889090973732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129196200) (lf 7305631311597431685142) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391859))) (node (node (node (lf 79791760605869320014184452) (lf 98962086723591) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 8265060175009817395246) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 7674674273965792755724) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523817079) (lf 990900780007997466) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 139646432690204) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 8265105217603160948794) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 7674584203072756809742) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293449) (lf 990895283120865316) (lf 3293449) (lf 3293449))) (node (node (lf 14563942553) (lf 1144031961552699420) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021037) (lf 1144037459110920282) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321433) (lf 990882087907393556) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 127558247841854) (lf 3260743) (lf 3260743))) (node (node (lf 10846892702916925472774) (lf 1144031961552699422) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 16846143550) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 990888685111476246) (lf 2056431) (lf 2056431)) (lf 3408255))) (node (node (node (lf 1138699) (lf 138550948438074) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 138550142959662) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192777) (lf 7969930265536739541004) (lf 62128917192777) (lf 62128917192777)) (node (lf 66527500640313) (lf 999889287967440928) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1204243) (lf 95663551791132) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 9150620990736868098106) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 990895281644470286) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 999907980068044838) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 136347495825436) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548465) (lf 1144052858850623584) (lf 1548465) (lf 1548465)) (node (lf 15906709701) (lf 7969840197942238478356) (lf 15906709701) (lf 15906709701)) (lf 3178841)) (node (node (lf 7046766629) (lf 1144050653250650142) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 6493920523659648335884) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 1044917583901868054) (lf 15906480301) (lf 15906480301)) (lf 9060614172)))) (node (node (node (node (lf 1204363) (lf 123154362794014) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 9371864818334892130348) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629957) (lf 7674539165976971395084) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 8560009910810986151962) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017446539126980612) (lf 123154362925152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688721) (lf 1008905279020679220) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728659) (lf 6936651389728249266190) (lf 1728659) (lf 1728659)) (node (lf 16980353213) (lf 7969840204539308245024) (lf 16980353213) (lf 16980353213))) (node (node (lf 1237015) (lf 1035930175722176540) (lf 1237015) (lf 1237015)) (node (lf 136901614280873) (lf 9150593979034708475980) (lf 136901614280873) (lf 136901614280873)) (node (lf 50033349713947) (lf 5903651739295679725588) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 990895284463042616) (lf 3457325) (lf 3457325))) (node (node (lf 34636696838159) (lf 98962086723614) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646789) (lf 138003608666132) (lf 1646789) (lf 1646789)) (node (lf 1108013067185733798) (lf 6789095455934860443670) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359083))) (node (node (node (lf 122887) (lf 1035922479140667399) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1135006073821233198) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945547) (lf 6936714439023520940044) (lf 122609573945547) (lf 122609573945547)) (node (lf 679987) (lf 7674692296060883664922) (lf 679987) (lf 679987))) (node (node (lf 113811198713999) (lf 94560953024540) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170899) (lf 7896125300132025040954) (lf 12148170899) (lf 12148170899)) (node (lf 120960373522580) (lf 8559982882616152113166) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980582625) (lf 1044956070567280672) (lf 16980582625) (lf 16980582625))) (node (node (lf 5972893717) (lf 1008919572671741980) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1144052857642664014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139653010940118) (lf 6789122476433113088020) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440955) (lf 999913479102660668) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 112156226453534) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 936845486160740400) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 999887088273063958) (lf 909411) (lf 909411)) (lf 3252619))) (node (node (node (lf 1646727) (lf 1144013270459334708) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 1135020367472607278) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781587041621250719886) (lf 846753699920838668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800663) (lf 999913476820959258) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 918828887084204060) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 1008908577555562554) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 6789194530728616263694) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 122056797044772) (lf 3260685) (lf 3260685))) (node (node (lf 50029859676187) (lf 136347495645212) (lf 50029859676187) (lf 50029859676187)) (node (lf 139100905971885) (lf 136347495825498) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890961617) (lf 792714902438805524) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457357) (lf 990906280519008326) (lf 3457357) (lf 3457357))) (node (node (lf 11745419427) (lf 16912171038) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 138003609157712) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 7674674279463350894614) (lf 2056363) (lf 2056363)) (lf 3539327))) (node (node (node (lf 5033271307) (lf 1008918473160097799) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 1144052855495180334) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573325) (lf 999917873928011788) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130793) (lf 8560036935707285307424) (lf 16712130793) (lf 16712130793))) (node (node (lf 10134659219) (lf 1116988373152940060) (lf 10134659219) (lf 10134659219)) (node (lf 135252279705750) (lf 138550948266042) (lf 135252279705750) (lf 135252279705750)) (node (lf 66526963769417) (lf 120955809021966) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162395) (lf 1044957170481561638) (lf 3162395) (lf 3162395))) (node (node (lf 33537051025421) (lf 1144050653250650140) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 1135043460975231078) (lf 1450145) (lf 1450145)) (node (lf 15839592644) (lf 936830091722735636) (lf 15839592644) (lf 15839592644)) (lf 3359067)) (node (node (lf 11342766245) (lf 9150368781461153497132) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 7231790286609372577804) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 999907978994302998) (lf 7584211023) (lf 7584211023)) (lf 16911663111))))) (node (node (node (node (node (lf 90119) (lf 94560953024519) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 9150395803058917769260) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 8559955859918876213260) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735119) (lf 1044957169407819798) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 138552155930631) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 1135009372758818868) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556881) (lf 5534689832924518449166) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712016057) (lf 990888685782564896) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013723795) (lf 963869282075574300) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 927853679464792140) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101272279) (lf 990906276760911886) (lf 15101272279) (lf 15101272279)) (node (lf 3211553) (lf 990895283926171696) (lf 3211553) (lf 3211553))) (node (node (lf 10478020867438799962132) (lf 1116987273641295902) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13356277955) (lf 1144052860461236344) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 990900779605344276) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539291))) (node (node (node (lf 1597603) (lf 136347495153671) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1144008871808548908) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 6125039685380314759180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488242360368) (lf 999890387076431898) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 774698310208405636) (lf 1144037459110920199) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702697) (lf 1008905280094470196) (lf 11879702697) (lf 11879702697)) (node (lf 14564352149) (lf 999881590177972238) (lf 14564352149) (lf 14564352149)) (node (lf 1720444884832141374) (lf 120957016981536) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10268893331) (lf 927853678659469340) (lf 10268893331) (lf 10268893331)) (node (lf 34638576050203) (lf 138552156225612) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 693635710636474388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244337) (lf 1044936275599540280) (lf 3244337) (lf 3244337))) (node (node (lf 87046200935750735069642768) (lf 1144013269854748702) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393167559) (lf 1130491477735243802) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243881) (lf 990876590483390486) (lf 62129454243881) (lf 62129454243881)) (lf 3375473))) (node (node (node (lf 1237127) (lf 1008901980485435399) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 8264979110216524578862) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945487) (lf 6936768482219049484300) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056403) (lf 936833390257618970) (lf 2056403) (lf 2056403))) (node (node (lf 927837190414786694) (lf 113254932398108) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824083) (lf 9150503897146556252218) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788998) (lf 7674566188674247294990) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3416479) (lf 990888686051000356) (lf 3416479) (lf 3416479))) (node (node (lf 10805780631) (lf 1144027563506122780) (lf 10805780631) (lf 10805780631)) (node (lf 33539064438813) (lf 1135033564296691798) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556769360) (lf 990879888884105236) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162431) (lf 122058944577598) (lf 3162431) (lf 3162431))) (node (node (lf 99517413499043) (lf 1008919572671741982) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 138003608961080) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 8560027923010472411158) (lf 811051) (lf 811051)) (lf 3473785))) (node (node (node (lf 1253521) (lf 102260621656071) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 1008901981559586862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 8560136003903971360780) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 1044956070164627482) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940559) (lf 94565516541980) (lf 14026940559) (lf 14026940559)) (node (lf 828761849185206420) (lf 1144016568389943354) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 6936804512115580141582) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 122060555976740) (lf 3293455) (lf 3293455))) (node (node (lf 102264984453258) (lf 1117015860944044060) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216607263) (lf 139654889193562) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101304993) (lf 7674674278363839266836) (lf 15101304993) (lf 15101304993)) (node (lf 3457359) (lf 1044957172629045318) (lf 3457359) (lf 3457359))) (node (node (lf 1384489) (lf 1144037459110920222) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 5903597691702104670220) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 7674692293861860409366) (lf 7584194605) (lf 7584194605)) (lf 95666437472284)))) (node (node (node (node (lf 548875) (lf 102258473943047) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 8264979109117012951084) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 999881590043754508) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 6789122479731647971354) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 123151745499143) (lf 11476885643) (lf 11476885643)) (node (lf 1071953480082866318) (lf 8265060178308352278580) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1008921229322190992) (lf 666610814337318926) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 7674674284960909033504) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 138550545121308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 9150548943038434689100) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 122060555796494) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195173) (lf 999907980739133488) (lf 3195173) (lf 3195173))) (node (node (lf 34636831121435) (lf 918829986595848222) (lf 34636831121435) (lf 34636831121435)) (node (lf 945866985711370435) (lf 1130485979371716622) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407277777063) (lf 990910675210141716) (lf 131407277777063) (lf 131407277777063)) (lf 3473761))) (node (node (node (lf 303109) (lf 16911679495) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 1116987273641852972) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 720652910354235404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 990888685379911706) (lf 958547) (lf 958547))) (node (node (lf 918828891648401540) (lf 136348502524016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 1116991671688364084) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832836805) (lf 6789095451536813932558) (lf 14832836805) (lf 14832836805)) (node (lf 17114718431) (lf 990900780410650656) (lf 17114718431) (lf 17114718431))) (node (node (lf 1253401) (lf 1035940071326973980) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 113257214591054) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553499295948) (lf 7969687075554907602964) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178809) (lf 990910677626060856) (lf 3178809) (lf 3178809))) (node (node (lf 15100813457) (lf 1035930175722176542) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 1130506871300915232) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257833) (lf 6789122477532624715798) (lf 15638257833) (lf 15638257833)) (lf 3482023))) (node (node (node (lf 204807) (lf 138550143131694) (lf 204807) (lf 204807)) (node (lf 97318390243469) (lf 1135009372356165678) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 990888684440387596) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 1044919782925123610) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731791) (lf 7516438556) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 927843785336537146) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 8560009904213916385294) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 990893084097576996) (lf 3211529) (lf 3211529))) (node (node (lf 12416393365) (lf 117655261069340) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 1135043459901489238) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212121) (lf 6936714443421567451156) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195205) (lf 120960775290942) (lf 3195205) (lf 3195205))) (node (node (lf 12148121765) (lf 117655261069342) (lf 12148121765) (lf 12148121765)) (node (lf 13490512069) (lf 138003474776124) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 6936768487716607623190) (lf 2056429) (lf 2056429)) (lf 3416479))) (node (node (node (lf 1646745) (lf 102262098051079) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 1035923579323858990) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 1044912086343729164) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023655) (lf 6936714450018637217824) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 810743593928343580) (lf 11879587985) (lf 11879587985)) (node (lf 12416606359) (lf 1135030263882711098) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 8560117990604973473806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293461) (lf 120957419634726) (lf 3293461) (lf 3293461))) (node (node (lf 102264984453258) (lf 1117019159478976540) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685090977) (lf 1144037459111051360) (lf 12685090977) (lf 12685090977)) (node (lf 15101206689) (lf 846758097967349780) (lf 15101206689) (lf 15101206689)) (node (lf 3424599) (lf 122060556337232) (lf 3424599) (lf 3424599))) (node (node (lf 7046766631) (lf 16912351262) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 5903624713299868942348) (lf 13758980291) (lf 13758980291)) (node (lf 1941677) (lf 972859988790198294) (lf 1941677) (lf 1941677)) (lf 112159246352412)))) (node (node (node (node (lf 1204357) (lf 117656804573214) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 9371783753541599313964) (lf 3959775243) (lf 3959775243)) (node (lf 130306960662733) (lf 6789095450437302304780) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040714415) (lf 7969714100451206758426) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217805837) (lf 139647037456474) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365777) (lf 8265069185507607035956) (lf 26941189365777) (lf 26941189365777)) (node (lf 6107619411) (lf 5682272792713718054926) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 8560118000500578123808) (lf 2056379) (lf 2056379))) (node (node (lf 12147925139) (lf 963872580610506780) (lf 12147925139) (lf 12147925139)) (node (lf 1515673) (lf 112157702963276) (lf 1515673) (lf 1515673)) (node (lf 16711885001) (lf 675621312126959636) (lf 16711885001) (lf 16711885001)) (node (lf 3309863) (lf 999917876343930928) (lf 3309863) (lf 3309863))) (node (node (lf 17044242358287) (lf 1116988373152940062) (lf 17044242358287) (lf 17044242358287)) (node (lf 13758931139) (lf 138003608616974) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 1044957169273602068) (lf 135805189808295) (lf 135805189808295)) (lf 3408231))) (node (node (node (lf 1351813) (lf 139647037456414) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 9372062976718496792620) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551622) (lf 990879888347234316) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974899) (lf 990893083426488346) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 139654889193477) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482931) (lf 9372062981116543303732) (lf 1482931) (lf 1482931)) (node (lf 120960776290500) (lf 7969687072256372719630) (lf 120960776290500) (lf 120960776290500)) (node (lf 2089213) (lf 990910676015448096) (lf 2089213) (lf 2089213))) (node (node (lf 5972893719) (lf 1144026463994478620) (lf 5972893719) (lf 5972893719)) (node (lf 1126003273486450858) (lf 1117005965339525198) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202699579599) (lf 6051252713483388846100) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309881) (lf 120958896029756) (lf 3309881) (lf 3309881))) (node (node (lf 11476967587) (lf 1144016568389681182) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 936838890701586468) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 7674566193072293806102) (lf 909421) (lf 909421)) (lf 3424627))) (node (node (node (lf 1187975) (lf 1116991672695062580) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 1135019267960963118) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491791) (lf 990893082486964236) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121147495) (lf 999907979262738458) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 783720896249823260) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 963872582355566650) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 999889286759481358) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326217) (lf 999902482375606308) (lf 3326217) (lf 3326217))) (node (node (lf 14564139161) (lf 123151745499164) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 126451354222682) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 8560027921910960783380) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 7969930296323065118788) (lf 3342663) (lf 3342663))) (node (node (lf 10847144904496058220550) (lf 123151745499166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 138003609059396) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 999895884366217238) (lf 1958091) (lf 1958091)) (lf 3441023))) (node (node (node (lf 1006739467) (lf 138550948454458) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743823) (lf 1144009971320356910) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192721) (lf 990906276626694156) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872496543863466164312) (lf 6789149504627947126816) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 1008901980485435420) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 1135033562417643578) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348809) (lf 999902480899211278) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 999913477626265638) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477275) (lf 16912351260) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548449) (lf 1117019159479058534) (lf 1548449) (lf 1548449)) (node (lf 15906709669) (lf 990895282047123476) (lf 15906709669) (lf 15906709669)) (lf 3227993)) (node (node (lf 3825606697) (lf 139654889193502) (lf 3825606697) (lf 3825606697)) (node (lf 927853687049044106) (lf 6789068428839538032652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 7674728322658879438870) (lf 1957999) (lf 1957999)) (lf 136348502523932)))) (node (node (node (node (lf 1335435) (lf 126450682544135) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 963864884297777196) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 7969687071156861091852) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 6936714446720102334490) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017453136398098436) (lf 138553498271749) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11215841098488869093392) (lf 98963563429940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 675618013592076302) (lf 14430134467) (lf 14430134467)) (node (lf 1139548160517701820) (lf 990895282852429856) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10256524826167014998022) (lf 102262098051100) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136901614280857) (lf 9371954907919625748556) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558312547387064394) (lf 6125012668180596998164) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3522861) (lf 999902483717783608) (lf 3522861) (lf 3522861))) (node (node (lf 10551816850933027127310) (lf 1008905279020367902) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1679557) (lf 1130488178931875862) (lf 1679557) (lf 1679557)) (node (lf 1108016365720617126) (lf 6936669408524805292054) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391851))) (node (node (node (lf 188423) (lf 94565516541959) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 7527109347266800336942) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 990882087370522636) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395718072385586) (lf 7969840201240773361690) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198697611) (lf 95660598870044) (lf 113811198697611) (lf 113811198697611)) (node (lf 1532083) (lf 918836584605384762) (lf 1532083) (lf 1532083)) (node (lf 120960776175764) (lf 6493974567954688507918) (lf 120960776175764) (lf 120960776175764)) (node (lf 2072825) (lf 1044957170078908448) (lf 2072825) (lf 2072825))) (node (node (lf 3825475609) (lf 1035941170838618140) (lf 3825475609) (lf 3825475609)) (node (lf 1126002723126591642) (lf 117655261102166) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940110) (lf 6936696429023057936404) (lf 139653010940110) (lf 139653010940110)) (node (lf 3473723) (lf 990910677894496316) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 1008918473160097822) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 936845487771353136) (lf 5436416071) (lf 5436416071)) (node (lf 1007727) (lf 8560009908611962896406) (lf 1007727) (lf 1007727)) (lf 3375481))) (node (node (node (lf 1187973) (lf 918836587625283642) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 1135024765519183918) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 7674692288364302270476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798679) (lf 8560226083593100328986) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 927836086473162780) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 1035930175722438714) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 6936768483318561112078) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 999907979933827108) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 16912171036) (lf 50031738724379) (lf 50031738724379)) (node (lf 1135011022429913260) (lf 16912351322) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305049) (lf 7674638249566820237332) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 999913479773749318) (lf 3490125) (lf 3490125))) (node (node (lf 127005338427555) (lf 139646433181726) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 138003609223256) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 990893083158052886) (lf 1663147) (lf 1663147)) (lf 9059942405))) (node (node (node (lf 1812062219) (lf 1008918475777507404) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 7527109350565335220276) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858316945) (lf 8560262104693537964044) (lf 114912858316945) (lf 114912858316945)) (node (lf 16712130777) (lf 6789194540624220913696) (lf 16712130777) (lf 16712130777))) (node (node (lf 10403094675) (lf 138550142418972) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 1144016568390123578) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769369) (lf 122055320649742) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375389) (lf 6936804530807277813808) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 139654889193500) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366442483872) (lf 1144052859253276774) (lf 103366442483872) (lf 103366442483872)) (node (lf 15839592612) (lf 120956211675156) (lf 15839592612) (lf 15839592612)) (lf 3391835)) (node (node (lf 11879653543) (lf 1135002775152082988) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 7674512144379207122956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584210991) (lf 990906277297782806) (lf 7584210991) (lf 7584210991)) (lf 16912539676))))) (node (node (node (node (node (lf 155655) (lf 95660598870023) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 1135006073687015468) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 5903633720499123699724) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 6051252716781923729434) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 1144026464598868044) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 7600977391653600460852) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229322191048) (lf 5682263785514463297550) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16711884985) (lf 999895885037305888) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161207443) (lf 98962086723612) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423310975000) (lf 1135020369485873228) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 999913476015652878) (lf 14564384969) (lf 14564384969)) (node (lf 3244321) (lf 999902483180912688) (lf 3244321) (lf 3244321))) (node (node (lf 10478020865789331144716) (lf 138550008184862) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624713411) (lf 1130506869958737932) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 999907978860085268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 136348502523934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1135030262943186988) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 6493974566855176880140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312604388730732592) (lf 6936768489915630878746) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 918813498284261508) (lf 1144037459715145824) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702673) (lf 1135030263480057908) (lf 11879702673) (lf 11879702673)) (node (lf 14832787653) (lf 8559964868217642598414) (lf 14832787653) (lf 14832787653)) (node (lf 1720444884832075838) (lf 122056528609312) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14429659287) (lf 963882476215304220) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 1135043459230400588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 7231817312605183361044) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 999907981276004408) (lf 3260721) (lf 3260721))) (node (node (lf 10625756950164884619280) (lf 918836583665713182) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 118211393151171) (lf 1130506870898262042) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642313) (lf 999883789738131478) (lf 66528037642313) (lf 66528037642313)) (lf 3408241))) (node (node (node (lf 1368199) (lf 1008901983103090734) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 8486340039101441851438) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 792710504392294412) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056371) (lf 972862187813453850) (lf 2056371) (lf 2056371))) (node (node (lf 927837190347636870) (lf 6040043548) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482805) (lf 1135019268766269498) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 7969714093854136991758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 999895885305741348) (lf 3514795) (lf 3514795))) (node (node (lf 12416393367) (lf 117653784674332) (lf 12416393367) (lf 12416393367)) (node (lf 33538661785629) (lf 1117010363386036310) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769312) (lf 999887088138846228) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244351) (lf 122059078811710) (lf 3244351) (lf 3244351))) (node (node (lf 11611185315) (lf 138552290164766) (lf 11611185315) (lf 11611185315)) (node (lf 5973352521) (lf 138001326260284) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7305658333195195957270) (lf 614443) (lf 614443)) (lf 3506553))) (node (node (node (lf 1384593) (lf 102263641817146) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 9150593962542034059310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 936825693676224524) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783959) (lf 1044957169676255258) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715085) (lf 1116987273641295900) (lf 10805715085) (lf 10805715085)) (node (lf 846776247694688404) (lf 8486511182484352008250) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061571270) (lf 828740400922951694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178773) (lf 990888686185218086) (lf 3178773) (lf 3178773))) (node (node (lf 10403070090) (lf 138553498271772) (lf 10403070090) (lf 10403070090)) (node (lf 1432213954964701230) (lf 9150621011627589025888) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15101272273) (lf 7969822183543728963604) (lf 15101272273) (lf 15101272273)) (node (lf 3244369) (lf 990910679236673616) (lf 3244369) (lf 3244369))) (node (node (lf 2751782949) (lf 126451354222622) (lf 2751782949) (lf 2751782949)) (node (lf 5167996939) (lf 6493893502061884063756) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 990895282181341206) (lf 7315497005) (lf 7315497005)) (lf 95666571690012)))) (node (node (node (node (lf 286739) (lf 102263641554974) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 837764096207568940) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 5903651734897633214476) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 6936696432321592819738) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 123154362794074) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082833550) (lf 9150503893848021368884) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229322158224) (lf 7674512145478718750734) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 7969822190140798730272) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 1144013269854748700) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 1135024767532449868) (lf 1515701) (lf 1515701)) (node (lf 136903762043081) (lf 5903633724897170210836) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227941) (lf 990906279042613296) (lf 3227941) (lf 3227941))) (node (node (lf 18144022421519) (lf 95663551791134) (lf 18144022421519) (lf 18144022421519)) (node (lf 1613893) (lf 1130488178395004942) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 999917874464882708) (lf 135805324288199) (lf 135805324288199)) (lf 3490145))) (node (node (node (lf 565253) (lf 16912539678) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 138550008741932) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 7231844329804901122060) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 999895884634652698) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 16912523376) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 138550545612852) (lf 1466419) (lf 1466419)) (node (lf 14832836757) (lf 6936669404126758780942) (lf 14832836757) (lf 14832836757)) (node (lf 1148555360443678942) (lf 999907979665391648) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1677910037) (lf 112157702848540) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 138552290263118) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025162959) (lf 990876590349172756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211577) (lf 999917876880801848) (lf 3211577) (lf 3211577))) (node (node (lf 123156108083344) (lf 102262098051102) (lf 123156108083344) (lf 123156108083344)) (node (lf 7896134315035445444742) (lf 138003474546720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 6936696430122569564182) (lf 136904835915977) (lf 136904835915977)) (lf 3506545))) (node (node (node (lf 335879) (lf 138550142418951) (lf 335879) (lf 335879)) (node (lf 130304007577765) (lf 9371783754641110941742) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606491847) (lf 999895883695128588) (lf 131406606491847) (lf 131406606491847)) (node (lf 204517216788532) (lf 990899680496353306) (lf 204517216788532) (lf 204517216788532))) (node (node (lf 3288473615) (lf 136347495153692) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 1135020368277913658) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 6493992582353198022670) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 999900283352317988) (lf 3227913) (lf 3227913))) (node (node (lf 14563877013) (lf 1117010363385823260) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 1144052858179534934) (lf 16980091067) (lf 16980091067)) (node (lf 15101321437) (lf 7231862348601457147924) (lf 15101321437) (lf 15101321437)) (node (lf 3260741) (lf 122060286918718) (lf 3260741) (lf 3260741))) (node (node (lf 6641602578041397330052) (lf 1117010363385823262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 138003608993852) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 792716001950433302) (lf 1941707) (lf 1941707)) (lf 3359103))) (node (node (node (lf 1646761) (lf 102263641997370) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 1135033561612337198) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 990900779068473356) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023639) (lf 7674584212968361459744) (lf 2023639) (lf 2023639))) (node (node (lf 14027071633) (lf 837765192095219740) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 9371954898024021098554) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061472918) (lf 846754799432466446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326229) (lf 122056931262502) (lf 3326229) (lf 3326229))) (node (node (lf 102264984453258) (lf 138553900974108) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548473) (lf 1135043460572577888) (lf 1548473) (lf 1548473)) (node (lf 8302034753247350751392) (lf 7231970434992514236436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473751) (lf 122060556402776) (lf 3473751) (lf 3473751))) (node (node (lf 3288670245) (lf 139646433361950) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 6051198665889813790732) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 120956345892886) (lf 16980484301) (lf 16980484301)) (lf 9060433948)))) (node (node (node (node (lf 1138823) (lf 6040043527) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 7896125292435443646508) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 6936669403027247153164) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 990879889286758426) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 80999653353768227677749252) (lf 1035951068658057312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 1135020367875260468) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761491) (lf 5903633721598635327502) (lf 1761491) (lf 1761491)) (node (lf 16980484317) (lf 846764695037116448) (lf 16980484317) (lf 16980484317))) (node (node (lf 12147957909) (lf 102260621656092) (lf 12147957909) (lf 12147957909)) (node (lf 2039993) (lf 138552156045388) (lf 2039993) (lf 2039993)) (node (lf 16711884953) (lf 7674521155976508391444) (lf 16711884953) (lf 16711884953)) (node (lf 3375405) (lf 122060556075056) (lf 3375405) (lf 3375405))) (node (node (lf 34636696870935) (lf 138550142418974) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758931139) (lf 1130491477332590612) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365787996358) (lf 5903651740395191353366) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3424615))) (node (node (node (lf 1613957) (lf 918828887084204039) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 1144052855360962604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551566) (lf 999887087601975308) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811091) (lf 999900282681229338) (lf 811091) (lf 811091))) (node (node (lf 81605370723237347941498886) (lf 139654889250942) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 1144052855897833524) (lf 12550840499) (lf 12550840499)) (node (lf 120960776290452) (lf 990876589946519566) (lf 120960776290452) (lf 120960776290452)) (node (lf 2089209) (lf 999917875270189088) (lf 2089209) (lf 2089209))) (node (node (lf 2214797333) (lf 963883575726948380) (lf 2214797333) (lf 2214797333)) (node (lf 1126003273486450842) (lf 138552290443342) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621446862) (lf 6125039689778361270292) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3359035) (lf 122058407657532) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 927853678659469342) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 1130506871703568422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 7969714098252183502870) (lf 893003) (lf 893003)) (lf 3195253))) (node (node (node (lf 1253511) (lf 138550545784884) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 9371864819434403758126) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 999900281741705228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 8560181047596826542106) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 810742494416699420) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 1135024766324490298) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 8560027918612425900046) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 936838887815757860) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 126450683035676) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 138553900974170) (lf 16980091061) (lf 16980091061)) (node (lf 123710025113761) (lf 6789194534027151147028) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375437) (lf 8560226106682844512324) (lf 3375437) (lf 3375437))) (node (node (lf 11745435815) (lf 7516930078) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 138003609075782) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 6936804516513626652694) (lf 1958059) (lf 1958059)) (lf 3473791))) (node (node (node (lf 1812045835) (lf 1144016568389681159) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 1135043457217134638) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 999913475881435148) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543863466164280) (lf 990883188224344096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111379) (lf 1035923578652311580) (lf 1812111379) (lf 1812111379)) (node (lf 101167016493206) (lf 9371981919621785370682) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526963769431) (lf 936826793187852302) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 999917875672842278) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 139646433361948) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 138553901056102) (lf 1515697) (lf 1515697)) (node (lf 15637979301) (lf 999902481301864468) (lf 15637979301) (lf 15637979301)) (lf 3277145)) (node (node (lf 7046832169) (lf 6641611587432091074604) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 6936642381429482881036) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 999906879482658838) (lf 7584211047) (lf 7584211047)) (lf 16911663109)))) (node (node (node (node (lf 1597579) (lf 126452897726494) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 963864885774172204) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 990876589812301836) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 990882088310046746) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112709673787531) (lf 138553498574944) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124826914795094032) (lf 1116991671688183860) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 7674521152677973508110) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 999902482107170848) (lf 2089087) (lf 2089087))) (node (node (lf 84023517438318590189256710) (lf 1116994970222805020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 1035940071998275660) (lf 1531963) (lf 1531963)) (node (lf 1558312547387064346) (lf 6493947549655459119124) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3359023) (lf 936849882932035640) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 98963563118622) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1130491477466808342) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 693636810148102166) (lf 1908841) (lf 1908841)) (lf 3457387))) (node (node (node (lf 319495) (lf 1116987273641295879) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 7600896323561772761134) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945543) (lf 999889286625263628) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056439) (lf 990895282449776666) (lf 2056439) (lf 2056439))) (node (node (lf 783705509597364358) (lf 98959536406556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466531) (lf 8265060181606887161914) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 6789122473134578204686) (lf 1761367) (lf 1761367)) (node (lf 2072801) (lf 6789194542823244169252) (lf 2072801) (lf 2072801))) (node (node (lf 5972959257) (lf 113257214492700) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 1144031961552732246) (lf 1548349) (lf 1548349)) (node (lf 139652943757518) (lf 720657308400746516) (lf 139652943757518) (lf 139652943757518)) (node (lf 3506491) (lf 999917877149237308) (lf 3506491) (lf 3506491))) (node (node (lf 801734203301724323) (lf 1117004865827602462) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 5973286983) (lf 138003474677808) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 6789140491931134230550) (lf 909387) (lf 909387)) (lf 3408249))) (node (node (node (lf 1253509) (lf 927843786880041018) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 9371909855430677545006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 7969840193544191967244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130791) (lf 990910675612794906) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 963864884028997660) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 102262098313274) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 792711603903922190) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 990906278237306916) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 139646433181724) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576082975) (lf 139646433362010) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890961569) (lf 990888684977258516) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359055) (lf 990910678565584966) (lf 3359055) (lf 3359055))) (node (node (lf 15503515811) (lf 123152819290142) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 16846143708) (lf 15638143177) (lf 15638143177)) (node (lf 1126030764565676202) (lf 999900282412793878) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 98964972404743))) (node (node (node (lf 9597722763) (lf 112157702848519) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 837768492777685044) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573321) (lf 122060555780108) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130745) (lf 6936768493214165762080) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013707411) (lf 1144009971319816220) (lf 12013707411) (lf 12013707411)) (node (lf 135252279607446) (lf 1135043458022441018) (lf 135252279607446) (lf 135252279607446)) (node (lf 12691792317210438467608) (lf 1044913185855356942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3522845) (lf 828759092620623920) (lf 3522845) (lf 3522845))) (node (node (lf 33537319477269) (lf 963864884028997662) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 138555109081200) (lf 4765294659) (lf 4765294659)) (node (lf 15570862244) (lf 122055723302932) (lf 15570862244) (lf 15570862244)) (lf 3440987)) (node (node (lf 12416524455) (lf 9371729710346070769708) (lf 12416524455) (lf 12416524455)) (node (lf 12248998395249496195084) (lf 7969660049559096819724) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735143) (lf 999913476552523798) (lf 8523735143) (lf 8523735143)) (lf 139646432673797))))))
set_option maxRecDepth 524288 in
private def p26199 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x424a850c0dd1fad427e05f8089213b022c2ef509b87660e2c3254c07980e343c0bb8d96a133089c112864b212f127424f8026a12b17fc2c3509381ca10f4847509187120ec2847c08b0181423602484e88d53180c32c86a8a1170f8c2328436a113125c25c508798d235f40be8ea4a10b05c40be8c1ea10714442765081a0ea008408181e3060141fe6c8817d18fd41f67398d47059a3a4a83dcca917ca05dc64450799c2e36e40ca8cc89c13005c00c81669b03198c3cb4d3782723f5a38dc7ad0e3531b67058d3902ee309a612ce09184a05dc69b47658f5a1d92615cd8118da05f47544b9f973a30ac0bb8e0e973b05c40be8c16972341e4029409d80a641e404e4797862e0be23b1c7970f861d8a5c7c2bd05f11d9e2ff85848d9f1eec367805288f311e43b38052971b2e445ca8b8f09c206245c64b91831e062c5ce84e117551ece5d88ba5172213840ca8b9e8ee71dcc378c7c90de118f63e687b30c7941be83786f48dd31f2c3745079a0da1b32372c7290f0e1b927e8c7310e491b5e7e886d6a0ef191c31f9075808a011c18047b58f861ed431e47758f761dd2839c7030dbb1f2436e50718eea41be3dd8706a0db1f2c36b506b82a603b4038506981de01c2368c0530da21dda3b3c6cf0f761d9a387c7bb0e1d05ae072807082d305ac00d81688a4b0cac8308524a0cf0c0417c8103028e04aa832c38b070a12d2831c2c50586401a830c7410e961e123bdc5490d8b1b143bd476d8f861db282fc0f100e13e86347815d1f4141763a58740a0b70a8c145505985460a323ccc7ad0f31415e2f48ab2a0ab1884829c2930515414624a851ea09f1a3c0af85208ebf1f443af4fe58ae23f92826c6590bfe1a82825c0e3018141261108ffea08f0e842c2504584424072821c39d085541066be817f1d4940fe1f584228df71c0c3e486faa07b1c2481dc6d100a51cc63dd8730a073081c2d947798ef21cd63c38734a06f125426350278a0a409a81ac5f90d411e7e3cf85c8a0670f1c7eb503188ce188a817c69504420ce2816c2210bbd40ae80385dea0530e742115027892e13aa812c649096d408e3e8877a8d4f1a2c353502180d201b40d7501f875a3dd23c7c6050d4d1b1e363878e96ab1a545aa501d869e3dda80dc5d7202d3dee34a8f7aa033126424d8026a02f1a547b944ef8d2a1aba274c4ef0c8213a280ac3f307e2009a351c68b0cb217fc35145898ae21622809c60d075a19ac2ce501187d63fda807c20103f615f27bcc09512151e6e7bc86a08d931b243cd85c88f071b1c3c145138a2601c2806c2bd02ae0cf634a833ca0171f343be500984363dda803c3ef07da009a246c48d0ef940160118166a00718842cf857ca0033fa43ea4fff8d2a0af419e4ffd8cb61a823adc7ad0eb53fee2f2846707c602542004ff98f9e1e9238fc5e51fce188438f87d10f493fde2f98fb69feb17e47f9c68b0d453fc62f585de9fdf17a42be4fed84420a327f5c5ed1f6d3fa63e187969fcf083c14b82788f3b1e742e44fe5874216227f1c5c90f021eb43cf4f939f261aa27f0c5b90b8e188c13684368d431a2c3504f818afa3e042c04fdf892e192a7eec46b0a891c863d687209fb7031c062801b00ca04aa7ecc663062e1a227ebc30b00a61ccc368c7a30da13f56160864b020e0bea128c38507610296018825101493f4e3748fd18f961c12080c10101fe192a0b1c005000e058a7e7c2b706693f36337812a9f970ad417d4fc980660ad416081189eeb19b47ba4fc78c8619242734fc5899613443254fc3806605340384fc18b26177a7dfc04907120fac1d74fbd808e085c10c81e29f7711241c483ae9f7306e41144fb78d2a086c2ef4fb58c1a0fac2ef4fb381fa04627d8c1f5060d3ebe07e814d0231136626f84d90c953eb61e7843f091d3eae02483d300e13ea608581669f4f1a4c332864a9f4b095c7d1c03101491c363e5870c8907120c03847398e721f34380419d86be02c40ce4fa1865a18ec2914f9f87ba01c27cec68b06c63e2c58f86a894db29b42e384028e6f1f4439b4f9b9f0a1512362c7d10f11123636287d2890f121c034848c94571a5410d834d0671279e51589e69f331a2c39c873f0d8a1b1c3e987830d4216fc2904a6d8bce29b27cbc5f106b209927cac68b06c2181c10986a71f272c7c1954f918dea1eec3704f8f8cde192a7c6c68b0c0a0fa435086330a393e2e345836302b20d14108832a9f130c641714f8782be0cba7c2c7cf0f1128ae5158b750d7a2dda7bec39d0b013dde34a82bd06692c7e3e98aab8f9a1ce2536c095047928ae5bb869116f228ac5788aab163e0d945368b55857a088419a4b1f96f2194c34586a514562bc45558b770d222c7c2f4869c963f2c7c7bb8b5495570d3c5bb4a2b96ee2de4329868b06c61a943e986c50e723df47c2833f06560ca410882b114560d6c5554f7d96f2194c34583630d4a1f4c362873916ee1a447be8f8702ae0cac1088a2b0be22c7c34e4f8796f20d8c7c28e389efb3df47c2c15912d53e0e23285449efb2de4329868b06c61a945bb8f83163f1f4c362877d0a562c7c7be8b549f071a4434e85f114560d144b54f8187b216ca7bfc15f0426147c31d832e9efb0f942904f7b857a0cda7bcc5c90fa61e763e6879c8f9f1f443e74f7782b625aa7bac60f03c216727b9c6690d5d) (q (ReplayFast.packedGroup 6 0x1c2e046816683ab0754389870a8e231c4437646dfa0da1b7a8d8c2c1004d46be03a80b6a33b467437051ad80fe037c06051ab9fe62c7c1935187a02a461a8d4c66305f1004681d80530dee1d54090801107452e8601f803d1741469e03f8fa2a34b35646a6823117ed468e3a88676a343195c27b84c4a33f01f405a519d8dea0472789ce851e26150c787519ba12e13aa8ccc6590d4640043b351978c86192427547d1879a1f4239cc1b103850cae1af8213033a1ce419551958d4e3e142a450ed8d2a43b28c9c695057a3e3a8c8c21b0671463e07380aca31b0384062518b8c1a077c2ce51898dd21bca8c3c60d0bbd46160408166a307021c0b3518181be02b28bfc6071fe5330e0ca8cc2a2fb0af417d517b83e640ea8bcc34f1ef545de110833c88070f942015173a07645ca8bac6530d4945ce3bb8500a2e3196c352516f83c20c028b6c103025545ae3e181e3003a059a8b4c6330b7e147288dc20f22352b0e56684651585456e3c2878320ba1f648ad5167868642928b2c34f0ba23dda8b1c60d0cd60eb42cb51618b8e0cba8afc7d315561eda8aec3650d49456e1b186a70d4a170431a832ea2b30d948ac5157861e455a8acc6070d4d455e15a82e2a2ab198c8a9c2bd0d2a192a878c34d21e1454624b914f856a192a8a6c35f1c8d452e32a87b4a2930afc0f1514786be084c3db5145842e09928a1c2170519450610b85dea27f057c196513d86f20bea89dc2bd0cd21a4c7ef5139839a0b9a89bc4d908b544d6198864aa2670f948275131891a148286fc60d21bd44be2e1851ca25b184c357512b89ee19e2894c1cd0af9449e2e38520a24b089c19c51238b3e1662890c15f065e171c827511f839a160288ec22121b9446e058860904f544660c4818d1bd940f681e81a2a22f1774132511587d202c43048436a227039c2135111955e0d0c57d510f87d614e2886c06700d606ba885c49709cd442624b84b6a20f3f44150510580ca1242881c1590651440615b82e2a1ff199c35750fd84b2177a877c6050f1e1194877908aa1f7073487cc5ed0b0143de10890f585620cb2879c6150bbd43c610d8334a1df064c2a450ed856e192a875c7830fb21a92874c089018d439e10d90dca1cb08941139018a1c7020c7d150e1838a098286fc3ad08ad43761a58fcea1b716ac84050d98f9e14742df86a0a1af167c1cf8596a1ab1e0c28f50d389e619d2868c1b7039d433e1c283aea19b062426350cb8c1619941e883df0b2d432624b84b48e9b1d341c850c7a0161472862c3910e92014a861c7c908b543063b587bc8c7b18f43e950bf8bd215ea85ec087017d42ee39486d2a173053408c50b784420cd285ac3630e824292859c087018d42c62e5857aa15f0e7425c90ad82020462855c6d30e520a7a854c39d09691b160d0815b0d8940a637886ca88f711ec1f585eb0a4e40a2853c5eb2051427e043904aa12b021c06042a7854e0a94038508385620cba362c51f0d8a151a840c5eb073a15ea833c0e50189414607781aea08f133c28c4fe7892a3f861f2851c9fb707d47eb4fa187d21472155c2ab055201c27c3c3e50a413dfe109832e973b08242d94b8d81c6031222cc5d508b11f461c283b2813b00a404e45258d1e14923e6c6091fc11f2e1af8f7e8f93010c84f47c3858242023d9cb8d0f651f061f28fa08f7741d4833471f852e1c7a3dcc65d208d1ede3478f868f5b15c484a46a98d161aa23d5c17f17391d9e2b887668f2f0af43cb47a38d1641423d0c66121051e4e2fe8fe68f2301147ed432b8d1e0caa088c02b022116162b88584838700b40e14391805e0e421c9c02f0725026e014809a812f00a404b409980520262090c03d0241047e01e811e824700f4091411d807a0472059c03b016502de01d80b6816b00ec05a40b9807602e20eac03f03a9074e01f81d2822700ac08943a380820e8a352c68b0d49161e2b885868e331f3438c47598f9a1d623b5c7d10f251d4e3e8876a8e9f1e8c3a746db8f461b6a393c7a30e4d1b8e3d186e28e971e8c3a946f58f761bd238ec74b0e391bfe3a586fe8ee31e443b8475d8f221d723cfc7ad0f3d1e1e3d687aa8ea31f0c3e0472b8f861caa3a4c7490ea11da63a487688eab1d243aa47438f0e1d0a394c7870e511c563c387148e231e1c38846d58f961b523a6c7cb0e991d163e487448e271f24389464f8f72193a36ac7b70c9d17263d085c880a71b5402946d38da6014a366c6cd00a51b2e36580529f270d84303868b02ba084c7c947418e821d2c3ed8ff2a14b0d8c0af83290c761a2c19585c70c6a17047f9877d8fa61f343be85228f1f1a2c3c743278d1e0c9a197c68f065d0ca63478328865b1a3c19645218d1a148228ec68d0a39147e346851e8a471a34291509180924242847c043211d412e021904a9f9b01147e640a581d20292128c04904a1428e3028ffc9f9f1a547e74fbb80923eea7d7c0331f5d3ece0198fb283c7011c0f143b380920eca1dbc049076d0ec602483b0875f01241d743b580920ed2357c6930d5d3dce3498f72815700c405540a78062029a08cc0330231030e02180c2818f010c063412b808a04aa062c043018902fe02180be8183010c06040a9806202a2056c0310159073e01a81ce866b1a5419a43378d2a0cda19cc69506710cee34a833a8d3b1a4434e50938086) (ReplayFast.packedGroup 6 0x4252978c30f1f954bbe07392ed81023e8a975c31705f54ba605092e7843a0242972cd0b1ed210cc7b052e38be63e8c212411381ea044a8dbc12f236d4b86160810ca377042c8dd409980ea02627bec5eb1ef902660658098a5bf091c2ef52dd8dee048296dc1b103a54b661e88070a5af0f3c22083aea5ab11448d6519b8cde466a963c44501ca03025c8c67d23f90c360bb807701ae2e449634309859a0c32134c6ed0e6a0c2212fc25f0ba209a2969c153254d4b4601081e324370b0490d5259a4b213fa967d06f034d4b361e983b2a597497c0e752c981ce3e8a963c0d707f60262962c07701314b0e333853524f94b061de83a2a5071cd437c4113825e044c94152bf80ea032c05a52bda3fa04aa95dc07f01be029a7d5c2071f5520c641a883100e14ae6009801700e14836032806924194ade8fe9296a18b01041bf90c4a56b0f742b08490a5670e143e883af0c1a166222fc13708bd021604180850bbd4ac626992aca4af07ec92b52af8e0e068a8cfc195233d4a060159280a55b05248b652ab81be3e8a954c49709e14a9e01880e700e110f621e84470bbd46f61ed91bca4fb1844357498588b20fac22b89850c2a49f21adc35b08314a9622584530bbd09fe13f82830bbd4a8e07b82cd02214a86118809aa53f00941d481e2a53b01ac03685910b654a6e0f58306a5330f4c2c89090a0e3069483884fea52f0524269812aa52b00fc949c6d30e6a0c1a948c4db020e04aa947c44d211d4a360f88306a51711441d7528983c6007405f5189841608142be503b892e142425c4113a312044a001c74b2076000c1d14f9f811209fc06140f181e23e7a943c28103c600740614beb805e0f0c81d407d80fa02ca3d5c7ab17d605d45fb5285859604e4088528381ea0472007c00f03854a0681d86eb022549fe06f927d80fe02fa93ad27503451cce81d86730e6549ee0698077012d1cce3998308a4f3005c02a80a6a4ef01fc0614773823e1dcc27f525d8286497293ac7030de20472939c131023d49c60ae926f892a147a936c3d501d6104c248526b8fa62aac19451d381d6474a85dd0bb053949a60fe81e2a4cf0fa429052658bf2194c7f946d18da213fa280c30b0ef21402931c6d30e6a3ec2930c5cb0ba20a3292fc5ed0af5497607d8118a4b70d2c7bd52598e9e1dda8d9c4dd09ca192a7e6cfcd2365495e0d981cea34312548d05255857a19b417d4e1d8586089419a4d4d8b02081c2bd4a5188de11ac5284c3b9c3a30ec0bb8d4c9dab318c76a82311e0d19fe33f864aa22703bc889525381c242f2928c4950a45493e24b9192a49b12e420e84b6a497198c17d47b98ae21ee21f3c3e711f149260a2812aa48f1ad447e5245873e118c22b52298c223dca277c61109dd48961d6866b09cd45962f6826487cf23f41f386bd11f50f9e47e86bf11ea0d3c35a88ff0ca617e48b286a10fae1d6c912859f0af60f9c921838f11e211bc91452258bf21afc47a9237246623c41f39224a48717bc91943e78bc217941f352418faa1d4433a523f84360d347bb523d839a0d54170523b83c60be291ac6bf11f90f9e35f88f50d6a23fc2fc923311e211bc2f192370c3e188c2cf85a90af60e3c1f392350ead0f9e1fe840507ce48e606a829d012e41b439152378f4a48d63e79214a46714ac34e52318d921c5a3f2c8fd0fca1afc47a522f8b561a22916c3a1214648ae3eb876508691f963f288fca4331a4c334914e8fcb1f9435a88fe8fcb23e447e922311f617a490c86290bf2178c23790350fae1e1c30f859f0fca15f2914c3fd07ca23ca913c5f90bc64896237861ea4471af447e522184220c9a90cd21911e1487e10888d4a43b167c1498620a43323f42f786bd11f61f947be47e78b3e42023f2c62d0fca1f9c32688fd11da1a442f481cd0392235490c88ef06a20adc34e852b11e623c41f2851d0f061f6482688f71f9e089c80c921b8cda192a90cc21124320d8c45e521991e623f42f4862f0c5218b435287d320162aac193833f0d3a147429583e511e1485e33482f8a42b17e4909c6530d41484616f84bca41f07342f68260a347468c3ea520d892e14623d8c59f1fb10ba625982e88e3b1c743d8511f873a447a905c6410d11482633183111f95481e7fc86a0a23f17ac88f5205873a12ea894c5ed2251480e7fc861ea403121c24880e508c11a06340864aa3ff0b340e151fd820e041432551fb80fe037c7d180a7235a02fc8fcc3eb0c2a47328fbc21f03ba47d6307828aa3e7007407081db017d47c60a484d7025510b62e585d5084d109621685cf084947be210840d0bbd47b608883070e6a1bb28f5c287239947a62f6857ca3cf00a406b86caa3cb162c22983b0a3c7163c26a83b2a3c317442ee842888bf03dc0b8811288b3116422f51df808200f46fd51dd8c161aba8edc5b323b301ac28c51d781e212428eac0650a31474e20b8490a3a303ac24751cf8c8212da4c2c5cb0baa10a24bfc97f09ee26128e6c5f32281472e0a98518a3931c4c0e951c780de019c24751a9856a46a28e2c66d0c1e07842cc51c38b9e177413044198be21a72204c4090832177a17fc1f1005a00f4099903a85ef0bfc32182f6a383197c32551bf8946192a8dec567092146ee084864aa37318343368598a36f03d408942d785ae04628dac2f105da192a8d9c2f30c95))) (q (q (ReplayFast.packedGroup 6 0xa5c88d53ed8bb60a329f5c21b22c94fa62d08766a7cf0d1c9f2c20f052e4d828a0c61522814f8e0ae89d4a7c30d149b05349a692167282cc61320b14f7e03282aca7b70e9c1c653cd85464f6a993d3cd24c9435e1f1861f21ae10d23b7d3270edd077610f81dca7bb1d0419753db842e483a9ecc5a10b091e8e3d1848d891a3ff29ebc5f91ff944be34686a10faa44bc3e95363868a08442f29362a7ab0d8493253d386c648828d5c3610c0e084c8d553d18b220bda935c15906c649ac7f953cf8f6a1dfc28e536f8bba0a3239dc2b5061e0be22e1c15f0d1e451c9b785c30e754f363e98aab24411b2630483e30d914dfe1f4937ea0df41bc09153cb8bae09929e4c1db05f14f1e30286a0a78b2aac19645898bfe16228bfc36122fd4f0e5aa8e1d03c51f0e3e1810306260bea9e0c669277f0d2c97890dd277b3dec9ddc1030e154e1603583132709498e0fa9262a66f085c1519344a663073c9989336a50f07f494353b981c203028d8c1fd05592a5654a8a8c954b0afc8d84a95954a119c54a53b78cce192a9dac2d30c954c7e0a1931ea7673a046e7818f19bd4ec61138ffea75f057c8ad851ea25f1ed4805912ea75b1f3c93253ab83f6078a9d4c4eb09d212741d853a78d26184c81653a58666177a9d1ccfb1bde063c75253a187d6109a9b2d30926c94e7e0c18c0ea73b0224230539b8c16165a8a0c5f122814e662f48580a72f00dc01a8580a72b199c273539381c21f229c8c75b07f94e3e2b8860107d21e7a24fc129093e04328a5c571229542663379098a71b4aac22d538b810a02aa9b1d36306594e260af815912bd487630e8f5283bb077490e53878bd6109a9c2c12b05f54e0e0bb8c34a70317ac2be537f8c121e7a9bec0470092167298bc5dd04c547268e49316a6b717dc9ad537b80de078a9bcc1b303c5161e2fb85a10caa161a0d2c0b520e606929bbc5eb0af5044607b81108cef168432a8676948f28fc5209163148d406e15e901a8e3f074438f51d588ce47521cbc025072e4caa9b9c5fb26e54c0e9818716a6eb02040b642fd8cda078417e537388ce187a2e1c5230b861ed29b8c15d13b909e6390878704f218840e89122a6df1a3c3bf87850f6a41742e2832ea6db00d4018825ea6d7184c7b9536982b2057c4ae43f987f2188a9b3c3eb08514d968dd816ea6c718e43cf5361812a179c11d535f9aea31840be8e9c87eb060c74e4387870e0fd26ecc1891bb14d761f48522a06317ec818535b8b42188280bc611202d406e80d833ca6b3102c20f85dea6af1e1c31153559c6a3a440b98c54a6a70f942915351810a029a9a7c6dd262d40261a99008a69b03a405650058bfa18823b4c01f200911de029876908ed4d2e7428d5f02e238b29a4c0490756009a0ffc1ff03c53f8e7f185228ed71dac3d250c38bae17748615347829204aa9a2c1e123e945be336916ea687099495d8288a683099495d9142a67f0f4c99a533d8516412c148533b803e030299cc2c325fa0cf299bc5b30af94cd66a685b30af54cc6995806f07b24cc2999d00f03c54cc60e7857ca65f3ddc2eb8f72a18319542fb85a10b0e430433b532da01e3e02995c5811a9a073a994d0b10b2d4c9e3cc85888b930f942e4879f20ba1e043e050c79ffa125486387d2a64b1e0c29050e1810202aa0e2c21921c106fe15a81c5037d4c360f0930d06020be40119323828e04aa990c1e10cda471417c859f060619da90ec60f051648742cc531f81f604aa0dfc21f03b606fa242c5f30855120e2428482a63b468c93250558c1e47140f0859f20a914960af86a70d4a17042df86330a494c367ba91c507a60eba97ec01d0042059a918c297041e48c411d510385620d0c881522185620d04910450182821402001c3bf000549661e19258a18b0eec86251ed827247b284cc6952131426e024909a8f971a3c3e54011828200428cec19523394a36098928ca45b181491651db87be476a38fc5fd0e3d048609a81208a070f2c2815069808a41a2951c13925454a8606a92a0a5670f34959528781c64a1a8ffc1f123fd4ba61e9930c973b0f745ce435186a24bf293dc3ef25d11ce60f38738a3cb05cc93d51a987a64792188c31123511ee630087b8a3c70f7c8f1518b8cda462a8d7c0cb235d1eb632c87ac8ecf19643b347978cc61e5a477c3e711dd4b7606f92dca55701fc955527781be49da8eec66523b9433e1e690ce84a30f3412842b985760ae298dc15d0a414c6632082f8a47b0ad4187923c8407080c0e75317878e0374365531581d602b2255c4ab0c95048626180f902414b7603f91ad0c2a02fa008c6730615000e02084c30022000c00092dca62700f409a86ce9f3f038c0618f9f21394c46111828721394c3e293853ca61b16441d8530b81ca111484a47278b9e1172384c61508b5140e0a086730a051b5e07492ec83531b5c0d4407d831601f2104c7270e1103c610480f0a613023c04685dea60f03bc24842b98572009a834c14520d1496692c8390a60b038c3e451d587c60ff28cfc3cf076146768cf80f923390a3e03491d485130a3c2eb828884f717f413d53038ae217dc36453018b56471297fc5e90d394bf67e785d10d394bee10b82a324c2099297cc7db0d4d4bde309822106f60a327c4c2b706963e22971d2e308454bd633784eca5d70af497552f381c2) (ReplayFast.packedGroup 6 0xbe2769c1f521412e0616582cd1da52dd61ed848e93d716844f5487592e225ec2d0897690e313b41cf858882d70f6c0b54589a09a40042c4486f9ce23a141188c3490c700940ef83b08e4f172c393485f954a3e3a2cdc59b10d61afc43a48519eda34342198f628b37150402b805b10e2218c28c8b750cfa21742a0885100aa0124023804300b61a0c43784910b3611bc22c891b1eba0e8442f4b758a82016c02b88710a321a0c840487190a219bc43848798c220fac2304871892e13c2428c8750d7a17a4428885f0aa621ac02b8047008a016c27988710a3214d443c886f16ea1a745bfc36f05ed2dd62958af510b9214643a88510aa621ac02480470a12218c5ba86830cfa1ac4840859b10f2217448d83e324592dd6235886e90a3015c2a9805b0a321344265887116ea193443a88510d22453a5bac87516ea1ad443c4b758aa621c443584f30ca62d6c3ea87d90ea21b1c33a859f21023e0c42e4b5b8c0a484a5a3c60b0cca4df259ac191031a3692591c3d107b6115a57cc0351f5513c6022804909e12ab6955845894e319bc15f864a945b09fc3e441a582fa01d40d2497380924b62209c3eb08260e1422d48ad87d60e549ed48ab96b622ac35a8b7e915728b45bf897311562be40ae8b811646147c45686331f3128b64b988ab15f205745c087850f0641743ec904d166a2dd41b0866d14e2078499b873b145a2ab450190f6915b0cfc1ac8357145a43dc55648ab97024ff45bf82bd14e2181c45688ab203a45e40ab87a321322d1a591c52107ca490c59154758696455c7bd8f7701fa1c2aa39c6bf12c951ae0848166a7fb2d541a78b7ea6bb055c3d1516187320e32892d00b24cd3f960be8c5a96e302fc85e912496df062c67e4b358d4e1a94351878f0c0e196c5ba8b3514e2407c5a3432f892a4ff48b0832f0fa617047f94b51892a4d725a0c6a3163740043d64aeb8cb63fca4b2c96516a1278632e8fe492cb2d045758965067e51ac5b8852513c1299e17b92571ef925965b79243163625941f28b4115d6057453350f58686057487a546f852e40c2992c53526d5299e9928a66880b03ac95a43ff880a16dc1ff4a6796de1ad45b88b4115d6299c1b189e094cf1ad45b887d914cd416e10b905a96832d04a378f7aa8e30b0c112833ca8df0d3c5b740a5810a0292a36c2bd061e0d2c1704b4196a22d045b8946b8d6a2dbaa34c5eb073a4caa5b3c39909752d06a348a670fa6402c0ab852116de0f9458d8b31869e490a533c78f0d4e1a948268b310c0e196c5b38a67203e2d027f2c6011fc9400e34c9002a8d32dbc35a8b71208a299c1b289e0a0b7184c82d50eba1d61482a33c28b054e049c18a82f6a8cb41743ed86a08e8318ec31983610e823dfaa31c03500660b9239cccc7033636da0eac1b103aa1ce2a30c15f227e18ec28f4701892a057c291419d82be0fa40ce870120162aac291863b1efd517e2e58456a8bb019c05f4229836a08a2a2dceb7231a342aa2cc14509d5515e1b08996a1b3408c86c43a7874e115a8c5c3610d4d437e1d693f321be462c0949014a6ff084c9bf476f8ede1322a28c471080a035431154478bf21a9aa22c63b065d510681187370f95480e86e85d70d5d468e4cb8297130d2bde32991a324292bd690a846f1f352bce308845695bb0f441d9491b92362b72578c6610d112b9e81093068887110c2ef4ac18bf2480c81a491ba8822bdca238af30ca65144573891b15820f9457885f9288926b63c5878920161f3c7f086330d49246ea288ae7135a246c0b481a102b62bd4295924306ea385aa2ac10328a7021c0b754518d7e2bd2a27c5f9218d51363f38674a897198c344544987d2181486354478d7a2bd2a22c5e308de1a843eb87d30fb21d6c80586c7080214842a481731235510e2338e5aa8831ad457a543f867e490aa1ec01d004205b2a1dc53b08ad50e603a80b28497092c92b435386a61062a1bc14b1f6550d63c0875b080550ce05590e1044e0ceaa18c01b00ca0462879c22121e550be0ae9266a4233df41ce921081eb03d4940542d87ca1e7a292c3630a490fd60be83f4872f17ac1cb5339844a4ce2008c1f900214fee29793faa79b0d549e645898cb2162294ac02d252950ae1518260a8530f94200539b826e4a0283fd07f1d71487e109921e8f6b19949cd45c58efe1e143da905d0b8a0cb2a13c5e50b3e507aa12c5ef2841508e2f49396a8430d5c34e541f8bf611ac30f541d8bee187aa0dc38f2833167c85f541793d216844f6541584260c9a818c5e320614ea627483cf27514fce33593f2a2c32aac8059160a82718dc7f0541188d6188aa07c46f0bc6188aa06c463214d502e2fc861e9433178c50c50d3a1020e742cf90d3096950260aa837c8ee704d43b9446d88da10d2289c4bb096e0e6c2895161a2c2148a174c68f0c0e084c3cf41cd839a0ba487d451b8c6e146ca03c68f042217943cf49d782b2275aa02c1a108de1522543c46f150d45063489140a8070f5c25d5341842e4d02a00d00b0a41280ea008a0306862392a00c341068a2422130c21704c14ffe30a9142a257193489550a589ee1512292d0a5163e14929fed05d0fb61cfc3c184951fe616fc29153fb892e4fe62829224a7ef18dc29153f582ba4d4a9f9c3ad09e14fc63028ff28b3319ac3078598a7df08fc12785dea237)) (q (ReplayFast.packedGroup 6 0x1fe441586b906ea227c0d08e108cf3508c457454b8326066c6d5427ba8460b6402f80150026018c426882b04f60c0c961888b02561adc459866905f61ae415e889f0a3222440b7887309ee057c8a6427ba84622bc42b94231056004c16c805d017e21342fe8611245214cc29a889f1122222c24a86b71166193427b86570cf21f143df87bd0f8e1c843c3900b0ea61b1c7f091a1098e220c1cf83eb08b6118c311854b0b72063c0c8827a988f0b347344857a846215a609c669171d20ee0be817118251f6e15e83008b931a342e445e19ab6311c0be8e80806f508c01b45aba0ba1f6ca23403785b2017403080370b560ab201bc8af181a00cc01b85e1052e21049b68355067e0d3442b88731986331c459865b2076222a2f0c8af181a181c68c88b30bc21e943e7926506c23ff441d45e18bc222ba68cc8af006600dc81d888b27ae1f5c3c385e1806a00dc2bf93970b3e17844544cc7856246aa661c653067e30348d582b106aa215a606c2d928462132458c7d70f0e502a454c5f90c4120ee445924f10e516ae01a803721f10b66a1182d9006e20ec019903b1116196c45887d70f0e1e6401a88af0afe16042d585f90b3e172c2e885e11152188460687ac91630b6445886a0981b074482940f5807a03d2458c5f9115d20ee41d824110ae22c46068873002a004c0b39048981b224416c83410a4a20aa458c83b006a00dc2c085ed108120ee35f883a90ff17e4436c3e5218d218e34d8c1690933e145ad4843a09a279a3ddd049057a407c0f0866d0f7520f6319903490770b6434f94230d850b6616c8837a84622da244c48908551f7e1198ec685b31ad416c882a8e9b350c61981771c290b6616c86b90d6a227a16cc05f00ba00cc018801500c615040d786b70d6a1fe445981a10e9a1464095888b09ee350c6198ea31b6e05dc0cd8e1505b2331a3a6c7f90342017c02e8541035e00540098063264a22244488167115e123c235815b1c251c8e82785c728c11c3e0ca8dba8dbf39ac1678e888db3192425d45958c9212e22bace11198636c2286cd452706385a244c3eb091d0e265fb8d3d02e6348a1b6c13d1acd0b6600a918280eb01d406586df2871094e2f59396849f15ac72f4241856a0c3ca31423f808e010c2ee85d50521002611f85eb0011070e07191b0801300ec65291df001237fc01cc0e5049d00260048e050386094a004c24100723034004823f0076329401f8dc9040215cc2ba8df71b860fec41b82311baa038c1564253848200e4606883d10fe02543f842418bda08fa054c3fb10fd00e611f85ed00764aac6524009807632940048c0d01be00e2004c0090456090401d8ca5007e37241408dd5047e002c003804d00a2013c1188dc324ae0b1c16c82df0af2377c68c8df71f6247b439780950e9900e6004822b0076469c6524009848208fc01d8ca50012303406f807f04ba094c0544009848200ec652803f1b920a046ea826b047e0024002804b009a013c14e92390e4a1c8c398870f20da026c01c8d1902fa36ec1b68ddf1f6247fc1638dc304b2495a01cd1df07120fdc01f8dc903ae07840ed803b194a00e401985951bfe0394220807109120ec41da850d003e466a2cac3fb1c0612cc6fb4389879e0f346ff83fb1bed090601f8dc903ae078401d8ca5050237541358005009e37a49e182410712303491c818302f634646d380fd28a50e2601f8dc9007632941408dd504824aec129c03f1b9207849b5823f008217cc42185891075090611f803b194a08ac1198c0d0bd64602104c209034d08fe01d8ca5007e37248ef8ba3048201a41298285050e02ec11f85de84a70904033803f1b92477c1c481b904a616540f143899be200ec652824101ca37fc0338069007e37248ef8ba3254a218c0f185911f8247747028389038621241d788b106c2493c43642538076329412080e31baa37c40728dff01be3034033803f1b92477c2eb85dd03723dcc0f185911c0a070c42488b106c24bc44368fb7107a495c1188dc2848300ec652803f1b92477c5d1824104a6114c3e441c3838618746ea42538186007c00e808901163f049bd83b0848300ec652803f1b92477c5d1828526224a94060423fa532471484841c38076329401f8dc923be2e8c07181fd05020ab40e192871f7a00fc6e481fd007632940718281055a2e8c8ef81c3250e09046f48089047e370c01c85930b2a3e7c978929f06ee377c17d82c90fbe2a920e1c03f1b9200ec652828103fa038c15681c306ee377a127c3cf0882122a0e1c255181a094c6f4803b194a08ac002804b009e070c38786d9012e06041bd8dba847f08fc1279286838700fc6e491df00122e8c11592a3250e090411f81c2a54708ac129824f038737a46e182c903854a1e14092a5250e164c7cf4711a3fe1c4495150ab8c3a0f248555275831204c493a5487894a192aa42c24321c514063398500a907052c0d7548189864962962c6cd20da05cc962528182e203dc940547f885e14fa104c209053951f626186d0a8f703e43b940f5825e03d2a3cc56928ef054c0d753fd81ce06ba9c4c54f26e31a6c29646df8dbe025a08fc0f9023d4b660a792b987b61462934c417262948b60a484d30a3143de9c4937111a5428655b8b0392fa0d0c5814faba4ba409a7ccd2b91f453e3e10081e29f070b348f64f63a4d2) (ReplayFast.packedGroup 6 0x4bfc2f4901d247e45e45aa82272656129c1cc91530cda4ccc99880592312009c08182f6a15725a44bb846f12690e6e1f2909081e341a407891d7073642fa84ccd3f03022fe284bc5e308de189a7f1c68d1fc542462f2868d041e17f414b86230f4e402c9fb879ca0d74d5c3eb42918c1e08840f090490f764cf40438290a0d301b488250638bc611bca0e505f85622a6a7c1d403096d03de07b8f82a05317ac4264121807a04841df9028a0b31d2c92e43f98bc61e1c1fc879ea0a715240b994288b7716fc2dd93ce8d4f435431a46a58c6a1a94353878322d140ae3c0878520ba2ef25a2c2b505c11e3e0fb90aa8e7f31ac11a8eda8c6b18d435e87d9288e45d445546358fb2511c31a873f0f1e1a9c3038a73166e407c5a4473f8fb245c231ac7d922e21f6435387d90d462d1435287d90d4627a42e0873f0c6a1edc927902aa0630d5c484502d91ce242c910891ea057511c57d501982824a4a80ac49700253cb60fd937888c30d6492141df86ea490a009d163202608040ef83ad0cda18349be8f2d09ce4fcc09481491bee004c2304a6d8bce1c6c3ad809514d9401614b9004a00f1a34a1650018732045401343ed87da0e327fec1190042073a012c0251fef37241c643978bd61a542ef8ff7044e0e5c0134d4f805200b4017802b1aa62fbc20e8d4e9fbf45547358f7689170f542454fc1858a37da7dec7b92002428a7dbc1d10f2d3ec631d832c82d7065c0998ce125063ec203ec27300f9004e009816a92e7004c4b9485f8026217a7c9c01328cd3cb600990de8a27004c2894eed80264d22552c01315493b5e00990988907004c2414e89802641a215cc013057103c600980f09cd7004c8724e698026461a702c013212d0a9e00982a68557004c1554e03802641aa6fdc01320c537de00990149bbf004c8034dc980264062013c013004d01c600980709b871a540b44db1826a51f26b3c693276d35760d08eb89a470a3c8de4d1980260f6c82f4ce1826604725dac5fd17691b8e0a986e2806f034c01b4cd981f249d2197c65b065d06761af819c99a71a349bf48b78bb622da661c69521e51d060a281ae83cf181c3a041d583ce0752420c0f710811d4e0728752806b0fcc01a41c38502070a647c1e725b501f6066807c98a719a49784c0d893a4f6a456c49d1159127e160849e9133125c44c4009807a0022152c2a503ae0a222e1c35f0b852ef634793629777085c9a14bb58bca48c25d9c1ef25292b2e32d90cc916f174486148b38cda4c32236c5fb08d9228e329931c800704d4001489b805e431244bc5e323a9223e10b905884970b7c125487da5223f32435c613228521763308fde90a30c0417c81072645200e2f78fb4847f010c024885108b208fc29d459b9f92521a11fc8030086012442888af047e166c41786bd104d166e41788190fc21a7419f859b069e203a2cdc6531f2621cc404423f847e166c42e87ee8b3708fc45988511006010c02488af0b36211c3fe885d80ae01540218045034206bc7049078908f0d3c34e46a98316328a2cdc049092e011435483e51072166c97a483982be1f1e8ad904e8d5321741a9c15f275e456c89387c6847f22cc4288803103621f444d804300920d4c11f870886a7223c023884706a6404c44b435386ca178c2fc83e50d1615c435487d705d21e7c451886b041e0d4c41c48b390a2229e1f590a6906b125c28484b6900720d4453805700aa010c02281af1c12200c0d09078915f172c2e7845a913f064c0cd8db49133012402288918a121984276488b89864b92428c53d10a122266fd84331bfd220e0c98191194921464288043008a204c6868e0303363d42439c0470086011417b837705112146024804310a1215e122825910991c460d88710909b115422685de908305e49424837828e4a448da482b971a115498247f980263f5481547c786c618cc31d915f0d491d2e15a866f1fbd1b8e8108518874700a4962400d8dc61d2c05a800d07451efe01480d70da51d8e01480cb0d951d4e22080c08d9301a403385b28cf3195c2fd83a10b4216143b184348c130bdc8a482fa85b300ac0148bec84f717ec3c3876508ce435a13ac5a10b0e19dc33a8621281607a41e3814101ba1b42129c27304e23bb2120cce119b209bc67d423788de3f9c8118789214906a62f2820f052e08da061c0130c8e418c8164063819e03545f44061826a04cc796405d805a45ea01bc1730352479201ac223017a0242019c46f08ce2b2a018c2210515005606884330171004e12080132846094c4414013802a508c4448c0d006200dc009846708ca1ae444c401380260a5c33c40138bce083c02e82d900c2004c156860907c6018c00a83f70916508c5de8bbb0f3a1e9c31188ae8063004ca1188408027508c457805d00c600541fb848b00260b64061803508ce00c45d98bb519a63b5c2f1827304ea40c436487a48063004c02e82d9002a030c42b8033006200d413d8c8f0ea6097c6b88377059235923a9c3731af609cc6ae427b90ae0b3c166827b1e3200c4629942306ea1fe40be8e8c84f700c401a836f06ee097a01bd423006e22da02fc5dd084d005601b883704f64b0c00a805f0256004c33482bd05f60dbc0b38f7a84f719e413d829328460b640188015002600d4426887310560a5c1af884104be1fe40b281592846)))) (q (q (ReplayFast.packedGroup 6 0x14564fc85151909189e06980cd17cd18961ef85188b6b189c2da8624891312242484a539a8234ac0c68d7a94a3294452c8a52877703d46da8da1026e0eea5eac5b3168e01c25e2cbfd1a2e360c6bd8029007a04c41e2819120792f0609b81a285cf011c1734ba3819e03545f24b9b807a36c2173c2b9004e06cc1734b9186321b0a4fcc18f03263452420c191194d1d260c781931be51cce1e587328ddf2e44095451583223232278c13d25361cc40c692ae8723474c93683db097105ae07c816a822319a415a82f8804b00940888bb084670dbc17d4111822217642e686950d2215045ed854317ba2f7c29684ad07ee2f5421383c104662f5c1bf83910e921bbc22f84f084672f6c1e083f701b61a54119809d0d061a1c5f08bc503f214545d5810326e9145609b845f25021bac005874f072108ce34a823309e305a45d54233974605c40c4811282232f6c5cd854317ba12bc5ef409d87a2135c0a48518804b13c45ed86450d2215041bd837906ea2f745e08bc5179e0f1c06e81f502822f7c296809d17ae00940a58dc3249a044204ec3f70082226c5ea84b3083a2e6c5c5818304660272012c54117be1a44012852d035e17642e985cd01c2444c22e90ce89e300945ed854106f613c48e5868317c2054c5e0861d06ea41dc8868bcf17a62f042ed85d30b9a4a9c0388b8b04ca03841198b95051a09cc4fc44f18d261a4428a86c284d3191c31f82fa804b00941ba8bce804b370c34986910a8200941bd83790d8619c45e08bc517562e6c16581f5108204e4134411197162f045e28bab17362f4c11982cb02720442012cf010a820dec73d86450c7e13c483993fd06f20cfc323863f05f21a4c34880250d8603ee284944a804b176c07d86470bb2174c4b5820101c20a34048925d05c206cc80081e3004e164401250738d2618fc34890730d860de42878688a0e7191431f83df07a6139a780c63f0c8e44f2762c5d90b9a1a4429684ad222539ee322863f028a054c275430d87820c3273ac6930a7530ce15a94868e8730cc0bd8e148e5f1cbc78081ef1d991cbe0f881f51d8907b60f681f91ce91c3673d81eb1d291bb60d1907301650d269a68fa30bd60212184c14912e504760f88308801f07c4946872d0e5e1bc4386800f023904460bc811106421bb43a18348a26317a499f90bea03b407476bc2bd1dad1eae1c481810f553f0633584ec9b3f44c49094beda16e330c70e8fc0973f05e40bd8bec87132e7c1c44c9d9b3e38440c78cb0992f32740cc818d032e325a64ec5750316062464e470fa2921c3c0c48ca4a29338643878ccaa24f0e54013510587aa1242879c3e521bd43966d29453194520e61f28838a1bf178c3c3875b07fa506c30f50d78cda453a86ac217219b17b42ef50c58d1a11bc1f286230f4e402ca09879c848f091c855c1b5039d426632484b4a12304ec09f81411a7541c62e985d908b5416600d80be811b021c046828ca0a7416498f4fe5827e41c27f1c10326453ec68fe9248909321247ee470f83161c3a790c06b27bd3b86390911a9db3440c58f8aea9afb3b6479082cd1af93b5630a943a98333494708817d183137d67528d7d02e239226e8c11b20f206240c78cb6877737446fc8df51a2e036402083bb250131f60ae89ae98e743dc4da4c4f86c6267a625cee1059a3caa61fce371a620b34710471184621c425dec17702e634fa5bcc6b70a752d8e5a588c927c626aa5a5cb4b1232056c56d4b4b82b2057c4aa4ac39806315c1668c3e955331fc73181771b212a661f5860d08b52996022804705ed0cae0ac832a946b1e242a346198f021e143ad871b20ba10049b08619177925ae023820100e11f7e2ff896a856f1d6c80586c7056d1cfe0c181811a8d12066bf8f3718d6060c39f447f890211fc03842359daa1f7c1178235189d1f7e3ef8c3e8e7f35fc79b8edb0e7e28d21a8c351185a3a5c0c18d3e86a30d440bf909894b329942338a58927f11bc232893e94eb17fc2e4496392c624ac233893a94bf318c6bb817d1d3d28d616788d6912b01a403782ac910f00cc5618ae8806700cc55f846b157117261a285c890b705743d146a782ba1a9a301cda7031e32e22e4c2110bce17222c7c51d07ca147c488815b134d1616555900b02ba4c6c28f85c71f61130631a87831fc10e6e1a18cc686a33f946b642b787ca178c23790530a4108e632b8fe90ea2452c2c284c10ce908961a786b510b6447415b901d247e51b48bc830f041a17442ee8225044e0d440e0815722021afc921924f095e045425484b3286643b4336839b0b1e08e444a8b5316be257c5318a25167e2d64013846f052e025427b85a1071a31cc6258c7d07a6475a11cc3e5215608e453a8a6b046e297a11cc3e5047228c45a58b790bce12542b886031fc508e61f2868d0bc6221c14b9091012a11bc11c930316d1221e514823714410e6e35e834f24861afc35a839b1651216e35a90c510b62a8c1a786bf24863f7c9278aa915262ad454c823715610e6e1fb86b5110e447492d90e70d7a055c51a8b63219a22ac1cd8a78910f431435a86bd1569163e11385dd0ce2221c0138e6b21da0e642bd8d4d071a163c1e985b2a15725dc1f390ab212223aa3bdc3e508de056c0d0877b0a4143364b288ab08de2ca2862c2c7218503c68eb805b01e1430e1a78e1d0d7a) (q (ReplayFast.packedGroup 6 0x3fde626817d1abd1d8e9a5861d0ec53c166ef91271a693b9e0b58f0484ef09dc7734fd3a4ae434417c4ebf82f2385a666c2b905c527166de82cf05963afa4dbc9b7199a119c4e24f0996c638fa6d9c041007a36ca694cdd11b49348e6ea81891c5d0c366a28c351d223ac470b8eab1d5a04e4020830c989331247584b9fa10a34bc0b98c008f5703cc9cd41c78d6e071c69187ab1e121574865851902aa12847d3860b095a1a4c5cf93ef21f12e7e2f9860b168e199434985dd0ff11eae69481c70aba348c86586b71fa50e263d58389173e4e7c68d4d29838e157469184ad0d261a6c8ee85ed0b0209142968fb50a71347e41d8d1e9a4f30540be8d20913734a444d8d269e13157435a852c9d2b1a0c8ed406f80de4762715c17102e63012691c1c70aba1adc25691db24bd2bce5799486986717b499a4af385aa31020e3c6b9038d23d60c08c1e8afb30d40bd8e16838f071c914857c85af23c423788f4848718449008af2838f15f435b81c72002184434991fb05ae0fac2f985df0492090c1be8155194e1b7c22d42d7851e348c05383f3010a116c12e82552812329a0e3c57d038e0fac2f99042838f1adc2be86ab20021a4c0e382d71fee0dbc71542d7829e329c691828f06e60a8c45b82d7017e006c61981189cf736e475281971c2d0b5e45782d704cd38ae74a837c838f1adc0e381551c55071e0e3882b82923c220e3c57d0c2239ec35a90010d26071c1fa837d11a20a8c2ba85ed105539ee97e8e0902d243c41628df71fd5071e2be86ab0d260dcc0e3804310ae39ea129c18d032236a20e3c57d06e6223c35b8d230c22071c6b2845b23d24f448ed41cb84a609020e3c6ab0c221a4c12c8e6f07e611240e583df038d072e3da81ca890b0fac2425039918611bc46450018ad61adc371457d8d6e15f2637c17d18dd3fde16b825e9cfb12c416b85808afb39f42be4f19848609542ef42d7829e040416b94868afb477478c86b90afa476c92f83d71fa7472ca0485189e331ae42f6837705520a8c8ee91db1f0244a46878c949e131a4c095866923f93c0646585a1119d3bf697180a69da335c40b88e3a9d97173c88b4ec18b964f2a5b3cdc916cd0fd676083f51a893b069af818102fe30021fac3f518693a560a7835521593a0e9a587630c3a373e7588dcf1cb11d8e75d8e6502e2364a097c763025d3526349936492c7258c49f846b124930e66a48c3902ee386a2bec57d1cfb154c29c41c78aee071a73dc5ed0b02098c8df8399043a2a920e5c1cb0c110f461e883b49cdf091487e4e6da37e1092715c6250a320f5c92f4c3182ee30c2620c14f215915f635c8c4104ba095c8ee91db0af9310635c91dd23b63104258925e98831ae48ee91db06e60dbc1aa8e2b0c82128c6204e2b8d720dbc7c1851900d605246fcc66923ba44b43044dcf82e23622620c6af0b96175c1318c411a1e0bda6e3c21721d137162f9842897d305f45f44dc1856a0b923fcc2bf0ff136fe144828d008e177410f82231a692d9e5b380269b07360c3da4dbd9d823bf41668d589b63184433492e11ee60bec64a82bf251e02f469a4d998db20bea6c1c4cf23b9096e12d92de9acb173c98b4d51a6d6325269ec693094646d269acff7004d189634186249a1f0524312851900de0f5c62092cb036e485a136c6831a1d01d6116826d00e9026604c8d351a760b2469e445f97823f4c22f4d119aa234446b882cd1da1311e69c8c471cf9354668882cb0592354250cc5e51431345e7848e83031a38aa68ac137250134467658d65059e3c62687c3df20712fee85f83df113d2fbe015802f00522fea0e3d335038e12ec5a38dc885d70bac32540d781ae2fba676c191031e33da66bcd411d1a39bc70981f501ed04be0978d0f026634ea668ccd1031a06246e74cd19c5206446cc4ccd936e26f254ac041007a37e2543ca9508d62a1a06bc0d901ad2fbe06b80dd01aa30c2244c3db09764834244402d805600b40148bee876711641e883b2998b47742bf858123b6172c87f4ca99d5218747504c9d999a32746de4ca787a2411a64ec19b1d51325e0c88dda8c4f392466c8dee8aeb189c2ba46df87b603ac36f848e992b19a43044c8d8592003a44ac8951e421462642c1971c1d1ba65e087050dd246dc22f8da898b336ac30e8dbc98933a1430e8eba9883497c92b489f8b66081c9cc445d993e227c6f543b38c22117422c83f10765044e01e81128aeb15d464b8ca90336365a4fcc1890322392a3b1c13713f11bae64f861d194d1b7e961851883e739f430e8e94834b1d8c36e91ae8227010401f8dc681331b7c16582cd1cd9017602e8473079211a408982cd18b2378404c8cec8227310466b8dc50133063c0d2405d9892013c089805d1bc207cc6df405da36e1bac04c8ced00ba334204cc18f01323152089c1f103f237140898cd6989303d462482cd1bb9312607a8dc08e671ccc714819b1b311cce0cc81951b9d044e0c781128e1b07e4399436da1220db2373cda30322391a097c139026e04bc6d641ed83da1c3236dc04700e1189e64b8c9d0326064464a40998dce1bac36e86db257e119c04c40d781ae034c06d8c4881af309c06b8e828197189c65e80cb184d26de237846b136d2f865f08cc497cb035c0688be497cf4a4490c4be1913e3a8252cc18f19c527e609e81311a21) (ReplayFast.packedGroup 6 0xe1425d4c9f850a3ee2637cc6f1b092a1e759907d150d32068d6927f25764aac1f5914091533fd47fc88a884c7359413185d708ad31b67a5921d1e15075625881cb1d064aec95580df23f615dc47a822b12d6160c0ea4bfd973e2f7c8fd445f974630c45fe8f711e2e187422f4b35966a39622e5c5cb0ba20a2a618cc3101b603647884c319d0e037475941d583aa2e645cbc171175107565cb8e911cee39c416681d483e707cc746445f9d66117c72d4c279abe18746c94c1b9836309c6a281751a5d309e60d817f1d7d306e6ba8e9d02e238fa5fecd611b2a18746c54bef9e0e3d0c30e8f3a978b04f40988ddc9747398c6c881711d712e7e63f8e6302e63ae25cecbcd02ea2ea259ace2d0c3a399236bc6d707e92c8e6ba8d690592354a553ce6b1ffd29661f992e6808f011c0dd8f0494a33fdc44a861d1c363122516c02b1a6d188e9038622938b3f2417d498587be4cd24b6caed06862a9a44acc811d75168e2d385a312d920ee2f189328a1b20ec74340cb8a1a032a2adc55b090d20ee52c8dd49057349c0b9817117e91d8e3b18d2b1836384a3b1c763183605cc5fe476398623502354cd231d0d145628a8dbc8c4f42ac2ef46258586009a2e1cc271d4115fe72e8cbb0866395a2bec5f30492177a2bcc83b18d914564e28d570592352a286c0d91745128e2f98dc5095a109a244c17702f231821ddcd330306308a1d9c5f304c9026604c8da11966066c72240998766026464f43b3833206546f5434999ba389c0ca8dcc861b379467881951c750ab624a85c284fb22542be8e9c84ef016c02b8518848711345164241840e43420e5cb9f0a19071e6948dd10d5241e204cc19719ed02461cc8d3480c7294454381cb048209dc6be405d80ba48a4415405d80ba20ac21f86ab0d6e1ae41ed851902aa0a3c24883eb200201bc30881c70d26018c1be82ad21022e742f585df04fa1672031c82b00ba10fc35586b907b61adc147849107d638ac30881c70d26018c8ed8f7d073a17ac2ef859d21c6495c24484a12769018e35b86b900ba0f6c14790810921017635c86b700de0a3c415805d029e12bc28c89732196018c4c2824280c7410c02ec82b2452400435c86b7051e1ad441581c70d261aac03192ed02d2024402e82bd0619017697e8e0902d20a3c97692ad00de14b41fa88d1069204b40aa837d22020ab40e7890d216e2fb404c8d110db2036c69c85150ae601721a4c06f051e14644b983d70db20cd485b88b6861b39b4250864a8123018c0b492ad0d560dbc8be40638d5620ac80086b90d6e01bc14786b50c22071c349830d02920554031837d055a02448ed834907120ecc2ba88d087671144140859c81231ae435a83b300c6071c35c86b720020c340aa837d0292015c355882b0d6a1a4c453809083db33cc0ba8cb681230a3c03782ad015a0e2401a88d10aea1134228828104fe02440f68ca901b62cd43134091a37e0e642bc82b9121a026459a8d7c80c70c340aa814900ae1aac41590010d721adc037828f0d6a071c1b9809123b6018c250852d1f4e3df4169c2d321a1018e21788a7015a0eec228857511a2018c9a543bb8c221a4c2ce8d99094646fc2b981bb0776213414287c88777116c2ee8df7051a4b42048c373061a05540a4805700da1aac41590010d721adc037828f0d6a18440e386930afe02441d9c4ad077502467dd84510766024487193591b310246212842923c2128c8df83852566498404881bb25a2009a2bfc373061a052402b882b20021ae435b806f051e1ad40e387b50afe12b46d8457f914e0ece056876318b2094c1d98cd0861b1aac41586b90d6e01bc14786b5038e1a4c28c862512e60f5c1869297252200840828b23178a455c0e7857e978b0dbc1ae93b505c90c3635b86b90a320f5c865805b051e01bc4b986251056400435a8611038e36c418683bba6ee14b2186d0770db20cdc1dc80ad071242c446880af07760ab41bb82811f06126c0f68ca901b6189c0c6819121c907b65f781ed06190eee06b8c5904a633440fb861d07762f126d8c6ab0d721ad4308836f1b32128429683eb1b62116a83bc3eb271a10923b1d0770ec62342858c8af0af52c8e8bb88b706790ece30e8ca884874dac308869307661f2405f85cf003e2c8c56e8242a0ef234473fceb11c3736240be8c749b6b36e40cd8cc89a7346ec8c14ca99cb206246fe425384a639340c48df298b33164633cea11b6a065c7094c5998b204bc30e8ca9032e386a097ce81032e382a031c12f173e018c603907b233a385a613cc6702fa35ea5f9cc2720ee2fcc0c08d58984f39fc61381831a7142161f585ef085141de0be817f1889017e2e8805ea0e70a34930805ea08f0fbc0485043829e1a4c355859a91eb09b47be4895912a31840b98e3e912b05d447a482b912a20ac6294c819b2605f46404ff79fee3a1274ac37522ad38ae2b392d89bf305a41c44d798d7214e26a8c39d0849347e8688f7c9a1f38ac6878d329077347c41d817317e5343e0be8c22998b390c6bc817718c9225635c85390d6e477474a889502aa14647b983d72161225629c8cc51bf21adc0e3837d26d62252662c5390d6e472c1bc83d71aa2343c6624d51a396432c0378d509bf31adc29c806f038e1ad41b7835d1bf24ab480d41c383860bda60dc17102fa306a5f4cbe91921))) (q (q (ReplayFast.packedGroup 6 0x21064208db5274525b64b689669a973c841be44438822110a69ec66325d5102607584092629342647384f711bd33de67b8d088813438c2044d179c32065c6dd4cd981b6336267dc70b1eed2a06540837c99ef34142a18cc899bb04fc0988e00896b190425a4cdb86c23dfa66bc921121a0d04474493f92c624fa540c3170d85280e501891c941f280c5078347150132a62f288e8959f0d0c5674c9d8c2a435264cc67b0c9522c6458944698b3198c304407b83c20bda03cc07b00f21e7a625c19103263282386c1410e1931261b28b5507cd0e361ea83cf071908a62ef808504510c5618a831300e130c67a68f490a863a925e2cbc513660d945264bc586c6515a569cadb15a62afc43f8ae8891b17e424685228fa317e43d1431d8fa215ea030cbc500c236e218dc31d06352fa679e8e9d0a863ce25cacb951d712e6610c8026972b3db42a18f6e8efb0fa43be93f096eb35fc79182cd1db526164c2891c96cf332c0cd8dba9533392c6bf817718d52a56169842d26c92a1e5d78173171129c65f48cc8927f24fc4974a53963a025451446e594a6351c61b81771c31180e37283630c05294e5298d3102e6300a529c17d02e2308250ac5eb265526161b18851a4422c7c8ba484d81ca123a3d5c7ab1cf521064208191031e33ea420cdef0326328a3d5c7ab0322062472447ab9b4a06346f747338e663a1406a8c348e6703640698c4c8e23417497c470f8086012422c46e99d7234340c58e628dcb26bc1b089928c7b1a2c32c863d20990c6e18d80708dbf1f3c7c6460386ca292213fd08f04fd128e1f584a285070a0c5c6406386e6018a2d6c5090d85117e3998c9885a717342ec842680c71424031869b0d86117c333869306de125c6b3852d11ea17ac7be85ad168e182c16982450ff1168e38786032291141e5d88bab03162e5222fc06321024dc21efd41713e10e5609881a284a72e645d841e5852e28520eac44519b9044e081918481eb2a9417d40638226199c24b884102260f7c07a92c30d26199c579850b092e0dd41ca8e830396373c8fd92050aea12ec6b3857709a634f48fe8fcd056a4dac03140f58226199c34983df06ea0e54284849715e603d496192051ace210425d89630aee15cc0ea84d31a7a477461882b508bd075668b836f1952335a07ac11307be0dd41ca85090dca360c349866715e6125c26984cf10823164668825301b207dc30e85a314a62a5407a8d151b41044e1ef8375072a142436186910d320d3c1b781690226141c24b850b03ca1ba425d81d50aea134c5d141e59abe3a0a089c5090d860d3c0b4836f06b21a6434883df06ea0e5428384970dbe044c37484bb0aee1eac00985b3130a4cb40f2871119391eae2698575109a327c17b4113847e1b948b184d309a2133c7e2857518b22bcc955884d19a2094c06b8c9f037a02240fb85a30c3a044c5b387ab14a51b7e284839506ea0f7c361869906ae0d3c24b816906de1a4429e86e50dd212ec2bb920512c62a1c278ce5b031a3d2a22fc8f5265a258c5438ef514a6396c7958f4b189613c21efc375072a0f7c3498667092e117c9618af3108248144db8dce88bf355c1efc45f07be167c1ba83950a1213cc36186910d320d641ab834f06de05a424b850b0dd212ec36f8851039607544c2860d075a2a649c549858d9223d40564851919e234c45f85f90ca6484c32692408dd312c4579866b13091b7e29e84bb174615dc29e88c9118a22fc2358c4b1b15117e1ba839508be1a4c333836f0d6a23445798a511d0602040b481670db3040c694445f86ea0e5428486c30d220d3c0b486df22c61b64741845f1e02134c6248d9319ee1ba236fc1690a7a117c36cc66f15e50e5628483950dbe125c36c866b10a21b64335850b092e0dd4361869115e6210466d90131afa47f47e646df872a142424b86d90cd61b7c428c6932586121c66d85eb1cf91b7e36c866b092e0dd423184f30d861a4457988411a96354c46746d987b61b2447a8490872b142c42883750a1229c496186df16ea337424380550cce1a4c24b8d6715e6210436c8575072a3592538c5090d861a641ac835714e2357e258857a94e31b0c3488d5f22c6125c53892052662019c8de4d7d8aea111422092a89acb134c357885f0bae411a428c50910a21b0c9618d5fa102121a428c46310a213cc4678d531aaf1ad44684d539192234c3298f9b2069214624b837507b61ad41a7816910a2458c6a584b117f5352e25d926d039521468e8853d173d0db63248850826f04dc1b6455f8abe3b12387c1570e1d34de346938e823b04e408e4d338bca401264fc089193d34a6334917c9a4f052c9fe4be581b62f92606c3f1181909e62fe82789a47178ca2843a381a60e8a3c7c0dd0f1d34463358eec992f325c78f47119cc636447988c7f1df21c447724c9d9c5e358478180f71d8d326666f8c99032e32aa5cccbd3031a2eaa5cbcb99172e2eba2a5d3b30a9632640c88cbc86530d8c1944841999e05a22d5cc9d0e9221022bec0850af90ca62d583289a03010401d8d0099ef036406d8f0e99e703bc24746e59eda3c5c30e8f70817309cc06780b90dca0a7266ec0e516e9336e9028486999f1a5489a4001800249ca645cc8b19b60b34667457d8afa3e8a131c2631aca517a323c64715e51c2630a936f0e1132ce02480271b92) (ReplayFast.packedGroup 6 0x42e2205c16908d210245f443018146470c7d68efc848f14b4840820b23de091c7be42eb9f920bac180406182d2018436192c3235a102c26980630aea27b2205c6c30d5a01841ae92c30cce1a4c12e857d1a5a021420584bd21324974119457d86ba09749c4840d014615f2030c16900c2134428586c30d261ab41be841f215a306a030c1690d861a4c33385350d5a0df4030925d083e306a030c0e9092e13b47d6841f02d201845f4cbe91e1101868d681690aea11a44b69111152e08ac126846b1e523b7c7588dfd00c2323220fc41f0a5935be6bf817d1d4d334e2968cd29ad719bc07a4d0f873a12e25ffc66b16291d365ff874c83cb07945274c399a1e30e26adc17d18f534866ad8eff059a3b0a60ac69101d235aa602c4971cd92fd65fa817b030634825facbf502f230521ddc3bb02f205ec6024d6b883e4d42392c5911f1d1bd68208f348817102c1c342a19e3638d40bd8c54841347842148dfb0679048e31e81f50e660a8439286f5024636e460581731b49036606c820898af315c6b54d438c9213b2678c66f0c1104e60a081391ae5033e06780dd19e130960178d6e959f1a549d245ad895e30b42d64a97959e2a5a5f8cbf1184934b6124825d0bbd309e8888b3502f2309c6c44d0198c235d471f4cf79d4a05cc6344c7998f205cc75a402ba48610643e040159b9e340467b8273002a150c6c681711cbd00567568d451d6a0054015934e9a570f1c1de8f5e800300f438187070de200043674d1d9b0a05c47294d1b8d360df21e5d24321c10f261e483cb1ed60f147aa420586de081470e93eb039d304668d85910d912ffe6088bff02e634b2608c17d02e230725f8cc1117e205cc68e4c1182fa05c46084d139a56344a1e4c3c7079104de09b90911a8535c674d8d711c7939de03681189c2710b48394d439d1e144609c813d1a850f261e083c91eb10f2e1e183cb1ead143e288850f00e1326e01e803b193535b674b8e3902e235b262fce3d18be05dc6b94d139da23a62604cd131b3a05dc60441238266048a6b8c17318bd350670785431c79285671d8d7102ee31720dbc1b7142934ae6a0817502fe34aa6a0ce1302f2350262bce9302fa315a736d25d095e13aa6bbc3c70da1318e7208d7702ee318a02fd25d09660bec02f87f8883f03a4a4291ee84330864210841f097935d60bb8d749ab3103c25c4219a49a021410c92c8988b356462281771c4d39ae10386278bd6189a58ac14b215908666e48219162a177a596c26504be06d46e4857709712c56206878ba6b212f2232cb1508ca2cb236fc46b0a921e2c3c4900b0dbd28d686c8a349cbb287404a8b089caf1ad455a4e2b9eb6130c6fe4e1b9b1a3ad40be8c789c2b0fa46cf4e0182ae499a6f8c3610e2250526e8c46b086d34d69738d349ad30d142c24d618c9a13dc32d93d70faa1d44a264d378b3e3fba669d2bb03952d4615b9214950b3c0c76382cd1ac112161ce8f7d04ae1212234ca1308d22a12509c3470686284a15bc7d70fa60adc3ec4ab79c3a51a21ebc5b124be0f5c3444a0782e23242246c49509190e2e1c583b68f8302aca1880ac8f730074a34463d9d0a38b40b98c4c8c7335a4748817d18a918c629484188c3721b45304619956e0d1c51b460186de0be22e4d0230e6e1f02291c5e5042205746e883e5012a186210ac3e50b920d1410a44c58f061f645ad423b8bca0a5c107823a88db15c431e42158c560852234c343068a281a21cc6530735085631b86310c72148a059c3a10c0219742b8849507d22d443c0877f0eca1e643b68439086a11b43dc84c50992186c23485a52626334c69b86e1042a02ca6f6c29326b517167fe84bc8a4717142914cc387d6330a553c2bd154e198c83a427b8bc609ea6f5c0fd239d379687d84b322710cbe158832e9bbb0ac432685c58d1e17125a8c15d16a137561ac84189ba312549fa4a758ae229d2614c66d03c21cea32fc65f245d20ae4158c2898df31bc7564dcd871212bc13e4d3b9d6239640b98c74985b072c34d838883b307648fa4c198a56421258fd17f163e336a5fcd01b15d12ef660c8bbd185a05c45fc4c299a7630a40bb8e0c94bf31dc6c5817d1d651cfe52f873f186e05fc6014dc5a10e3fdc1398a709b7b06cc6e44dbb9b92455262dce391ada05dc62d4d639bee34d2628cc511ac605dc7184db596a605745774d17867a0d724fccd1713f23a9a6d1c66924fa32d26beca6501e92a9e55391549a370f4c94e896a99f338ec79981971bc92fde10282f6942300ac0148bf687db299417d80f50c920fb2505ca1109ee282a65ac06d00ca123a633cd7d18cd322664481991a352dc68178b708dcf1b9c70a8ea3032e36da650ccb5194237b40ca8cf89943065c0cc8ca09b43368467e8197194936460fa9238997f364465f4cb5996a391c0cd8da29b633adc0c68f4e9b43066467e4d5f9abe268a6ccc1930332385a6cac07f24fe076c0134d03808200ec6814d1793f2345a67eccfd1c9606546f84c4b8cc6453a1ecc3d912d51ce662587389b271d4c00f92d69acb09bc0f490ba96df35940c68b6e9acb392c0c98cb893f335944fc8da69b2338340cc8e8a9afb35f40c681891bd535f672281911b4135960c681891be11b9e88c86e69abf261c1a089b29aa733f46f8818f1d4d29ae1af8a6a944f259c513834515d9)) (q (ReplayFast.packedGroup 6 0x30cc5a38b2c80df052c92e89c480bf005401586e30a761ab473a805f01ce438c8c78d2723de1e2a02fc015005639d4073837906f60dd429d86ad0d56017c03785ed26a101be73a80e70e8247ec29c910f0142096c037841306020fb2037c0a101ce06bc02b80f480bf0054015853b0d5a349c73a80e7035e015c37186b5043214b200ac02b0a761ab435a853902d200541b98101051e017413b806f13da37340a3857502920c2468c805e820300541bb8373005614ec35686ab0d6a39d429c8169020a09f41c4852d096649748878101088a4e842f981c2820305a41c4827d095212cc08090ad0c9601ac68f41018be649ec85681010c964fbc13393a100ae06f421f8d62828f4aac151927e820b00541b9802b0a761ab435a8e75020a107c205410584aa03a473a9351221e3c6200ac02b0a761ab435586b51cea14e40b4801500ba04141ae89ed028e2bcc0e5852d09464adc0ea8574828f0a3c0a6410580de0a3c1be81550a3225cc1ed8dcd1cea017c95592bb24fe11342f9905b048e098202fce7508b622bc0a34015805614ec35a8e750a7205a402f836f06ba00540da925d020906d666988571ef904161ae853b0d5a1aac73a8105138a01ec03281238bda1f22082c539089a0d7429d86ab1cea32740414015802a00ac29d86b500be0d743568e7502d2048c92e8104824700ac29d86b50d561ab402f836f002a0d744478123168e05a429c8a59036a08cc17b8d7d0c9230441f89160836b165c1d480f4824705a41ae8e750a76020c082c1cb0a5a443c7378f7c8107020c64a4015805639d48fd802b0a761ad402f835d0d5a1aac73a8015029a02e603292bc804304ac01081052475005602f836f005614ec35a86ab0d5a0d744478123026e097412b8249045614e42178e7502d215d40da8fb51a5a4e24224843b269637d439780b9002a2d8c65b41b58a761ad41ae888f06de1ab4355860900ce053612e8e75028e34b2091c35d04ba39d429c853b24ba048c5a38d2d010a0fc407a4147a21e4d42091d25d0c12020e03589c480bf00ac29d86ab1cea05a41be805f0afa0e2202fc02b0a761ab473a853900be4aac93f844d21a9017e015853b06fa1aac35a8e7502d2017c92e81472522306c857852c80bf00ac29d837d0d5a1aac35a8e750a7205a402f8b470106306c296842123de021409181b51ef9048e6e4924c810739d42be405f82d2017c60d852d082e103422d8d0f21021264966405f86fa42e424d814d05d500ae0b4802b06ea44341bd837900be132c26884cf09a651dc0a9805501ce038404186930d6a1ab40918d830b3a2c546b381bb03be223c12f8ecb25a215dc69a41df82d211a4a34852d1a01048e0b489c5192a127c4478dbf08d212b468040838056017ca3b80e101de039c26784d109960dec88683750a7a22bc09190710d861a7432584ad21a2160202fc02b06f2017c34986670d6a020c26d925d028a04a47e681df05f1091e86a9256810714d4333869301060bec5ff8246849b309c68042478c92077e8128d0f0a59020e333869305f619242768251162a422202fc02b06f20dec810910d06ea14f436186910106017c0a2874109c6138474480e10246077c8098243a3fa21f20efc5b31fa63fba091cec11d96116a053cbf518a1017e01583790a7a017c22880a680bf00ac361837b06f214f4886805f092e442403086970cde0bec15f860927fe4cc2053c66f1a860bea041c6910a7a443464080e70e8206bc02b81df231e029c2f893ff003a006c0418e6919e101861d68fc080bf052c0d7811900aa0182015c16900be00ac0918c2d0d6a0dbc13e85ad217203fc34884d90485048e0b4805f005630b435a869102460d6434c824709a22bca123c53d0486137c2278449075a136485685df037a01ac9984243892e497497a412380be1ad4015816904fa1a5c29e869106fa048c07184550485048e1be816900be00ac616925d0d6a14f413e84b3181a16b424b812325ea012426f8247006a35aa123cf211389048e29e816904fa12cc606849724ba296497d82a9024601246b541239f8233c2015c05f0d6a14f40b48123049a00ac1b78246849b375424b8c810d6a306c88484bb06e6133c269806324da15d44558983133e27bc4d787090c062142123cdd524ba1f040db84d10a1627120dbc4972151048e02f86b50a7a1a5c0db824d0a5649e429e8691024612b47e28c0d048e021455242478c1a2fea091c83724f2125c25c8247024614f2126c05f0d6a14f429586970ff24d3460a82a9049a18347c047f99a36017a123c0850732217a0dbc52b096630342578697092e1a4492e92790246021442f4123889e4bd2030c023003635aa02fc169092e018402f836f071242e407f8d670d85017e030849702d2048c1b9827d071214b492e84af09661b0c34986670a6a1ab42768049215a359c65a805f036e3df202fc5f300bd048e0308497097e05a4123935504fa072c1ae925d04561b0c34986672586048c57987f88247121c3d58123136e34ea3fccd51196a42ba123c4970a5a0df41ae85f30d861a4c33386ad048e133c26984ad1ace29941f6821d0ff1091e2968497048e4974687424780c20df41ae86c30d5a4b0c33386930a5a125c2768d0f009217cc8568cb500bd0186030836f02d21b0c34986670d5a091c60d857d8202) (ReplayFast.packedGroup 6 0x119c4e04277826209da1b5c3450a450da63038df086cf1ae46d1433380863652051c1571b41003e098800e80df028c03743098c820db2183c1410a210c062f190c485d70bac897400f8322003a17dc0cd0dd90bae2de85ba824304d409042e58cba1dba170c3bf17350b562e58bba85731b5c60d429586c63b6207bc1f101ed09de0c781a684c3081c170425f882e101212ac05b00aa1242114cb9d175d06e67e58b4505ee19b49d541b582d21c2c7e7417d868a26ca088c30f168902e6337914f09b63f2a048c375002a0d5c04886930d85024600a8091019605f205ac445090d02966bd8ea102e23912048c17d002a02446299219024e4a42048c0a502fa1a4c04886ad221e3fc2048c17d012202d400a80ad00ca2f9c62940b5802a02941a580b506ae1b0c1b780b90a5a1a4c3a590290a7102e60b4852d208e0ad490c811114ca36f417240b5802a0d2c0b481ca814b175c2ed85d1002a024405a92ab08124e2c05282d5017212a432586ab02fb00541ab86c2817317742ed85d1084602e435584aa817317742eb85db0a7a44dc29d40a5812202d48718065002a02945f3801518a6029605c8091016a438c03285d70bb617449c584092556029400a834b02fa06d441b92910bba175c2ed85d1056a453c17a82e5051208a20dac5d70bb617449c592f10c8249320bec0650bba175c653845b261d02e604880b521c6019400a80b917ce024400a80b518a602e62e885d70bb610242ee938b0846438c02a92ab010a005429e845b08260ae426c853a816b176c00a80b9016a032e8298c52816b0dcc00a834b012202e41b780b5193e044205ac015069602441ab80b904aa05a41b785790196097c0b486ab002a176c95b81370e9a011441581f5177a1a7c163921902220c1c26d81b90e5a1cc429685390dba1d14383908107ee04041ce842f182201cc0be836b016a41ec0d381b5052e25fa0dac8ab09ee27320bec1f5060e1cb43a286dd036a098405b836720f6056444d817d17c509861af8297141628320dac8ab036a0d7c56a84f715d1097e00a8c53017109562eb85d103961aac6a441b583ea0a7c7e88306827b04f412f40b98bb600543a5853a81230d5400ac01501723dec048834f002904961a389a28123024405c8f7b0029024600a86c306de1aac694809100ca4a448a94091802a024405c834d21c63ffa076c6430c8d02e605c8015069e02441e5923f002902e604880150d2a1b0c35591bb2309024607680151ef60dd4076801514561a54048902f07120cdc32182c5215a42e46a54091802a0d3c361836f04aa0dbc076882b06e615e45de8015069e1b0c34f86ab017251c45158695063e41247ff82bd1a52304c83a83690bba089c92b8747005a1cc413081230e9a004461c8c110402024494881b481230494048802684c307d405c80ed115620844ef8983133e264c14a83050d9e0ee427d922d0e9902e607680151ef602e492e801504c20dbc6944261802a0d3c36140b981da00547bd837501da00541c4834f0d861aac1b9836f0d5a15e44158bbd07120d3434a90491ffe34a460985d1044e495c13080c70f9214d405c426184c2064c0c68be302fa321a130cc8920f606641398c0f1c0e08c416689f684bf04cc0a08db684b7096c0cb81911c19096e6d6818d1b3504be668812f1b55093615e866f046508162229066834b023c0b340ed802a430c00a81a504b60814126910d204250dc704852d04be03b470181af04c23c8497b90b70a7a192413b8bec84c343c43248d0e849b0934929425f84b64bf400a81a50d861ab412f94690a590816704801504c20812126d183058a42da102c015034a09341024277883612e2126cf770e16040c1bb824c840b0054704820504c31ad480e853a840b069400a825b0a5a0df41028f7c84b7069412d801521860054361837904c1099e0778fac84c33ddc9dd8d2884bf3b2c7f5425d85ee49540f1425b802a430c00a81a507ea3ebc3618255a4ba34a20d2c375034a3ebc92e8015069e093669486c2834b00541a7834d034a14b497e94688493178430e8c2a83ab443c22d41a5802a0d3c361837306de1ab412481a50db2460a0d2cff70c7207d400a90870d860ccc538828d04e6075409b908714e206948848538834b09cc73f842f0076386c1e381a5186a064c2a18990849318e47fb8015210e1b0c199930b14e20a3413981d5097a005412484870822101c5674249802a1b0c98581d506661a5429a843b159e110c2b99069112a386c8b68673108226520eac4f303aa048c4c941d5a10e29c4420819325623ad20c4c18903aa32146d7421982ba26c20efccff0e923aa20eac191031a36720c4ce971bc6062471c41c3978a42820ddc1bb142906f60639431018906ee622861d198906d69688fcc82ab33bc6f181951c7105360178029185d051e0fa81ef1d9100ae01589b08247018c02e41059ae21d0c0c08175183904066e48d0e81eb15dc12f406f8be611f49b3805f89664e82015c15d13b100560b4802b0a7614e473a86b50d561ab400a8375221a0de402f806f01ea0384226810121aa048a07ac169002a0dd41bc805f005614e429d86b50d560dec037910d0d5a03d4080c4691a0239d4296910f0c4e3df207ac6e3204205a452c80f504be40840b484bd0aee0e74983824c81eb14b42f99081073a))))) (q (q (q (ReplayFast.packedGroup 6 0x177c254830907e60b9a2cbc6d31192165c29d8b790ddb4f0400a45978da6232440d8597002a1b6e35e89e28da71b4c4f146d7a67251a2369c9df10361ad44f285f90da60d3c92189d5137a21b480e89ca8da7277c35a89e50bf21a4446489ab0da60d644ea816916c6216c4e5874b133a0d0c72046d39356277c35e89650d6a279432985f91192260410886d30a562754a12899d28ca43d2369c9ab1302277c35a89e50bf223244de821513a91b3e8fe84cd268d0eae42e853a83bb19bc82a81e11eea183c0ee822307563444552812922dd1aae1f2848c8d4f0f1c8f346a3878e0504369469d925224440af88c28ca3006c73b464781f2338231cc4451099189e7608ecb21a9182608191828c071dd427f460181fa460a2f0c1270cde142c27545c99112329213cc20f052e09e22e1ce630aaa39622dec15d0d4e18d4319863b0f064c6c2e385bf27b916ee30a860f04a116b65b584f7115515362348cd6815715442a680aa8b3b40bc85b82a3011a51aa2cbced721b91606022908c8afb1d2c00a456f819a036c21b452988aa15ba291c511161d147e1aa80cb8196455a288cb0b0a22285c35e8b0d0d6a2c4432989270bf226e47ce8abb0a3351d48614511a47a2c2c35e8b0d0d6a2c443298927151226e481a87d315562c248b3923f1575138e874909d018d137e1af8365124513463c186c70ee249bc2a3854519b240da16bc8ef248e23fc47982d711fa0d6445e8839248623c2267d21307ca11bc265d0df0fad0b5e16b922311f50b5e47c88fd248e23fc47992150fa62aac80587d70bf223bc90f88d50fca0b5c19f835711da0ac4196851b1fc211b447888f71efa51a43369257057e180216bd24711fe17e44799235248623c416b90f288cb1194237846b160912ee32484a905c512ae18781b8894f2d140d981b8894707048014491a87e149210ec21d173103466a38c93031634c2006c0d108660032211d0f71246108c57244718a9a11521d3cdf7074e009a22ac529015511260ad8c7c8433056c10c441f892e4e5220dd3ad0f4910160fa91070615100e072909487cf056c0ae89b28157158429380aa879b084c841436d83a219bc5c742ab8bf217fc5bb40ab8d7202aa13ac6a1209a196c4a54187860619da055c0ab030e129c15586c106da153c4be892111a24da413a436d815625f41b689748557061c25380ab0556464c4be841f0c0e41241f3436d8bf2107a155c54f030e129c05581570d820aac4be82758a8225d44ae827512f10aae4be91530cda107c2fc87de81571ae4360854f0156061c2538405055508560ae82148557100c4fa89f11366194c1b6866f09ce409c09383cd247a0aac4d1839b132e17b41e68217266e094430a93ff051602ec80786da88070e3c4ed89c1130e26cc04a85e702fa084420185c90ead10160c384a701561012092c125130d10168c9836d883627b2055c187096602ac0b4854f08a902ae2a7836d094e12cc8c986e5247e02aa1b6c54f0d8210142248b5d164a2e0c1f2836c8893129c8c9840502ae129c259838f28ea48fc8a980ab1432194439f833f06de11c42fc84490d422c5c5508a230fae025453681c1158511c65958b65146e0f942908095286911561f692bb0dc911361a591008887056c9b48ae281574384055440596c2056c20240aba57602ac05685a300360194095443f86c60d9452543f195fe0d1451941878d82061c4558b5d12ea2c941f2836d0d722e0a1b6c9ed02b6194c29087850f0641743ec915d14e60db457d93c7209a2cdc3dd8b7686db27b4329915d14e60d8c7c586a3145e4cdc5bb41878d82061c35c895d12f225f446892150fae17e441d893307ca1f4c805851d0c6e401c106852102be403449041878d8215042a786b9030e276c5b08b6506da2b8c1b192650fa62aac7c59103144643ec550436d96c2194c58b92150fae1f543ad871b0ea248fc15e947514464ce4550809527ce3fec3268a61165e4c84995822120922d545ab85cf21c20dcc2d083f11905061e0c384bf092e110c4f889f5105a270441485f90ca6178c1b683df13d2493c4d9866f02ba139c1cf843f27d10db64e083e50bf219ac91284e7138e0db41cf922b16b5110e24b84bf02b6101413a88b5165622e492785e302d2510c59d922516fa17dc32a85a10cde139c1cf8413087f1e547f4879920161ea43e2935326b6187c31684710cee19d40fa844284eb12fc2fc8653242a1f5c3ea87d30f321e1c3a8900b0a3e499c290862d0b6e0f9458388851102489413a8b20880b2e1459383e50a421e0c8ad87d915fe41348ac8b7b052229da0c3c41b02b610fc2248b2b030e05a47288e5b07f6101461044498fa2485458787d307ca50020c3c41b02b62d3c595926f0f021e143ad871b0dfe48fca3a8a370c324ce404a8ffb27ca061c59d8a7b021e4cac82484b90e4e021c7d44443828235da20dc9f50bf2106a21fcb4d0fa22e1221dc613054602bc8a1442382b631ca210c5c72889107e4ae893310da254213fcb8d01c609fa20dc9db13a221b44e044138bee4f62208ca7906be2c02206c9eb13e50d461c4876318720dcc206424986a2170c1b98248881b18742bc440b923e0d8447d440784ca0a8c7cf4405a5760fb21f8c61508ae304414543ed87da2dbc70c819919950fb65b78ea6879735bc635436d938e) (q (ReplayFast.packedGroup 6 0x15842b2855d0a5114ce1ab836986d2490c461436987ee0da228fc6930a3d005e00b8624843b005c10e40c3802e030a0eec01703b914a600b85288157005c05543a7802e0e9a22ac01708a9040600b81008413005c104450f802e143a289c0171b750c6e00b831a862b005c18a448f802e333223fc01708fd120e00b8fde872f005c1cb4463802e4b4a22cc0171f250e6e00b8512854f005c5524279802e3b5a12ac017090508fe00b92a683ab005c702416f802e0a9a0b6c0171bed02ce00b8dde80e3005c6e44061802e3f0a013c017004d016e00b807080b346ec0da40579e9e150c7a54055a612059a024d26f0a420f9429140458bee168420992450c3d010e334927d138d00662f28278802f1fb435a85a3002e205402285a300860124030801908b2204a022c5a300ae015402c805b104620c4851848f0fb20b9c363804509e63f72022c01900c20124021804508d61e542e4401981661ad400c40b38166006600b80190a7502ce35680b30032005c03081d50a5902ce00b85a300320b9c411881500c208fc02e87f30d5a11bc0ea88108033005c03085a30ee2015c02a805900b6006441187dd102a20c45a3870f0165006600b85a3104620542fc801910262064436847b1021006600b869f28fd005e0248019002e01140b684e90fda059c1cc416d8a0a226412a80610b461dc402b80550092006400b804300b2016c1cd8b4717aa118c0b68823104e207c40c880f0b4205742bf87c502dd118e3b7839b8b46015c02a805900b61b0c348882710620e6c3dd880e8737194c2d1877110e620241cd874b1015095602b8055035d01863f6848f08c6006400b825502ce018212ac7ed091e09542f784630b46160441180632465118e231848f8d7e1fb2231c7ed04aa14ac12a87ed0bde211c2d188151046015c02c805500b6118c418877127ae1f4c805880f24e22062231c5a310321fb423186b300aa016c393848e88c71dc42d188150fda118c12a86b10122490a231cb470b46207c41187ed08c614cc40986bb07d219e441340b3903e204c40c80b30ede203a3f6c82f0b47015c02a85a3035e010c0228e090ae91e26030853a8b471e242d18043008a38243f647f3809201147158f668f1315642d1c5a300ae01540218045035e1e222d1c0450086005c00c81670b461fcc3facda71972066c67e47f38ee2056c0ac88668b47005c00c816700aa1dc402b80450086168c00c801724b628ac2b281191f462aa23ddc66f0f751fbe75b8d5b1b1d1fb62a781c68c4717e431147e58d3e4f5c42147e1a0d649923efcf9b0d411f1e77087d68f8b14d4409470f8a661c3a3ddc2bd20e90756024804303aa14e20b7c0450086012422c88130b46006400b831f02dd1e564458f5c8f1338242d147718032005c3c4877102da010c02285750fc11e263fe8225069e1af43fa878902ae1fbc92187ed0fe61e2e1f285f91b3d1e268bc87fc8eeb181470a477186f229923b7c2bd0cd241d23a4c5fb28211896084862502c91d1e329924124c91d168d189ec8e872c9c5a68fe716c1087610e90fa8aa30fac2a8472780860124387887904a918867358f7c8aa317cc2ef44918bd64cd2238c60715d50e1e2fd83e308ce10da061c55108e1023e0478a0509221882047c8ab153e1c9c3a18965011e2ad436180c324862a3a061c5e507ca11bc396875b1ef250a2047c72704561244541905710aa1d1430993a7216e40bc0478e1d058a030c6fb838726551d1651c82970bfa083c3a189650e4e08ac2488a83153e0c0455b8a8e8e4f08ac39389650e871afc559472789222a0c2a0890b13421c9c34d86d70a5912465599473153e124454783e515661ad455a88ab0e6311bc2fc872fa1be1cb63c087d7107a1472248c9a11566395c54f849115651c9e4b2801506ea3572310d23f150511765f08ced08b9132e30a8fec884306840ac83431c320dd472043fda0a6310427541f983ea07e431043998d7e018692786ff0a561af41cc84cb0d6a0c2429e80611262256c48f883912f5018639384970d22108449a892312be178c23783e522661e04811875b0f0e1e241fe8545071e13cc844905300c225c443a9062884317e490a87d70842245c488869d87ca11bc86f4421a42a1f4c555900b0fae1e1c1b1872d12521a742908421275d1cb691391330b3e16848b189568e4f256448e8977107224ba384c77b15c91c1e6f9819519fd132e34886bd0af90e6635e86ff0a561a442be83698d7a1ad446688c71186233c469903907ca48542fc84ca810b0d04042421d87320872042c8d311820da416b4035810a00d237fc6ff22124bfc35a853d092e1af41ba869101220dbc82980610f56234c465866f05ee074443846ffa5fe1ad4927850900c602444558dd5206225dc466898511c91b6e1b1835f14ad1b4e07094828b2f03bc88244999d02337c0c58e2886131ad4173895512d20c24921892b07ca12645b187c71231126624c9178861325a419f85250611126635e86b505ce25940b4815712aa25a43298499069e4bfa24cc69b0a5624ac1f28c4921d503462d1905301a1060670c8e4102fe06046988c2120a647ec2d143f3892e4862184c34f12310b9e4f186d311921b6c04880150b2e26ac4ea89df10361a44921874b137a272c29d853906d648643088981093612642f8835b043a) (ReplayFast.packedGroup 6 0x199c35785d70d6a0b9c209841f092e0fb41ba837b221a408419c8b4b08ce08fc231945888cf175c19c83091d82289c62d8caf04e6389a20fd13b02d1104e33386b70d6a29a4896830907c71a4c04880cb00290eb62cf871e870f490c295812324210c963028436864706a438e8d328537167c840892c80eb119c388829b064601d41f185fb0bc625f44bc8653278e1f5c3ad87650f0e10d430f839f0b3e16844b7866d08264ca203ac6c105360c8c1fb84870e220f8c233897d06121a2c1c383ad17b20c9403a872d12b90eb6233871105360c8c4be83090bf613cc28489510cb61f7a1c3c3f70a590c9637787b1244d0c8e35b832506460fdc1c38555090d0e1e191829b0e22119c1c3924707c6178c1fb83ad12de168433c937312a21e1c298841f06110eb630983e30cca09ec3c084fd061214c44ae808512a21c0414883ac89fb0f8c1fb841f8a821e343c080850a5a25742a285490a4213cc0cf876e870f021438880b1070e1d7c3d287610eb20a6c38885fb08ce178c30f946f0b3e23a492f8413871e225a191d1dd08260a6c3888979092e178c19184f312de168432a93730f521d4433a864d1ace0ad44864323883e0e7c4b786550645104e1fb86b9090e1c441f1846700ba0c948ee86db0cf23da427b8960864b0a6c4bc43238bc61684209876b26e50bee285859a85371ad40b0c6bd0e22119c0b0897b07c617ec397895a82c31afc2b1871107c617ec23383f7090e0c2486f87810f1a1f5c5ad87ff10020894491868f12be3e84290904f0a8a152431b816109fa0a6c19183251e650a6e1f185fb0bc60a6c3ce82fb0e4d158e34d85628e4f1d841c345638d7e158a38ac3630109158e35a83f7090e119c29e8f6c80eb0f8c2fd85e30eb61d943c3879f0802422c03a87488ab7121c2ad85628e23250c38a89430e221dc44a287bb12261c9c16b836124ca1f5c35f893b0d3a24e2393c7bf11ba1dc44a2894308ce178c1fb872728161ea47f4835905464cdc3ca82d48f7f1dc43dd8913128a1c4423385e30f7e0b5c393923728151efe1b082970fc11eee28c89428f2b07442c3893c8ee31ad44a14711928617e4388476f831a30c2393c59f0b42471449e47158d7a2502388c6b51289119e233894307ee1afc4b1470f928627844b746ff83a246e2184c30912cd148e4a885230cd7253400c89490d7e2542291c6b512a50d3e308901084eb1afc18440198032148c4a886ff0fae17e434e89468033254437f87d7010a1a7c13a870f05ae0d9439084610cda237c00c911b0c1a24da13ac5f904ea1f5c3c3894b0d7a253c2d092270a4617bc29592431baa50841a788df120a19ac48a470f92a6183c37f87d70f0e1a4404285f9052247147ba866d03c224542cf83d3244e148c7df91cd11be19ac39d89048dff485435e894e8ddf1e943d787cf0ebe1b1c87746db8d6a25422b1c56308a907960f28afc8b3b0d342ce41d383a61c543df46bb8a5e4fe2359cb9f0f822e8a358c15b1f0d19ae9e983630e211966235865915810eb635c86b515d9011e16b80471482290c24a86b10d66291427b86c51315011e0238a4f0d6a2932023c6b30d62292402383ad1235011e0238a490bf21ac433586b316b61f5c5218a4d148a1a4434e8a3d092e14ac921839d0c96018c84c4047808e1ace35f8a4c808f292402386b1075b0eb43eb9214875b293424b86b10b4229143c39227147a14ac92180632151011e5228a3f0d6229245268691097e246c523866b0c1a0eb4809859f040248543eb8787244e125c51e864b25a217bc29583eb1006011c9b286ff27391ac652586bd149911b624a846c8c6305a45d140d197fa2e8c08780d08b93118421c45a39c2205e469f44398b4617c435e8359247e189421c88f1122224c41b092650fa6402c55589290f96230a21cc5f106b2189491f85a30b9248f435e84388c4b18541519340887305a42a080150872189436d84210b7a2a2a312c169157a28f40ad83651c9510e64cc89bf134e10e44c645c98b460d64318923f0bf21a441848abf1626216c291874b151a0d0c29282e68b47168c35f8b1c8b471af4112923d1592150449a8a93002a270c2c8c169084113ee2a18fe4853717f423783010a8a152414cc29b053213f427d903c871b07541c6458183f62fda2bfcf8f05ed1586337914e8abb0c3c39d82f70cde4c7a299d3af0c760d8c89043a992661ad449a436999320f4c2c884dd21350a9e2eb85d101ca1f22152c509029305243774085810a23420c3c6072315021604288bb0d7e0d641b440858a6622fc0c388c10562355c0228084830f14cc8614045830e22ec35f82e71aae234c35e88cf008a23143028b5b0fae1e1c46685e508d6187c2cf85a1238a232a022c6151aae411435e86bf05ce234c46786530a6622fc32688c1030e22ec108834105621a4446685e5206a1f5c3ea87d30f321e1c3a88aab065a055c2f480350aba177410f82a711964cc402285a100ce0a94222922721c6306446142a79eea4c841d482a68abb1e1c2f28d5711a617e434590551196231c28d914a830f0a8c0c382171f2e320414641878546355c46986bf05ce233430788cb0cb217d430a88c50d421f64363846b0a92067c2fa860f119623346ab88d30cb21a843ea87510a6622fc35e8359119e0df432681868a671afc299454f8a9e))) (q (q (ReplayFast.packedGroup 6 0x3542a0803d005242ec04a847704be396204dc37b0005003e070814b1752414c0078371050202fc00e801b09560462007c0e12906307c12780291752414c6d280e10296520c71680d50ada39642a0803d026a0f1c007896b07b20f4c7278e5307f60dfca40400f9cb238b47328b3503ee1e3c23c826b085e4632001c03905ba2ea48298da5183e385c13e809b058e0b7c16d8e1f1c6a036400180f3001e18f2079c2811719000e06c803905ba09f404d82db1c6a0b7c70f81f1058e385c5d490531b4a307c0018e5f15e6003c71680e303fa0a043369288801f08c40078e4881b300e416e827d01360b6c71a82df1c3e0b1c60f8e171752414c6d28131007a388c0798e5f15e6036409080f9078212c472740f983e2034c014929281b306c46d281f11c2e034c098803d01f2396406c83bd0782394c72784d5219d03e61ed8567109903ce6d28e2303e2307c70b80d3026200f4014800301e63964072906704d6323c38986cb07720304833801f0116022412040f3836207c41e380d983a62ecc1358b8d1c59000e60f8e1701a63694217800301e5026e01c8c1f1c2e034c13e82dd1752414c6d280290136007c00d808b011242e408c8e3500da053c72f81eb01b203e45d490531b4a04c401e81bd048239642a18d7705c212fc1d78e52848300f45d4884d0a820b8472992d7076212fc2cc858b0da2177c1e185731c9d036616e803904fa026c00d90b91c6a07ac08c814f1cbe0194036808b183e385c0698ba920a636940988029048218f412581bd04d60a1c3d582471c3e08c406c85410a86213472c424b983e034c01480f8848b000c7294241850203e406241eb83d607c40fa8e231c3e092c716409b8072307c70b80d305ba2ea48298da50052026c85c81191c6a01940a780c1017e397c07c81eb03ea388c1408e2c81f303e4090ce59088a398a07cc54305c203ce72984511cc5026e01c80f9258e396470b81211cbe150c1e382dd01e62ea48298da50136114472984c30f561dca04dc03901f24b1c72c8e170242397c2a182dd01fe008c60f80d31752414c6d280290182090403482e10136394a120c27d0072412c31e836f02d707d471a4121807203e413e8ba905ba2bcc2a9867d012103e601c8e628137136494540778892275c56f403984820dd416e8039150e414a01cc24105420b741ba87ab07ce03e403b8c79026a026c1b793550072338461a86f90de21cd4381830b0ce203b40d383730e6503b62a0809118fd026e162836f26a901de150824106ea0b741b79355058a0a84120837505ba2a1c1f38cf706e61ccc31e80ed290e19f4252814f01f21eac9aa8ce102d61be437b82c70e52046403b826b050e0a1414f829d0456345c92b86990d7e104c2ef82e701220bfc118909308e631da03bc01b28ba4b4201cc24106e60a84120837505ba2a1c1f3803d26aa04cc07c87ab19c21bdc379906d058a01dc0b986f10d4e34ec04d8413005218f439992a102420fdc01c8eac8137039416f824b24ae1ccc115824504b22fac04d843d1d560fdc24542c583e207d4209824b0c79090616e827d01c2052c1d1841f20a6105c08c82c529061afc00d855906f602fc120862714263d0220fcb8902f62f3220bc2c707460a841208281094d0e8e1bc827c85430b742ae841684830a841d1824102f63b9c79a441785ba105c13e925d16fd105e16e80e102960b14a4181190ab20dd435f837b003602fc2e5914508d23d02209ce7102e630f21f3cc0b02e636e21d1cc0b02f6379a18dc3e713b50b16070814b24b6046400d82c522ee02fa16ec1cb05ba0dd4680848902f6300216ecd2f183e060c68083750395097e2ab8e628483302c6268c1f18d205ac62a400d877a0032080c18d0109027e059938680c34204030839d013e191447a84b8813f17ac1ce8d4d2102027c03685b30d6e050c04f806d00ca42042f5839d1a9a16cc18d80eb00c2145c68784bb1efa0724080903b08f63e241208375010a14ec0b483ed062202f49444241873a027c840806d0bd635342d98143013e0194036806101d611ec840839d063640ec28b853b1a1e19ec32484bb21363e240b483750dca097c5564143813e01b42f5839d1a9a42047be824124ae36042d9409f80c203ac2f5839d1a9a42047be80e92742027ca348241003a3e8c36486850286128434041439efa495c84082412632343a04fc39d0bd642046a6809f01d30f7423e805a813f0e742f593a1255603ac295847b21020fac04f83d3083d027e1ce85eb27423df40e48d4d00b6027c0388c4b0921018607584af0a5617ac1ce8d4d21023df41fb80e907ba11f420b85b300c2016c09681170286052ca34925705ba1a545d0835d287a15345e58bad17862edc5e48ba7170e07ac1e183a285bb3df484083dd0bd60e746a6847d00b6045c12084a9193103a61ce80eb1efa17ac6a693a108263ff4840847b0a560b7c16e846301d2039c1be4463a5560fac7cc8af9083f16c422d86110d85104e03281170f723e8a075c5eb073a353484083eb085640fc0758fa307ba3e6400e85b30a2e4cac08b84bc806f08c401b417f8b4605d40bf8d24867332fc0c6819319590bee18486930d6e15f424b86670d260ce482982fb09d50ce618486b723ba0b9c209826b083e4b0c19c927f20ce03148c686c9177a0d441af8bf88673) (ReplayFast.packedGroup 6 0x6841a18e0f15ce38ea087c541002a11bc1fb82370ef626944e98343092e38ec2ad8013081a390c36492b481a7150435a82250d7a2bf4518923d002a2ac42c889ee812737940e682bb06ee087490740458d6a1afc069830f012601141d485e901a60d5c58c9421039a286c099819f22ae0d140ae810f030a1bf481187370e46270a099c225008a0ea458e80d306ae024c58c815d14360d144e181690342383a069c045163a0ea435e8015008a0ea44e18093152608942c840458126089435e86910bde034c29592431baa1afc1b99421067e0114475897721023df40a187e7040e070492b90ab04ee0c8c2ea828b05ad0116921852b02ba024402240d38bde089435e852b1baa1afca1081b7002a27740b48b5308422a8a049c22515921afc11286bd0746248c21180150a5601160b48e62805f068470c402b812600bc28c802b0d7a247c20583630089024e01586bd0d6a25ea017c6b50d7a00ac4bd851900561af4017895b00561af404984611261024e35e88ab288e1f4c555802b205a24c412f9424805f1af445585f90d7e25942f1846f026618d416083e5135a22c43c1875d005e0f14863872d080214742a291950f0e024c31b80d3027e503c803829303ee083411691731f2e20fa099c6bd12b600ae1cb837f0d7a04cc04788ab0d22146401589d90fa21d2c4e743a38a5650921cbc6b50d7a0dfc4f943879c9a391430e8e2886ff1ad435e86bf0a3205a40158133011e0d5c34892430f1222ac4b2818120424c1c7258e5b08de2ca41b18ac482671af445586bf12ca0b1c00a8519005605a41bf8e630d3639041a181330ef6490c562437f8d7e1af4163801512ca14640b4837f084227621bfc6bd0a322b821b8c5050a510cde49f830880eb24a403a89588637227c25992fe86170c2c1398a84861733ac64982cd19a90bfe2e993ec806b185401a42e189ee2bd216ec67f0cc6326434442db89e23aca130c227004d082e105826084ab11fc12a897700ea24d2167c08505ae3ddc26f42c582b60602160c3e508de4e4439642bf802a0212153c2bf27910a862ab905084cb085c13285cd0c4d0a7e5c08ecd059e3c6a14ec54f0d8503fe7d790b901fe0cda146c0ef28f1015e02b8ea6850b038c5aa90bc84df05d4042426d87da0212075c8e504de09b407588eb00320e747be827707de23a4921828500ca32d47d28424850b0e742f58d4d1efa490c1c381230b8909de840839d0bd6429c21583dd23a109be07588eb0d2600641f586110bd60e7413788a684db03ac35c88ea81d723a400c80eb11c6436c473826d0c9a5094122426d91ca03ac47190db11ce48543ea87510ca642042cf801921a619d424b8d0904e903ae840859f1efa0e7400c858301d609b446e90c91f7a237a137c409085506de4ae81b70d6a257a127c6b9061106de127895b12b200640db894712ba509435f82451ac20c220dbc95912ba490c35f8063036d093e47089590bca093c49c86b712be1b0418490db2102255c2cf865880330064295895c803314ac00c897d04be09bc9e0824484df097c16386d684bf006429383090a5625f412f852304de25e404284f70cae1254490815f24de1dfc3b690370236314c122854d1bb909be29580190d6e25f212fc4970a5600644be826f128614d412f426f892e14ac00c897d04ee14ac00c826f12f909de90c854c84df0fa449088e904221a4c3a582450562099e042904f20c244fa12fc01300c1006629582591242149c184895d003225e4329825f05ae493c3038951242613dc26887d884bf14ac00c897912ea14ac12c8921195248543eb87870a4e0c2429585eb2102330c2cf941f1285006629582591242149c184895d12ea17e49278aa726ba006212cc7150a562574042824b8d4a1f4c55586350f0614ca122c90d0d7e2434122890900ea240418489030496243c29586bd011e2d6c6ea87d711ae1e1ca139080849f436c0304245921a2424127824b121e17e448386bd011e48543eb869d048a2402127c3090d7e2432125c6b51219091634892430a56050e1f590811efa1214735860d02850906499807512e9087e0ea84ec80930fdc02440cb8d26032a10cc61912f905fe0bf8d6c83db000c0f64035a61200d20f8c0cd04ed07ae061852c83d3176c15341d3892e17820dec55704cd06c616087c2810719a40414131807e3592000c131000102ce0598396833b2d7457d819d166d060e1eb925682fb38745aa825c829f0d8c1b28046826726c435e89b2824310fc20841199e6e35fc0c18c6a805700ac10c815915c103e60be898681b3283c501409b9bd239040cb8f368073000c5d4803904522e4c01c8baf0316176c2e9869506e62f441468bbf04e6262c0ae898e80731a545c985db0ba60dec1ba8bd1177e0a345e6819904e60c844c54003800647ec01c809b06de09a204dc00323f64aac01c835506ea49745cb4039800600e45d491fa8073000c95591911902003e221831a800700e416e8003001e052c04d801b0aba046204dc039013638b416e8003001e388c724826f1752414c6d281e9183e03540709483277202fc21786150516177410f80f91cb2036401385590ad6419422b40d99752414c6d280d902660de471a40d981fe008c01e8029175203643c783c7077a399472f8e5323c6521a07cc42f0ad211041228e5e81b3)) (q (ReplayFast.packedGroup 6 0x24c93283430fa62a3454d900b0d61034e56d878b157d02b635e869125fe0d5c022801505ce05a41ba80d081270b9c85a905f24d501ee0098093005501261ab9243008a004c01586910e960124569807b01272b4456a8b510a2101ee01580130ca613dc03d809315be0b8455e4093805613dc00983570222070432984950d8a28d486c8717135e1a7c2fc93d7056e1f44863843902e605d42e385b7047a2822024c0130d3e01241738b6302d2024c04ac3631c950126015804909ee004c1ab9157022a1a443a5830f0222490c02286530d3e1af497f81c9097612cc86b90bf22621f942cf86c9256a1f543e987d90eda1d4480586c70cea49c42a2862d08ca131c0b68ed5023606e2024c0130d221d2c1ab9157061e490c02286bd0a224bfc91e84bb0966435c85f86c9256a02b404a846f0092287472e834518b9025634f8b3d143e29d44f3407b910e1f7c2fc860515990116022807b0746091203dc04516620114009807b05ae00ac3298095287e331a04ac0452486004c48e802b242a1f5c3c3871b00f60b5c303833f06b2236414b85e5094606a2022c0450fd6004c03d82d70c0e00ac329869f125e034c2cf85a90b4e3fbc0e0809511b644a480486bf087209144888309124a258c32682b106c24f544248b1f0fae1f5433991950eca1cac1688d1512520fa42b74095808a24bc015807b05ae004c28c891106c24c9c48086bf0129034e0158013008a24bc03d82d70ca6034c46d82970bca22a41b085191221034e0098045125e1a7c21c82750a8200ac0098045125e1fa43f5807b05ae0cdc4928b5b0fae1f4c3ec90090eca1e1c55586c7012a24443e685b51fba152412282b106c224a43db829880f70114009802b00f6034c46d83590be24cdc151862505aa24b449281d1125e168458d8b5a81a7011403d9045122200ac069824506820ac4009864d125e24a42fc82110ca6485417587d70fa6146c9e2407b8a3201ec23080ea80f7420411580ed01a6004c348891d04b2490c1b9836f01de19b47ba934523ee01ec7ea822324ba32ca077c8f5073a51a425a82a681db004c230802b01a6091432680450ca603ac07680ef0faa1d4433a859f0b42471414d40ef802617e4909802a81db00ac35f830909ee148c009846101a6011490a87d50ea217942fc82450c9a48543eb878703ba03b41818af70cee0a6a076c66f054e51a2069c6bf074602560158013061201143298691125e1d2c28884f727ae1f642688928808b146435f830907ee004c0158045012a01d44ac85e308de02141b1944711621f642cf85a10d8e255c8b190a50cd5025635f8309008a004c41c808480930f9439840458056004c48e89170bf2133a009c0490026091411286b51246011404a88eb04220d0449182450562257c1f28266812b17a411280130d6a248c02482450562025402286bf12be0c2406982d70bfa1a7439e91470109034e1ac8013012a1ad4022816107ee189204ac0130d6a25da024c0130d6a25dc35f86b500260c24022802b12be1a4411b874b0a45004e35f80130d6a2db400986b516a608945778095008a0124514821506d617dc2fd8b4316d240545994049844a004c0b486b508460b9c04a80490d220d640c040958d6a089435f809280931ad411286bf0092024e0b48788809308940b486bf00261ad411283751b6a2db4577804507ee0b9c810930728862ccc0248e4b0be21894535404995de28a48c78a53068a043a009c0450d6a0894049809500262bf41a280490d2e043c11286b515fa011411583f70d224e2c2fa821516bd012604982250d6a004c57e8345045601142a083f700924aec8c790e101a638fc0ae8b5e81a71ad435e809107da27ba024c093044a1ad40098afd068a011404a8c6106ea30d40d089ee80270114049809504560fdc35e846f0286004c024931501da4bfa024cc751dbe463c05690e100ce01946e78ffd05be4bfa009c22502d2012424b80d3008a0fdc35a81330ab600ac04982250732004c07785a10c2e2d6410a891a81df125c02283f70d6a156c1cc80130d36024c11592690a8241a404a82250d7a108c8288c23185a0f7418d40498d36024c115813324d2150402283f720d200ac04a86b5044a1af495c804901e2061495a80ef020a13dc56c8b3f068a057460b418598ca42fc25983ba81e308940b440498056011435a846f01260254115813324d20fdc2a0859f217e0e3c1ea84b307fe4c1c3ab875b185a408c3c6815708de42940248b3e81a7024c115813324d201141fb86b50d361504112818501a6167c07890bf0b2e2fca0c2c093008a1ad411284b32832034a099c69b0d2e0114237809304561ad41fb82250d7a1a44099918f015a43849c580691a2612cc0c280d30b3e15ea0c2c5f504560a5c0e68215030a298a0e6c1e5030b183c99a4133808a11bc04980950d6a089462e83450265050e0e0804508de024c04a85e704561ad41fb82250d2234dc069822f0bd24e641c783ff0eba1ebc30f85f52716043e211816910c6307a069c46f012a179c84b87a70eb21c64a14840115ca171c9f04093821e0d5c069809306b5034e35a810f008a034c0158691144a08dc3a58a20821f011406986b5021e26243bd8a24821f0d6435a8045044a00ac35e8419084605a408781338e1226d2087c46f0a820fdc08789dd1546) (ReplayFast.packedGroup 6 0x270209dc013152104ae0098ac6823f004c4fe411b8026261a06fc013145d036e93f81d701be016c0ed91ad25ba01fc095833302da0e341d340cd93f2094c82980db22ae094c1f691fb019a004c3348f73265e49f41418ec10a9903367bd80130a9a094c1f689f9019a047c2e885d7042e1f24982806506fa0bb408d411f8026153412983ed23f627e48298389019a047c07182a3055202fc82c82cf011604ec223813f0d860c2433180570a1e081a09fc5290a0a4d1a09dc013219a153208fc01322ca153208dc5d10bae177410b81e9260a115c1be91b305e24af206dc11b1e6d033606680db0546004c1f6904b003a3dec8d6825313f2414c8ab82030a9a27e412990530902046e720818d1d3d03360098f7b07da094c066837d15020c3c2a7854d1e81036e00983ed13f2419c3c88b8d06e22a02066d1ad1b8e03342f68406819b46b41418ec0802f004c0b481eb0032086c0618dc3002e15440e9844f0a76125c44886c2802f004c0f5801902d217cc06187691b8614f43569309002e43c205bc0130a5902ae07e816680fb07d40f78ece808f004c34f85f90156150452e89971476196c9eb81a1052a1f54023875100fa02dc8958a76816f48fc18b87971a7a120c92b931f0a760dd483e40ab802617e452e8997147629a414a80470d8201f453b864d15ee167c840861b14a901f6009807d14ee02ac553407d816e48543eb87d50f321e1c03e40b78026496c055c1570fa2298203ec013247e27f42f285f903f21d4432d8303109e212c3458a3b0c9a0c1403e8a6f0b42161c9ad8239281619d415991c880fb004c91f82bd0cda0be492b8a611efa21b452a4073802a091201cc29f164500362a78e62800300e41068013001a00040ab80390a620fa42908215098a27d2006c013007214bc4e340018026000401c85550ab214bc055800319923ac40068db909c23ab421989c6801b004c00085590156155475885531d6a0f1c70b8039097e1504a3d4001802600e42ac8553015612fc2a0822d00020cfc0ba81ed1836397c829813f1b4a41bc0f84001802602ac01c85550ab2154c2a0800d002612fc05585530ab2155401c80b701b6150466e807d000201cc72f407d800636946518de7034e0dcc3818dd31bde1b7403e4001878e337406d80030a82033465b8e3f03e20dcc1b7800102d638b2066c0db0a8201ca05bc22d000615042e18f671a0a373c09f80cd20a637f4039d2cf023d00361168003097e13848298d1d1b9e0ef403981711b1a00346484073877a397c65b800d827e13fc00687768073004c03980ab0006004c0398559015600e40e3825920a608ea039c013043a370c08d826b0aaa15642a980ab097e150411784e10226040c8298e7f1c36059c8c1908717ca34ac0398259032602dc6a286e10276180a10ec013015615642aa821d045f05a408d824d16a908766e184e10226040c8298c6f1cfe460c219821c8237004c11785550ab214bc055811b045a096412d81c709c2414c6e7825f08663474756425f8026296a12dc01301561564297811b04b208b4117855504b61384829811318de39fc2198a5a84b7004c05585590a5e046c4204259845a0962117c0130ab214bc055811b045a08bc12cc23d10820876829821c847b332411681c7196e414c503422f802602ac116852f023615641179053108108be009852f0156046c2ac823b045e210211dcd991be908be0898dc506e60fd2116cdc30071089600181c6843b044c538421580261b044f8420d8026276a103d1fd268d004e35f801283e739846c7817718f5079600a901a81d703ac46d41d38c2215420e6d47104c20cf20dcd013075a458a0c8c20f0e360fe411d402f82b600ba0c5c5f90836187a0c2d3390afd00ae01589f082c30d8c0a1c15f065d04ce1b287c708e1046e8598002821f341c2a18d0a8147028c3fa41058c263fb2078ccbf067238cc0c58ce681df07cc0778c970c3a3c940c88de081df372c0c88efe81db096c7198dd91d1503660c9818d1955034e78580ad99c6064c7434093a63e455a03dc0130d8501de266856080930b6c7598f4b1cb62f6c0248077010a05cc8298c771bfe47ec683837306de3c44795807d1f22191a03bc2db1d66396c1378f3a80930b6c7598e5b1b1605c404240458026006429640138a320124009804502d21af400a835906de0dd434d86310d6649745334013809200ac00986bd00ee011400a816900f6112472087751cc6036434b8093135e2b349218e4b0c4a053a049c5bd0686313a03dc077009201140b480930d7a0054009802b242a2d443e9807b0b7a05742c283631cc60d0c295899880f7490c024802b0026024c03b804516a248543e9900b015a05a435e80150d3e1a442c789a7092a056c93382c500f6398c55c8379221a19bc60285c91fa630fa056d24314f901de022802b0026024c329924300ee2b7c55e89a90bf21a847c2940480ef004c0498049008a490c05681690d7a00541a180d300ee3902069c02b0026024c0248045248602b41a182b10ca61af400a86910bf249ac4dd846f05c2272424b866f03a60ff497f84971e7641441c88df8815b2a7453f8a8b133617e4237836303424652049c04901262ba4049804502d22d8c00989df06c61af400a8e4a8127004c01586530bf202b4295804500920b9c5b180d306c6)))) (q (q (q (ReplayFast.packedGroup 6 0xf8c7b9422f801e0212108d2710109083e436820c838b512410641b782ba0212030c0610a450646452884506c221a20c5c0f301c60a040fe90152511050e00e808b1cde073a058c6b70162098206ec525059d02c6160808506c6092c1674061831609841608061048a02141b18143059d01860588061097e0d540499208814317cc1d981c50142009c08a848e8163018491e865b058202c416b8245198e0c6c02982988163018499b8299006300c418d406181ba0184058829b036e11eca24829e81630a6405880dd83160982030c18b00f60b04162818b04c20a640c8806106c20b5c98082b301ba0abc23682ce81bb4c04159818b04c24f5c3eb87991b0207443d6859f21020372030d3d70fa62aac80587d70f321c849108245062207443c982d726020b3c1e28061092a3f8414d41918316098414c85f903221e8c16741918612062c130829927ae0e5c160868f0c560b1410885f90fae1e7c3148191048a0ec466382d7062e198c153946901b906469eb87d50eda1f5c3c3875b0bf20a541ad86290c5a19c416383190322131c26486d50c9e13cc27c84f507021d3c32f839305660e8414f80610536489c69185a50d99064618c82c727ae1f5c3cc862d0ce21b54382819109e6130c32f82b30f621d9a0c8d3d70fb21b1c3ea876d0a8e151456584750729062e35b824f05320b040b480850a8212fc02e869306360b3c1b584f7046e391c730829b06be14e435683eb05ae47340308693239a4714614862081bb0a6c058c87f059d020e0b4836b1c1d014e16082b100a60acc16383b10c9a020c130933705ae4f543e98aab19b60dac0424083a66e0b0416786b906120b5c04192c3010a05a414f836b06be02c4658846b20ce3912041c5230cae0ab40424053858e0ec419f85830b4200c41bf808306060b2416580530d260a8c13291fb10d5014e2c182c705ae014c92e82c1010a05a41af836b1a49020e163858300620dfc1d8864d218219dc0e887bd20b60b5c16082cf28820212029cc9501060bdc2c082011aa900c615985a10ca6037402982c100620a7c9e38fbd0fae148c57b879906060db42c3403180a60b042d086530bf21a843eb87990f0e161c0e8803105ae34cc91f82c4806318542ce8031072e37b206ec64d048a0214a3a80dd06c60b0206ec6531fea1f4c55582b30b422d040e8864d048a18bc91e9475058a0b041088327067e15748ab40538b4215c414a835b0ca617e43458191010a0d8c4548ff52332228c0c5874703ea1f5c3ea87d3077e03740a08aab2032014c9e982b10eaa42ec8a5823905d20e0c21892c08323194c2dc8397247a091404283631fea1f4c555836b210504ce91b8d32822318dc319879a811f08ec0158111247e04cc28f8669011e1ae44b28015034249f417082ed06860caa099c111005648fc11782e1026648f4047413386860642088c305017302e4117831b045604441dd813300560646292829282670b84088c0b900f608ec05c831b28ea023c1a3802b06ca0444175829700023c2c1b98f36822300ac1b2808f0bfa04cc575807b0fae0bb438d93e708f60bc205cc23b0cd208ac14b80b902224efc1dd831a8223023c1a0824c81731ae40c880b90cd2182c088820f0bfa0a5c4b28f7d05e20c0414941118456070492b9123064502e68ee8693061e02e408881c1064606a42cf87172102408c1e041118222024418d419187b6064414b824d8d720b8418d80150056406c80b932f06ea0dcc85980d2832317f414b868f07b6023c126857100560d7c910873d0f0e064469987e705e10f6e3348693061e4bc439d8f2d20a637021ecc669240509ee042820d07d217ec12d8015001e50bc3c0902b04f6046c88f813e81b3126406c8e0b093203640cc8cbc87af0f4c859833c87ab000c0e381ca8253008c00d81291af90a3e98f856b07aa0a3c343867d029627121eac56b290506065d5818087a7088487443878796414c6a941b582d206d407e844c838f414c0e340998132117c30e838707a632ec0cb86ea87a7066c0cc8da8870f117c04c861d0e0e0e1a14ed24d016d004e009829c8387004c0e14125802604921e2c0130e1d003e009800e8483004c120419d8026067207cc01301f1010e00980428787004c3a243c180261d0a1dec0130b590eee00983f08763004c2a642ab80260aaa10cc01304310ebe00990a0875b004c54b43a98026345a1d1c0131abd0e660098bc4872f004c654439180260f7a0f5c01303d50e3e009896c871b004c5c8437f80262c0a1b5c01326d10d76009882c86b7004c3fb4359802622e21abc01311690d160098a6e8673004c51d433780262742199c013138d0cbe00989968637004c4bc4305802628ca178c013164d0bb60098b3885d7004c5a642e180262bfa16fc01316d50b6e00988a085ab004c44e42d180262b5a167c01312b90b1600988e88583004c49042b3802625ba14fc01312850a6e00989328533004c4ba429580261fea149c01316c109de0098ae284eb004c557426f80262dca133c01313e90986009897c84bf004c576425b802626ca12cc01313d109360098b7a8477004c53b422f80262e1210ec01314d1086e00989ec842b004c5a44207802629ca101c013170507e60098afa83e3004c5ae41ef80262dda0f6c01306b9069e00989a282d7004c550413f8026) (ReplayFast.packedGroup 6 0x3049dc806522da412406d4069807e078401b80411e8e022c1da83b700d24cea045c03f03c200dc0208f4704a22f4c004828700ee012c27980f3235a12fc26e8561012e007c04592e9233e091c0d940979e8a00dc8d68c6b00823d1c02584f3001601349dc87531e96015c1fd925880ef03dc01f404b807e00dc00482f305ea012c03b84d707a222cc3c84077801201045eb86cf0c95012e004807724ba00fc00482ef1e5e00dc8d68c7b01e63c5403b8007000a012c02780af1b1e02a48f682cd1dc6495c1159239012e09ac83690b3231a516c3828e611b622f02054c037235a1fbc97981f280ef00fc01b800900820bcc17782f500ee02a43c881e107160f445ee914e80ef2f5c7b08fd500ee4d1a054c4d717ba46ca01fc0370152463401f8e79006e02a493b8c4300823bcc00490b320ce1e448748e251dea12fc26b81731dee14a42a181011ffe22340af88688203012c02884fa8153010401f8ef3006e46b462181012772007c044808b06f6172c774828b23ea16ec8d4919f1de2109c77d8ef50c3a02a2080c153007e39e47778037235a310c11d8e2502e604020a9c03f1cf23bbc01b91ad188601047798009063e08840b8828b0b763bc40b18e250206100c8f88ef5085a14a477b854302a5058e0b9816282e30c7c01f8eef177200dc13f909f0506173c712902f0306058a01bc03f049a05c401b8e251dde0634432880d02b60b020c6c18d036e205a0c6c03f06423bac0c683751cf1062e40383611ee620ca0c1cbb902e6099c621417797622eac0b98b8a81ef0bbc00440bb9caa3c9c6c380f71db900de0b8824d00120bbc17a927d006e4c7c05d8dc1030607840bb418380124c7c1ae818b112621640c18876831700f401f80410316246c43088650bfe1254172418b86c6392c5ba815f10a5060e0af8c3e824300fc02088330b12207205dc009006e4c7c17a8171049a062c05d81e10242060c03092ab0dc9060e0048041028a3ec42e68bd715f20c72090c18b017a02ec004824d02e200dc09081fb263e0bd493e82ef03460514924805b0046041c118848f0306004c1cd807a84630024126817105de00dc09083750347002498f837d04ae036a0c5c009049a05c401b931f02ef49fc06d80e120b24922090d31f01c60a0482c927f2492036e3728060806f093400490150242114c22584dd006e2eac2b080db048e3cb206dc24d006e00241778e37031638bc09084d71cc20bd4094812701b630842208e5b074a012c0268e21046205dc070896b1cce19cc30e840482ef09340c580371c5e002417782f50252049c06d8c211c4208c47258bab0242110493e82f302e20014027837d02da09ac0d19238806f002409084d70882114c17782f50252049c06d818b202a49f41798171006e0e9c05e8f2d1f1e093c0d9832102ee0dd40b641778096013478e82351e7e3c1c5f781771e8506ce025804d1e163c8c7a78c6b1db63d4c636823102ef19cc20240378012048426b844105de0bd4094812701b6062c93e82f302e201348f981b3054e05b478580571d4e3b6c01b8c6a82db002426b8529032200948d9412180120bbc17a8129024e036c0c5824d008239547a38f0d18e2048400e91f303660a9c05f8eaf1dba03940c6823104c62012090c04100120bbc17a8129024e036c6388f271e8e093472a901524fa05c40b6817703aa133405e8f611f1e3f647b28673024220920bbc04100120bbc7938bd7202a0bd417984e70ac2521c6c3817701ee3b747968615048d093e01f80411236162443b4171849a41241278695063e0934004803f008209c40b88eef1de6389473c81a302c509c607093b1017d05c6126824f02e20dcc225845304e23a1c34a800906960d34133925724ba30dc73986e504621f8a138c24d049e05c434a800903460934127947102e20dcc392844104e209e463687f084f30c7c0b142719cb6399c717861d0fe1068e22584530346099e69692aa8347414c3724171849a0c7c00480411caa3d1c0d182711d5e058c0b882671b0e439c92e427181c222dc7ff4163809601340c681628347093415e81e90679058e0b186fb0345099e0b992ab18e1093e7bd824d8c12002211dd4550011054e1fd887a8293054c0308695029215ac37141538ad61b8c5bc856b0dc6054c34a8149829234f20a9c1690ad61b8c0a981af01ce0384828828f06f61adc33e837515522a64631855f094212b405b864b1c260ad40e1423784f23dda108c2670087010c3c387990eca086c126832f0bfa1ae417386690d6e00ac11b833308d60844699941f0b6a046c2db923f086e09c42c382590c1609ec8ee421184361ae41738237066611ac35b80430f0e1d94126832f0bfa167c1c887b523ba0e7c21a85b70e9208441e142378d6e00ac35c82e704364b0c19b820d046e04fc3f386b704361ae4334927d00861e1c126832f1a66046c108d23d057d010e02186b905cd010e10d804308d60ccc3088541047602120bac6690d5e1adc92d801480870834346804304b61e343c08549042204fc1f28fe11f0e18dc0ab824d065e086c042817302ea28ac5da811a84230834021825b0cd21e049df933928d20d3c5158e010665010e3c0820d0086084419b4043841a1e040218535066650bc0424043841a1e04042942f0085093635c80850497184c11dc6b70473)) (q (ReplayFast.packedGroup 6 0x10e021813f0422083c19b40438042010c23d807a80830cdc02087d3201649bc10640418422008401586530082096c82686a104b2181c148832e808301440208211004200ac329917f065e0c7c826804b04b24cdc1d140518562069c025c211004200ac329917f065e4134614825880830844010802b0ca601043c2905d065a1704350404184220cdc010802b0ca61a842df9251041900e618f822e80430834010803904b604fc1088037062e198c02885090d12015c0c3904d065e09640f082a70c1e012c2d780411a21015e12d82110fa6402c0428d690b7a1614a17811b07320cfc1a18333042e0a8c0d388ad0141014610885f9066e216c0424039841a084401b85f9249e2a9c9ae83368043084436082e7006e08341f2872d289e0cdc010924f04b500861088787244e17e4a0781f70bc611bc3ad942907ca1a2c010832f03ba09642b8904d280e01e415b923880430f943458361042604442604017a49e014400b91dd0cd2015c01c86b7057a4cbc0d8938506de08cc2d9806d0041014680d801780721adc35c80170cd20b5c00a805124b5015e01c86b70d72005c16b805724b6079202bc039002e0b5c01b86b70d7219a4028805706ea0d3410e8059017227ea02cd1dd0d3e08441a281a10b423af202bc6690d721adc01c801705ae4cbc028c6950122016400a403996aa19a4309837306de0414824808d0ed218246be40178072005c1b98f7a8073005c1b98cfb002e0ddc36c40198b56077a00bc017247e0dd435c910d00a23dec1ba8e1d06f21adc35c808b089a00540e78245007200640f54051802e0dd49974017806e014414b86b904d619a400b805d24fa1abc8ee85d70d6e0f6491f82bd066a0cf41eb812306de040c92e8c1324ae019c8b6938500da01941b385b325da015c1848a0106160922033cc1323ba19a493e86b904d60bec02b91c722d5015e02b8273021e332a02ec03700a2005c14b86b900ce1adc1a680910589005e00b8e1d058619a411940178cd21f6c35b801704d601748ee81ff1a51017635686b90472021200bc05d0aea19a400b932f066208ca00bc5750d72210435b86ed002d017601b8051052e1ae4135866900ba1ab4102806902ea28ac633830908de03aa034c6690d2a34e202ec9f924fa42ca028c6b904d619a401b804300a201cc03b854b025e42cc29a918300ba042408590ed0d6e43c400a806880ef1ae403b408ba78250da039c0510d7201cc03bc375221a0de40be407380a2010c13586690d52143427790b280a3010c135805100e60af480b83d701a501ce35b8669008601dc035929121da1ab4028869520a61ae41358037047248fc0338313048a048c609806903f601ca03bc6b70d5a010c028869520a61ae41358669006e08e491f93c1048a019c1b7812300d23f4c039cd21188e064c6454069861201141028f1280cf4ef47bb40518d2a414c35c902106ea44340a286b706f208fc70e93eb089a073c997851500e5013e14b82c4809b155405a404b8cde04a2002c0051a050126284838d15e101061118458807f3df40e4839d0bd62a5404f82d30576126c8fe810c806f0a6402082df006e012410192c30436068401f819d0496081a024c299009200fc0fc404983e216f41b1821a808307c401b86b9040600fc0fc82990002057410d8169012900fe927803783e20a6401f8203042a00dc10386070436056c3d1403f842a1ae435b82df077a07c424a803f043500de10a821b006e080c020827503e205840fc829120920aac9ae403780824dac35b86b9006d0106020820318a64dac35b86b90126024414c404198520aac10a821b03de1974a3a81f906c63fcc3e98aab053251d40fc821b1f164f3406f403f8d8a0a6201bc01505310076081810b04d24b4417b401b99d2376c0c78e8c80171ae417d4007a0a60cfc003800b0036153c4fc8037003a049492d80f8806f153c4fc833f01c62dc407c837705520a8c5c680bf011202dc2f981d31f6a3164009401da3f63b2c76080b7239a17cc271806f0f91006e003833f0036021c07e816506fa51d47d7401b810e03f419f828502c9002e003833f23f6180413e40078da618042b28002800b002401b803f01e601dc00290b3231a43a4179833d0016001c1be400b8ba62f4c129818b1019001e01f8009006e0014063801d018a019c0f191dd05e643a4859833d0f22419c8c6804b09e60104003800b09ba3d1c2948190801700fc0048037000a031c00e80c500ce078c8ee9067231a42cc17990e9067a0bd43c88077009613cc07991ad21ae139c3928593028605b40d94007807e002401b8005018e0074062806703c64774833918d2166012417990e9067a1e4402584f30082150c02b816d1d5d001601f81db000a001c0ea91930476001402584f3001200fc17a81db000e075427380770252009c1c28037018203949dc84bf00d24dac0f091ad00160134824804900360484127836302be224a00dcc211ca238641fd854324b1001e03b803f00120bd40028129097e01a49b581e105e6012c279803700a2013c00f8087039a442c9748121049e0d8c449815f1c6e14047334005807e07840eb800905ea09ac03b803701e646b40038005009e010498f808b003e006c04383b724921b947868d8718e23c9c6c891ed017608ac1638fd28117002498f8037235a) (ReplayFast.packedGroup 6 0x8201ed1fb0dc900d619c8347023d00be1dc896a803f3cdc6f4819b19e900360b4800c801f1ae4020400d8042003c006801f04a647ec1f6401f803e00bc061822d001a47ec00f802f0186003c010857524ba37d4019c0211b3208f2017c00d005e003c00f80910066497435b8021006a47ec2ba40358122008431f86451cea00e428484ed08a21eca019c02f003e024400686b70a7620d405b841d20750036007801f0086072c01980c3006a00f400640338066003c1f68020808749740078021006615d201ec01f001e072c05b801f001e00bc0e58091081e40ec5bc4035806600bc007801f004218fc32286930a0e08b401c80c3012239d405b85090f6613b4838925d1ab100ce007801f00661734349822d02ee00e422280c3016e0e749d04033801e007c01080330dca49744fc4033803e00bc001804301221adc019800d088a4c3c026400d803e00bc1b9800f0af20dbc41581f5177a024435b80370ce207b4115800d00420d443b180d70d061d3418383c70096068416c804f0262301c5f882f310ba2de2019c01f005e000c02180910d6e00dc338837306de07b4115800f001a008492e84af006a12cc076812f18ce1b9c09e80d703ea0f1c02581a1006605340284033804200f46d98d9708a20564987803280a30f1c769404b803e008412f815905aa0b6c1378f952175010e010801f001e030c1ea40358c721944963402f801e003400f80210312033492e8c1b071205fc2a780150d6e00bc0d0825f06c609ba017c0211c1e2eb40cc91fb1981003e007800d06ea39045e7801f00423cdc04d819924ba33d48fd8c62801f156400f8379221a408400a802f06ea1adc01a800f037a0a84744924b0c921e845bc4035801a00845d38bc7029e108a007c00d003e00541ba8379005e00dc00786b70ce20dec0108043006a49743698b150cf60262021c00d003e00541ba8379005e00dc00786b70ce24084886837b0042039c8fd823f0e8204b464d8349061a012c0aa8ca1078e053c1ab8ed2806b008450a8c5f188a28440538c5b078e05040a783591da500be1ba801f002a4084886837b001a008401782a119e63a24222814b27fe055401a8c090336065c657402f801a007c00a8037001e19c41bd8379004200bc07086d3035e1d040968cf90086317c50883c7181200f40538ed31889013e01e8fd6808703843a091fb25aa18fc32284ed1ce900be006801f002a00dc007867106f60de4010828924c200bc0d794830e8204b464d8349061a026465080cf078e010c01a942b0aee012c0fa8fdb145a3092025cdd71c620654672403586f6498417f86b7259200d401c4043878e09ac1328a11014e495c0fa86a3008630ea017c37b05120bfc00f8379001a005401b800f04d619c403280c901ce099492b802f0cf62c5450a8c5f188a28440538c3b078e051c09c824319361a8c021d0bb0e6a04748d2402f801a007c010809924ba06ea007c37b00420524a3b84d301c21a0c04c400d806e007c19f8021001a003c01781810072012c02140398a7a000429f402f803e0034027802100721ae41c78043005d012e00f8021001a003c19f8181018609f460d822923f6071a01cc33f003e0084006800f009e06041d88039071e030c13e8c1b045247ec92e8574807306843bd8ba51c22012c8fc81c2801b00341c78021003e013c007837b06f2067c1d8833f0ef6012c02883af00f61b7c3e88353075a0b4424b850915e2014c01c903b053a03d2029c661106a2ea458a40518d6e4084886801f002a47742d987e71ccd00362ac801f001e0032027c16b068609da025c12b068604ea021c6b70029010635b8090803f00dc00f824505820184010816901620dac167831b00a6149413086b90612408402180410a6a0a7c679846b1c7500e60379482803f00e43608039048a0184010801f0a62098416082b106d60c6c0298328803f00e403085050a521ae4025804f0cde007a027d06727f600c4130401f80c200e428286b9003e139c24e8645092613a40938fc71f5605a424f85290096424c1608021019a07b41b782a705f2009c8f581d7017a09549d78074803f01842828529009603941e7801f08820c549d4919705fa419a00fc0610a0a14a41e78127009603942208753018a016c00f808902de07648cf404b80c2141422a81690dd2008201cc03900870084160816906d60b3c021835304c1010e16080610cce44b416b835f1c9500e616082450042010401c8053059e0c6c35b8353075d00e60b483090582018401080390a6a06242698169058200841b58083053e0b3c71c8d41032617ec1f48043086d010618482c1048a0184010833f03da00e429a836b053e0b3c0208043a24a1d82020c3e908d617ec88a8dd108760b5a01cc02104c20ac41b583288057013c16b402184220084015865300861a8401c825b249e010201cc7d315561f5c3c38211004200ac329831f0072083401b804b065e0e6466d83cd0c76069c3be833300a248f408d40518082008469981b90721012e3e9900b041a00e47c3813f006e0c7c3ea87510fae1e1c3cc80410cde0084015804b04b2161c0e8873b034e193433b830300ad012e0218041266e07742f2811a8087010410886070c0a17fc1978333203e0962020c04102ae08440218607065e4124117404384220cdc02181c50665))) (q (q (ReplayFast.packedGroup 6 0x7548e040118022007a002c011000a007e00b807a800b007c69e8113247e0d2c3cb92570d2a34f41529053003e040c18b86630ce2002c0088373057a00740158017005232641008369006a00b483f8005004616348b5402d89b614ea002c0d7005a04dc01080ad14be315c3f7800500fa40ca01ac6091a7900a634a8d3d054a0c5c15e920b05b9008e05b841500a9007e005801106960074a388fff0046089c2898014803b0dd47bb8f7b06f20044015910d003a1c2a008c02b0052004400392530016008400b837506f248fc0da82bd066a1c2c081801f04320d9401a40298022001c010802b0a9e00a401e804c805300440038021020651d401f802902cd00fe008802b0016001c01083750a9e00fc026811324ba41fa01fc007007b49fc01f402f9ec60df200dcfe31a9645b2008d4750d8248fc2a98555006e153c2ac85410056002c000802f0022006c92e8fe305720df200dc00b003603fc7d9806b02f9006e01083f524fe2102008d23f005e002c010802b06e60dbc01e804124aa004493f92ed0a961b2400d80188083040c8b681a500ca4bb42f58428807b002ca3a8021247e00ac00b90e1002249748b68a5100da01ac03285b3217a19b45388dc51fa6064c023886f13fd0046005947500564954008818514a100460108fb300da01ac03285b3217a03bc00c80110e7100be005802100561a54a388fff1ef617442eb822706de00bc9c581cb0063414c12e945d0ae900be7ff85d1001600ac104927f006500ae5aa83752092002c00b802b007200f40618b55057a00bc1b984cb0c12154c8e7823280572d541ba803d16aa153c1b9800b209248fc34a8031007e41fc829802a807b005c03d904916aa002c99c803d247e447469e837524ba044c83f9469016d00f688e8017002a00e401e853a80531a540408087005100fe043800b015641fa01ec6150cc20dcc28484cb011a1824228821e8063002c9558113005500be0058b5520921a5482980fd02ce021c1b9802b8042005c2658039009500a6005804d20a61cfa005c037005200ac160806100161b0435c831b04c20b3c3298031004230a49fd836306d60b5c14f81e70ef9002e0158061005e0984961800b005100be015869f00dd00aea3a8029801a48fc015831b001a005c130803100f600bc01e822100520dcc9a2403d8b3e003400b8261058a04cc16b402f801a005c130802b00620b14017803d249e4f5c291403d85ae003400b82610fae1c84010836522361e4c37f829e805f00ac006801704c24714018402b8056493c006402b801a005c13086c1061217e4162802f0a464f5c3eb871b0f0e00f416b802b035234cca0781c10b3e4e0414d403d801a120c00680170d821a541ba8373008a14ec01e933900d21854198808d00e2059c667804f1bd500f6184829f08d6098429193d70fae1d94167853707d212341928157015e09b2017c00d002e0cfc01e803f043200bc291807b27ae1f5c3908b55058a0b5c0208365004101067db8792807f48fc006403d801a0cfc11b402f801a005c360923f04320c6c018803d005e148a01ec00d002e0864329833f058a00a416b802122ba0d943eb81b90e42446c14f402f801a1b0491f833f002e0864018802900560c6c1cb854f067e00347bd8157059e194c355848d0c460a6c1f0940c8053003485b902f0c1e3874324810902ae02cc120829b0d760b3c35585228023140c3bc8010804b05a4011400b802e05a40038025001635e2012c01702d2001c2a083f30a7100260b48007804a00fc00390530012008c010854f1ea20664686804106ea00f2003c021000e014404d40078046008405180e1007e47ec004833f16e200a40bd800680530084160815f059d001e0bc80071805002601f8023004a00842b581ab035a0dec02980a323f6016400682c7061e0bdc7178da71cc200246108e37026a00a406a870d24c600bc733405380a60034033802280a700fc829915700a30dd40114041a09209c2011c023007f00942a78bde8047008401183ec807b455c00640238042008c82989f8804747ec011803d004a0084282800d08aa072c35c82c104c2455c19f80dc807b010401e8023057a48fc02b84dd09ca1d4c876808907520cea01ec02306e20092011c03d004601640064023807e00f400680250a524d1c7ff8023020e014c90d8adc807f00f40068d9300ad00f601e91fb039651d4030403d8a9e009602d802107da014402d803f004a414c01e406980a2009402d80d100410146028802500d101be058807a80d301843a5800c80a3016c01083ed1ef6010c02d803f004a414c8fd86e5061201147ff9049154e01440f4809d1729016e02d806786ea3dea02dc00d007e00948298e94804b1a54322800d004a016c1298020804b1a54012405d816e08b201fc059001a010401f864500b600960128b631755016e828828d022e12e402e84b6807f010402c800d00b600fc828828d022e054417190250b2a017620780b6807f016c0208059001a00841bc80a301c21b4c8fd947705c6190c812803f016d016e1ba804080b31a540108fff209217442eb80412726028a028c5d70bba01448744057857a0cf4029c5d70bba0f4c110805183d2115a027c67d0c9501360258d528037023c30e801b0ce63d9a021c3550085012e4418b6680870d34006404193f2) (ReplayFast.packedGroup 4 0xe01b8015001e0084002800d056a0dbc1ba8043000608cc39d8013012200e429d84db0ac2049c270806301f617342e985d900ba0804074845b25564d9c9d084b31a1d004e0618001263e05a40e58df5255600ca001c6630122004c2a98169000605a4320863f004215d482984b6802b00840028375004900460068021000b001400b8695247e0af4a3a80111ef63ffc003800b0bae089c00d801506e619c469e8797062e00dc152837520a600b492b8019177a04dc64c80b723f6102420e8d4f01b203c405283c91da6187401d8cfe8037004400380c31ffe089c7bd800500360dbc00c401b8ab2001a00cc00b209251c434a80311be900460088d3d003e51d400c83791f5e002c002836f0a9e1bd200cc0111a7a51d491f800524aa0bdc00d80370a9e007401480190402008a014c00b0d2a47ec30090868033354c2a580190aaa187422e402380161b242d992ed00da3ecc843401d85ee0dcc0fe817c8037002ca3a9437247e4bbc00283750ab20462008c01106ea006a008c01102261a54829800b000a153c8434011802251d40028695001600543048113070d006e0818cfa8023040c00280170d2a1b04241837520a6059c00582bd0d2a02041d583ca800b1a54015801d247e0af40028e1d1ef63ddc11380111a7a198c18b801b005e)) (q (ReplayFast.packedGroup 2 0x14ec24b85610b9a176402e805f08510016008800128ea15640044001a8ea009400294750006153c000809302d20894010400580060084002800d056a455c065807b004a05a401c853b001e017411488ad0092045c08a84b3041603a4169801300fe49fc95581bf004d004e2ec85d30f66116a007c66322a1) (ReplayFast.packedGroup 0 0xb002200040019157029651d406580051a4e41440b480070072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26199 : (runProg 6 (evenMask 217) (s26199,get4 s26199 0) p26199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h79 h91 h95 h96 h106 h109 h114 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26199 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4047 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),Z5081,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),(R Z6744 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),(R Z7283 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4505 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R Z5336 u120 120),Z1161,Z1161⟩,⟨Z2065,(R Z6879 u46 46),Z2065,Z2065⟩,⟨Z3086,(R Z7425 u95 95),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z422 65),(R Z4787 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5585,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2266 u42 42),(R Z7018 u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3462,(R Z7639 u46 46),Z3462,Z3462⟩⟩,⟨⟨Z666,(R Z4914 u79 79),Z666,Z666⟩,⟨(R u1 Z1672 1),(R Z5870 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7143 u95 95),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4107 u79 79) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z5164,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,(R Z6776 u47 47),Z1970,Z1970⟩,⟨(R Z2881 u64 64),(R Z7317 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z264,(R Z4667 u62 62),Z264,Z264⟩,⟨(R Z1208 u32 32),(R (R Z5395 u62 62) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2163 106),Z6912,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7455 u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4824 u62 62) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1450,(R Z5700 u62 62),Z1450,Z1450⟩,⟨(R (R Z2319 u46 46) u47 47),Z7057,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3540,(R (R Z7701 u46 46) u95 95),Z3540,Z3540⟩⟩,⟨⟨Z762,(R Z4949 u79 79),Z762,Z762⟩,⟨Z1782,Z6184,Z1782,Z1782⟩,⟨Z2671,Z7182,Z2671,Z2671⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4182 u62 62),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,Z5226,Z1104,Z1104⟩,⟨Z2010,Z6804,Z2010,Z2010⟩,⟨(R u121 Z2937 121),(R Z7359 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4737 u78 78) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5527,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2191,Z6936,Z2191,Z2191⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7502,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4856 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,Z5799,Z1505,Z1505⟩,⟨Z2454,Z7076,Z2454,Z2454⟩,⟨Z3596,(R (R Z7763 u46 46) u47 47),Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R Z5000 u62 62) u79 79),Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z6484 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z7211 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4387,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R Z5290 u62 62) u109 109),Z1124,Z1124⟩,⟨Z2029,(R Z6844 u46 46),Z2029,Z2029⟩,⟨(R u121 Z3028 121),(R Z7389 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4760 u78 78) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1336 u122 122),(R Z5563 u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2233,(R Z6978 u46 46),Z2233,Z2233⟩,⟨Z3385,(R Z7554 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z619,(R Z4884 u78 78),Z619,Z619⟩,⟨Z1568,(R (R Z5835 u62 62) u109 109),Z1568,Z1568⟩,⟨(R u128 Z2494 128),(R Z7115 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3682,(R Z7824 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R u91 Z961 91),(R Z5039 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z6704 u47 47),Z1871,Z1871⟩,⟨Z2753,Z7246,Z2753,Z2753⟩,(R (R Z3976 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4056 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1015 68),Z5103,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z6754,Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z7294,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4546 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1176 u95 95),Z5354,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2078,Z6886,Z2078,Z2078⟩,⟨(R Z3102 u122 122),Z7434,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4795 u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u27 27),(R Z5672 u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2271 106),(R Z7027 u46 46),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3472,(R Z7654 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z706,(R Z4920 u79 79),Z706,Z706⟩,⟨(R u65 Z1698 65),(R Z6016 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R Z7159 u46 46),Z2639,Z2639⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4113 u62 62) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,Z5177,Z1070,Z1070⟩,⟨Z1974,Z6782,Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R Z7334 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z277,(R Z4702 u62 62),Z277,Z277⟩,⟨(R u96 Z1219 96),Z5402,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2169 106),Z6917,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3237 u47 47),(R Z7459 u95 95),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4841 u78 78) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1470,Z5706,Z1470,Z1470⟩,⟨(R u106 Z2386 106),Z7061,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3550,(R Z7719 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4971 u79 79) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1803,(R Z6280 u46 46),Z1803,Z1803⟩,⟨Z2684,Z7186,Z2684,Z2684⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4239 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R Z5231 u120 120),Z1110,Z1110⟩,⟨Z2014,Z6823,Z2014,Z2014⟩,⟨(R u121 Z2944 121),(R (R Z7366 u46 46) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z334,(R (R Z4744 u78 78) u79 79),Z334,Z334⟩,⟨Z1299,Z5531,Z1299,Z1299⟩,⟨(R Z2215 u47 47),(R Z6942 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3341,Z7512,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z581 68),(R Z4869 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1521 u32 32),(R (R Z5812 u62 62) u120 120),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7080,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3613,(R (R Z7783 u46 46) u95 95),Z3613,Z3613⟩⟩,⟨⟨(R u114 Z899 114),(R (R Z5021 u79 79) u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1837 4),Z6540,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z7224 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4395,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,(R Z5296 u62 62),Z1128,Z1128⟩,⟨Z2036,(R (R Z6852 u46 46) u95 95),Z2036,Z2036⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7399,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4766 u62 62) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1340 u122 122),(R Z5568 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2237,Z6986,Z2237,Z2237⟩,⟨Z3413,(R Z7575 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4888 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5846,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2498,(R Z7124 u46 46),Z2498,Z2498⟩,⟨Z3696,(R Z7834 u47 47),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5049 u62 62) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z6727 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7254 u47 47),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,(R Z4001 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4076 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),Z5112,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,Z6766,Z1962,Z1962⟩,⟨(R u117 Z2846 117),(R Z7298 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R (R Z4642 u62 62) u109 109),Z225,Z225⟩,⟨(R Z1181 u95 95),(R Z5361 u62 62),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2082 u120 120),(R Z6897 u46 46),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7440 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z461,(R Z4814 u78 78),Z461,Z461⟩,⟨(R u91 Z1424 91),Z5679,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2278,Z7042,Z2278,Z2278⟩,⟨Z3495,(R Z7675 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z711,(R Z4930 u79 79),Z711,Z711⟩,⟨(R Z1734 u42 42),Z6044,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2649,(R (R Z7167 u46 46) u47 47),Z2649,Z2649⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4118 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z5189 u120 120),Z1088,Z1088⟩,⟨Z1978,Z6787,Z1978,Z1978⟩,⟨(R u57 Z2920 57),Z7343,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z301,(R Z4719 u120 120),Z301,Z301⟩,⟨(R u57 Z1242 57),(R Z5414 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2177 106),(R Z6923 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z3291 128),(R Z7475 u46 46),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4846 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1479,Z5735,Z1479,Z1479⟩,⟨Z2433,(R Z7065 u47 47),Z2433,Z2433⟩,⟨Z3583,(R (R Z7727 u46 46) u47 47),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R Z4976 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z6340 u47 47),Z1814,Z1814⟩,⟨(R u114 Z2706 114),(R Z7193 u95 95),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4260,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨Z2021,Z6829,Z2021,Z2021⟩,⟨Z2999,(R Z7374 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4749 u62 62) u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1312,(R Z5551 u109 109),Z1312,Z1312⟩,⟨Z2221,Z6948,Z2221,Z2221⟩,⟨Z3355,Z7525,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4874 u62 62) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1533,(R Z5820 u109 109),Z1533,Z1533⟩,⟨Z2484,Z7089,Z2484,Z2484⟩,⟨Z3641,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3641,Z3641⟩⟩,⟨⟨Z917,(R (R Z5027 u62 62) u79 79),Z917,Z917⟩,⟨(R u68 Z1853 68),(R (R Z6588 u46 46) u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z7232,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4412,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z5307 u120 120),Z1135,Z1135⟩,⟨Z2046,(R Z6866 u47 47),Z2046,Z2046⟩,⟨Z3052,(R Z7407 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z379 68),(R Z4772 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1377 91),(R Z5577 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2241,Z6995,Z2241,Z2241⟩,⟨Z3422,(R Z7609 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z653,(R Z4897 u78 78),Z653,Z653⟩,⟨(R u96 Z1646 96),Z5851,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7131,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3722,(R (R Z7849 u46 46) u47 47),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5054 u62 62) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z6735,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),(R (R Z7262 u47 47) u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4092 u79 79) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R Z5136 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,(R Z6770 u95 95),Z1966,Z1966⟩,⟨Z2869,(R Z7304 u47 47),Z2869,Z2869⟩⟩,⟨⟨Z250,(R Z4658 u120 120),Z250,Z250⟩,⟨Z1189,Z5389,Z1189,Z1189⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6905,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z3199 128),Z7447,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4819 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1433 96),(R Z5686 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2293,(R Z7050 u47 47),Z2293,Z2293⟩,⟨Z3528,Z7691,Z3528,Z3528⟩⟩,⟨⟨Z719,(R Z4940 u79 79),Z719,Z719⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z6156 u46 46),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R Z2661 u113 113),Z7176,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3789⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,⟨Z1099,Z5205,Z1099,Z1099⟩,⟨(R Z2003 u47 47),Z6791,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2927 57),(R Z7353 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z306,(R Z4731 u62 62),Z306,Z306⟩,⟨(R u121 Z1270 121),Z5521,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6929 u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z7483 u46 46) u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4851 u78 78) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1497 u95 95),(R Z5750 u62 62),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7070,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3591,(R Z7755 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R Z4993 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z6440 u47 47),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z7198 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3847⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4311,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1120,Z5261,Z1120,Z1120⟩,⟨Z2025,Z6837,Z2025,Z2025⟩,⟨(R u57 Z3010 57),(R Z7384 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4754 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z5558,Z1325,Z1325⟩,⟨Z2226,(R Z6967 u46 46),Z2226,Z2226⟩,⟨Z3375,(R (R Z7535 u46 46) u95 95),Z3375,Z3375⟩⟩,⟨⟨Z602,(R (R (R Z4879 u78 78) u109 109) u120 120),Z602,Z602⟩,⟨(R u96 Z1541 96),(R Z5831 u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2490 128),Z7108,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3672,Z7810,Z3672,Z3672⟩⟩,⟨⟨Z950,(R (R Z5033 u79 79) u109 109),Z950,Z950⟩,⟨(R u68 Z1860 68),(R Z6657 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z7239 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4420,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1151,Z5311,Z1151,Z1151⟩,⟨Z2055,(R Z6874 u46 46),Z2055,Z2055⟩,⟨(R Z3075 u64 64),(R Z7420 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4780 u78 78) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5581 u120 120),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2249,(R Z7004 u95 95),Z2249,Z2249⟩,⟨Z3428,(R (R Z7627 u46 46) u47 47),Z3428,Z3428⟩⟩,⟨⟨Z658,(R (R Z4901 u62 62) u78 78),Z658,Z658⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5865 u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u114 Z2605 114),Z7135,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3730⟩,⟨⟨(R u4 Z990 4),(R Z5069 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,(R Z6739 u95 95),Z1928,Z1928⟩,⟨(R u53 Z2808 53),Z7272,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4042 u62 62) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4048 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R Z5084 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),(R Z6745 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),(R (R Z7287 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4506 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,Z5337,Z1165,Z1165⟩,⟨Z2067,(R Z6881 u47 47),Z2067,Z2067⟩,⟨(R u128 Z3095 128),Z7428,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4788 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5586 u62 62),Z1394,Z1394⟩,⟨(R Z2268 u42 42),(R Z7019 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3469,(R Z7640 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z669,(R (R Z4917 u79 79) u120 120),Z669,Z669⟩,⟨(R u1 Z1674 1),(R (R Z5871 u62 62) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z7146,Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4108 u79 79) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R (R Z5170 u62 62) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,Z6777,Z1971,Z1971⟩,⟨(R Z2883 u64 64),(R Z7328 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z270,(R Z4668 u62 62),Z270,Z270⟩,⟨(R u96 Z1210 96),(R Z5396 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2164 106),(R Z6913 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3233 u64 64),(R Z7456 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4825 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1455,(R Z5702 u120 120),Z1455,Z1455⟩,⟨(R Z2320 u46 46),Z7058,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3546,(R (R Z7702 u47 47) u95 95),Z3546,Z3546⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4950 u62 62) u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1787,(R Z6224 u47 47),Z1787,Z1787⟩,⟨Z2672,Z7183,Z2672,Z2672⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4187,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R Z5227 u109 109),Z1105,Z1105⟩,⟨Z2011,(R Z6815 u47 47),Z2011,Z2011⟩,⟨(R u121 Z2938 121),Z7360,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z330,(R (R Z4739 u78 78) u79 79),Z330,Z330⟩,⟨(R u121 Z1279 121),(R Z5528 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z6937 u95 95),Z2198,Z2198⟩,⟨(R u128 (R Z3311 u120 120) 128),(R Z7503 u95 95),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4857 u62 62) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1506,Z5801,Z1506,Z1506⟩,⟨Z2472,Z7077,Z2472,Z2472⟩,⟨Z3603,(R Z7766 u47 47),Z3603,Z3603⟩⟩,⟨⟨Z885,(R Z5001 u79 79),Z885,Z885⟩,⟨(R u4 Z1833 4),Z6496,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R Z7212 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4388,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z5291 u109 109),Z1125,Z1125⟩,⟨Z2030,(R Z6845 u47 47),Z2030,Z2030⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7392 u46 46) u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4763 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1337 u122 122),(R (R Z5564 u62 62) u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2234,(R Z6979 u47 47),Z2234,Z2234⟩,⟨Z3386,(R Z7558 u47 47),Z3386,Z3386⟩⟩,⟨⟨Z620,(R (R Z4885 u78 78) u120 120),Z620,Z620⟩,⟨Z1569,(R Z5836 u109 109),Z1569,Z1569⟩,⟨Z2495,Z7118,Z2495,Z2495⟩,⟨Z3683,(R (R Z7827 u46 46) u47 47),Z3683,Z3683⟩⟩,⟨⟨Z966,(R (R Z5040 u62 62) u79 79),Z966,Z966⟩,⟨(R u53 Z1874 53),Z6715,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z7248 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4060 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z5106,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,(R Z6760 u46 46),Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z7295,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4614 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1177 u95 95),(R Z5355 u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2079 u120 120),Z6889,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7435 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4796 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5676 u120 120),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2272 106),(R Z7028 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3488,(R (R Z7657 u47 47) u95 95),Z3488,Z3488⟩⟩,⟨⟨Z707,(R Z4923 u79 79),Z707,Z707⟩,⟨(R u65 Z1700 65),(R Z6020 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z7160 u47 47),Z2645,Z2645⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4114 u62 62) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R Z5183 u120 120),Z1076,Z1076⟩,⟨Z1975,Z6783,Z1975,Z1975⟩,⟨(R u57 Z2916 57),Z7337,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4710 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5408 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2171 106),Z6920,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 Z3243 128),(R Z7464 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4842 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1471,(R Z5707 u62 62),Z1471,Z1471⟩,⟨(R u106 Z2391 106),Z7062,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3566,(R Z7720 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u96 Z803 96),(R Z4972 u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1805,(R Z6284 u47 47),Z1805,Z1805⟩,⟨(R u114 Z2694 114),Z7190,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4245 u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1113,Z5232,Z1113,Z1113⟩,⟨Z2016,Z6824,Z2016,Z2016⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z7367 u47 47) u95 95),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4746 u78 78) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,Z5535,Z1300,Z1300⟩,⟨Z2216,(R Z6943 u47 47),Z2216,Z2216⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z583 68),(R Z4871 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),(R Z5813 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7083,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3620,(R (R Z7784 u47 47) u95 95),Z3620,Z3620⟩⟩,⟨⟨(R u114 Z903 114),(R Z5022 u79 79),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1838 4),Z6552,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7227,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4396,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z2038,(R (R Z6853 u47 47) u95 95),Z2038,Z2038⟩,⟨(R u121 Z3039 121),Z7400,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4767 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1369 91),Z5569,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2238,(R Z6989 u47 47),Z2238,Z2238⟩,⟨Z3417,(R Z7594 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4894 u78 78) u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5848 u62 62) u120 120),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u128 Z2499 128),(R Z7125 u47 47),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3716,Z7835,Z3716,Z3716⟩⟩,⟨⟨(R u4 Z978 4),(R Z5050 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),Z6732,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7259 u95 95),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,(R Z4003 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R Z5113 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z6767,Z1963,Z1963⟩,⟨(R u117 Z2847 117),Z7301,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R Z4647 u109 109),Z228,Z228⟩,⟨Z1182,Z5362,Z1182,Z1182⟩,⟨Z2083,(R Z6898 u47 47),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7441 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4815 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5680 u109 109),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2281 106),Z7043,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3498,(R Z7678 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z713,(R (R Z4933 u79 79) u120 120),Z713,Z713⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z6088 u46 46),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2658,(R Z7168 u46 46),Z2658,Z2658⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4119 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z5190 u62 62),Z1090,Z1090⟩,⟨Z1984,Z6788,Z1984,Z1984⟩,⟨(R u57 Z2921 57),(R Z7344 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z302,(R Z4722 u62 62),Z302,Z302⟩,⟨(R u57 Z1244 57),(R Z5415 u62 62),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2180 106),Z6926,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u128 Z3293 128),(R Z7476 u47 47),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4847 u62 62) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1481,Z5737,Z1481,Z1481⟩,⟨Z2435,Z7066,Z2435,Z2435⟩,⟨Z3585,(R Z7735 u95 95),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4977 u62 62) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z6377,Z1815,Z1815⟩,⟨(R Z2717 u120 120),Z7195,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4283 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1117,Z5251,Z1117,Z1117⟩,⟨Z2022,Z6833,Z2022,Z2022⟩,⟨(R u57 Z3000 57),(R Z7379 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4750 u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,Z5552,Z1319,Z1319⟩,⟨Z2222,Z6953,Z2222,Z2222⟩,⟨Z3357,(R Z7527 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z590 68),(R Z4875 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1535,(R Z5822 u109 109),Z1535,Z1535⟩,⟨(R u128 Z2486 128),(R Z7091 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3647,(R (R Z7794 u47 47) u95 95),Z3647,Z3647⟩⟩,⟨⟨(R Z938 u27 27),(R Z5028 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),(R (R Z6592 u47 47) u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),(R Z7234 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3882⟩⟩,⟨⟨⟨Z175,(R Z4414 u62 62),Z175,Z175⟩,⟨Z1137,(R (R Z5308 u62 62) u120 120),Z1137,Z1137⟩,⟨Z2047,Z6869,Z2047,Z2047⟩,⟨Z3072,(R Z7408 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z387,(R (R Z4776 u78 78) u109 109),Z387,Z387⟩,⟨(R u91 Z1381 91),Z5578,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,(R Z6997 u46 46),Z2242,Z2242⟩,⟨Z3424,(R Z7615 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R Z4898 u78 78) u120 120),Z654,Z654⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5852 u62 62),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 Z2598 114),Z7132,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3725⟩,⟨⟨(R u4 Z986 4),(R Z5055 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6736,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),(R Z7263 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4096 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z5137,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1967,Z6773,Z1967,Z1967⟩,⟨Z2871,Z7305,Z2871,Z2871⟩⟩,⟨⟨Z251,(R Z4660 u120 120),Z251,Z251⟩,⟨Z1192,(R Z5390 u109 109),Z1192,Z1192⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6907,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u128 Z3200 128),Z7448,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z493,(R Z4821 u78 78),Z493,Z493⟩,⟨Z1435,Z5690,Z1435,Z1435⟩,⟨Z2313,Z7053,Z2313,Z2313⟩,⟨Z3531,(R Z7693 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z722,(R (R Z4944 u79 79) u109 109),Z722,Z722⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z6160 u47 47),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R Z2663 u113 113),Z7177,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4171,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R Z5206 u62 62),Z1100,Z1100⟩,⟨Z2005,Z6796,Z2005,Z2005⟩,⟨(R u57 Z2928 57),Z7356,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z317,(R (R Z4733 u78 78) u79 79),Z317,Z317⟩,⟨(R u121 Z1271 121),Z5523,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6930,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u128 Z3302 128),(R Z7484 u46 46),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4852 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R Z5752 u62 62),Z1498,Z1498⟩,⟨(R (R Z2450 u79 79) u109 109),Z7071,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3593,(R Z7756 u47 47),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4994 u79 79) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z6469,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R Z7199 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4312,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R Z5266 u62 62),Z1121,Z1121⟩,⟨Z2026,(R Z6839 u95 95),Z2026,Z2026⟩,⟨(R u57 Z3011 57),(R Z7385 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4756 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,(R Z5559 u109 109),Z1326,Z1326⟩,⟨Z2228,Z6971,Z2228,Z2228⟩,⟨Z3376,(R (R Z7536 u47 47) u95 95),Z3376,Z3376⟩⟩,⟨⟨Z603,(R (R Z4880 u78 78) u109 109),Z603,Z603⟩,⟨Z1544,(R (R Z5832 u109 109) u120 120),Z1544,Z1544⟩,⟨Z2491,(R Z7109 u95 95),Z2491,Z2491⟩,⟨Z3675,(R Z7819 u46 46),Z3675,Z3675⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5034 u62 62) u79 79) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),(R Z6664 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z7242,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4487,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1153,(R Z5312 u62 62),Z1153,Z1153⟩,⟨Z2058,(R Z6875 u47 47),Z2058,Z2058⟩,⟨(R u128 Z3083 128),Z7421,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4781 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5582 u62 62) u120 120),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2259,(R (R Z7005 u46 46) u95 95),Z2259,Z2259⟩,⟨Z3441,(R Z7630 u47 47),Z3441,Z3441⟩⟩,⟨⟨Z660,(R Z4902 u78 78),Z660,Z660⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5866 u62 62),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7139 u95 95),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3733⟩,⟨⟨(R u68 Z999 68),Z5070,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z6740,Z1937,Z1937⟩,⟨(R u53 Z2809 53),(R Z7275 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4043 u62 62) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4051 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z5085,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1950 u46 46),Z6746,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2820 53),(R Z7290 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4507 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1167,(R Z5338 u62 62),Z1167,Z1167⟩,⟨Z2071,Z6884,Z2071,Z2071⟩,⟨(R u128 Z3096 128),(R Z7430 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4790 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1410,(R Z5655 u109 109),Z1410,Z1410⟩,⟨(R u106 Z2269 106),(R Z7023 u46 46),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3470,(R Z7648 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R Z675 u46 46),(R Z4918 u79 79),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1689 65),(R Z5872 u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7154 u46 46),Z2634,Z2634⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4111 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5171 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z6780,Z1972,Z1972⟩,⟨(R Z2884 u64 64),(R Z7329 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),Z4671,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1213 96),(R Z5399 u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2166 106),(R Z6914 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7457 u46 46) u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4838 u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1461,(R (R Z5703 u62 62) u120 120),Z1461,Z1461⟩,⟨(R Z2321 u47 47),(R Z7059 u95 95),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3547,(R Z7703 u95 95),Z3547,Z3547⟩⟩,⟨⟨Z780,(R Z4951 u79 79),Z780,Z780⟩,⟨Z1796,Z6236,Z1796,Z1796⟩,⟨Z2673,(R Z7184 u46 46),Z2673,Z2673⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4227,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,Z5228,Z1107,Z1107⟩,⟨Z2012,Z6819,Z2012,Z2012⟩,⟨(R u121 Z2940 121),(R Z7364 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4740 u78 78) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1280 121),Z5529,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u47 47),Z6940,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3331,(R Z7508 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z577 68),(R Z4858 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1508,(R Z5809 u62 62),Z1508,Z1508⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7078 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3606,(R (R Z7773 u47 47) u95 95),Z3606,Z3606⟩⟩,⟨⟨Z895,(R Z5005 u79 79),Z895,Z895⟩,⟨(R u4 Z1834 4),(R Z6524 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7213,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4391 u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R Z5294 u120 120),Z1126,Z1126⟩,⟨Z2032,Z6846,Z2032,Z2032⟩,⟨(R u121 Z3036 121),(R Z7393 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4764 u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1338 u122 122),(R Z5565 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2235,Z6982,Z2235,Z2235⟩,⟨Z3388,(R (R Z7561 u46 46) u47 47),Z3388,Z3388⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4886 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1573,(R (R Z5837 u62 62) u109 109),Z1573,Z1573⟩,⟨(R u128 Z2496 128),Z7122,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3684,(R Z7830 u47 47),Z3684,Z3684⟩⟩,⟨⟨Z970,(R Z5041 u79 79),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6716,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z7251,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4067 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z5108,Z1023,Z1023⟩,⟨Z1959,(R Z6761 u47 47),Z1959,Z1959⟩,⟨(R u117 Z2844 117),Z7296,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4623 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1179 u95 95),Z5356,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2080 u120 120),(R Z6892 u95 95),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7438,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z436,(R (R Z4797 u62 62) u78 78),Z436,Z436⟩,⟨(R Z1420 u32 32),Z5677,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2275,(R (R Z7031 u46 46) u47 47),Z2275,Z2275⟩,⟨Z3489,(R Z7670 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z708,(R Z4925 u79 79),Z708,Z708⟩,⟨(R Z1706 u113 113),Z6036,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2646,(R Z7163 u46 46),Z2646,Z2646⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4115 u62 62) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R Z5187 u120 120),Z1079,Z1079⟩,⟨Z1976,(R Z6784 u95 95),Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R Z7339 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4712 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1231 u120 120),(R Z5412 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2173 106),Z6921,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 Z3245 128),(R Z7470 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z546,(R Z4844 u78 78),Z546,Z546⟩,⟨Z1472,(R (R Z5728 u109 109) u120 120),Z1472,Z1472⟩,⟨(R (R Z2398 u78 78) u109 109),Z7063,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3581,(R Z7723 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R u96 Z804 96),(R Z4974 u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1808,Z6312,Z1808,Z1808⟩,⟨(R u114 Z2696 114),Z7191,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4246 u62 62),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1114,(R Z5233 u62 62),Z1114,Z1114⟩,⟨Z2018,(R Z6825 u46 46),Z2018,Z2018⟩,⟨(R u57 Z2950 57),(R Z7368 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4747 u78 78) u79 79) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5538 u120 120),Z1302,Z1302⟩,⟨Z2219,Z6944,Z2219,Z2219⟩,⟨Z3352,(R Z7518 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4872 u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1528 96),(R Z5814 u62 62),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2481,Z7085,Z2481,Z2481⟩,⟨Z3633,(R (R Z7787 u46 46) u95 95),Z3633,Z3633⟩⟩,⟨⟨(R u114 Z908 114),(R (R Z5025 u79 79) u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u68 Z1848 68),(R Z6556 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z7228,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4407 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,(R Z5303 u120 120),Z1132,Z1132⟩,⟨Z2040,(R Z6854 u95 95),Z2040,Z2040⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7401,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4768 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1370 91),(R Z5570 u62 62),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,Z6990,Z2239,Z2239⟩,⟨Z3418,(R (R Z7601 u46 46) u95 95),Z3418,Z3418⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4895 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1644 96),(R Z5849 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2500 128),(R Z7128 u95 95),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3719,(R (R Z7837 u46 46) u47 47),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5052 u62 62) u79 79) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z6733,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7260 u95 95),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),Z5114,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1964,Z6768,Z1964,Z1964⟩,⟨(R u117 Z2848 117),Z7302,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z248,(R Z4648 u109 109),Z248,Z248⟩,⟨Z1185,Z5366,Z1185,Z1185⟩,⟨(R u57 Z2095 57),Z6901,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7442,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4817 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5683 u109 109) u120 120),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2282 106),(R Z7044 u95 95),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3505,(R Z7679 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z716,(R Z4934 u79 79),Z716,Z716⟩,⟨(R u106 Z1743 106),(R Z6092 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2659,(R Z7170 u47 47),Z2659,Z2659⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4120 u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,Z5191,Z1093,Z1093⟩,⟨(R Z1998 u47 47),(R Z6789 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2922 57),(R Z7349 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,(R Z4729 u62 62),Z303,Z303⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5416,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6927,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7479 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4848 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1495 u95 95),(R Z5747 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2444,Z7068,Z2444,Z2444⟩,⟨Z3586,(R (R Z7737 u46 46) u95 95),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z843 65),(R Z4978 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z6379,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z7196,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4304,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,(R Z5256 u62 62),Z1118,Z1118⟩,⟨Z2023,(R Z6835 u46 46),Z2023,Z2023⟩,⟨(R u57 Z3001 57),(R Z7380 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4751 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,(R Z5555 u120 120),Z1320,Z1320⟩,⟨Z2223,(R Z6956 u47 47),Z2223,Z2223⟩,⟨Z3359,(R Z7528 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4876 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1537 96),(R (R Z5828 u109 109) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2488 128),Z7093,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3651,Z7803,Z3651,Z3651⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5029 u79 79) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),(R Z6620 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R Z7235 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4416 u62 62),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1143,(R Z5309 u120 120),Z1143,Z1143⟩,⟨Z2050,(R Z6870 u46 46),Z2050,Z2050⟩,⟨(R Z3073 u64 64),Z7412,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4777 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),(R Z5579 u62 62),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2247,(R Z6998 u47 47),Z2247,Z2247⟩,⟨Z3425,(R Z7620 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z655,(R (R (R Z4899 u62 62) u78 78) u120 120),Z655,Z655⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5863 u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u114 Z2599 114),(R Z7133 u46 46),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3727⟩,⟨⟨(R u4 Z987 4),(R (R Z5056 u62 62) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1919 u109 109),Z6737,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2806,Z7266,Z2806,Z2806⟩,(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4103 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z5157 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z6774,Z1968,Z1968⟩,⟨Z2878,Z7310,Z2878,Z2878⟩⟩,⟨⟨Z254,(R Z4665 u62 62),Z254,Z254⟩,⟨(R Z1203 u32 32),(R (R Z5393 u109 109) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6908 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3209 u122 122),(R Z7449 u46 46),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4822 u78 78) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1436,Z5692,Z1436,Z1436⟩,⟨(R (R Z2316 u46 46) u47 47),Z7055,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3534,(R Z7694 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R Z729 u47 47),(R Z4945 u79 79),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6172,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R Z2665 u113 113),Z7178,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4175 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z5223,Z1101,Z1101⟩,⟨Z2007,(R Z6802 u46 46),Z2007,Z2007⟩,⟨(R u57 Z2929 57),Z7357,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z323,(R (R Z4734 u78 78) u79 79),Z323,Z323⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5524 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6934,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z7486 u47 47),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4854 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1499 u95 95),(R (R Z5792 u109 109) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2451 u79 79) u109 109),Z7072,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3594,(R Z7759 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R Z4995 u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),Z6471,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2727 53),Z7200,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4376,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R Z5283 u62 62),Z1122,Z1122⟩,⟨Z2027,Z6842,Z2027,Z2027⟩,⟨(R u57 Z3013 57),Z7386,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4757 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R Z5561 u109 109),Z1328,Z1328⟩,⟨Z2230,Z6972,Z2230,Z2230⟩,⟨Z3382,(R Z7549 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z609,(R (R (R Z4881 u62 62) u78 78) u109 109),Z609,Z609⟩,⟨(R Z1551 u78 78),(R (R (R Z5833 u62 62) u109 109) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 Z2492 128),Z7112,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3677,(R Z7820 u47 47),Z3677,Z3677⟩⟩,⟨⟨Z956,(R (R Z5035 u79 79) u109 109),Z956,Z956⟩,⟨(R u68 Z1863 68),(R Z6680 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R Z7244 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3898 u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4488,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,Z5328,Z1156,Z1156⟩,⟨Z2060,Z6876,Z2060,Z2060⟩,⟨(R u128 Z3084 128),Z7423,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4782 u62 62) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),(R Z5583 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2261,(R (R Z7006 u47 47) u95 95),Z2261,Z2261⟩,⟨Z3451,Z7633,Z3451,Z3451⟩⟩,⟨⟨Z663,(R (R Z4903 u62 62) u78 78),Z663,Z663⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5868 u62 62),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R Z7141 u46 46) u95 95),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3735⟩,⟨⟨(R u68 Z1002 68),(R Z5071 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),Z6742,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2810 53),(R Z7279 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4044 u62 62) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4055 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R Z5086 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,Z6749,Z1951,Z1951⟩,⟨(R u53 Z2821 53),Z7293,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4512,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1174,Z5352,Z1174,Z1174⟩,⟨(R Z2077 u120 120),Z6885,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u128 Z3097 128),(R Z7431 u47 47),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4791 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5661 u62 62),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2270 106),(R Z7024 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3471,(R Z7649 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4919 u62 62) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1692 65),Z5992,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7155 u47 47),Z2635,Z2635⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4112 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z5176 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z6781,Z1973,Z1973⟩,⟨(R Z2885 u64 64),Z7333,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z4672,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1216 96),(R Z5401 u62 62),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2167 106),Z6915,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7458 u47 47) u95 95),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4840 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1469,(R Z5705 u62 62),Z1469,Z1469⟩,⟨(R u106 Z2385 106),Z7060,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3548,(R Z7715 u47 47),Z3548,Z3548⟩⟩,⟨⟨(R Z783 u32 32),(R Z4967 u79 79),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1802,Z6256,Z1802,Z1802⟩,⟨Z2683,(R Z7185 u47 47),Z2683,Z2683⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4228,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨Z2013,(R Z6820 u95 95),Z2013,Z2013⟩,⟨(R u121 Z2941 121),(R Z7365 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4743 u78 78) u79 79) u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1288,(R Z5530 u62 62),Z1288,Z1288⟩,⟨(R Z2212 u47 47),Z6941,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3337,(R Z7509 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4868 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1517,(R Z5811 u120 120),Z1517,Z1517⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7079 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3609,(R (R Z7779 u47 47) u95 95),Z3609,Z3609⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z5010 u62 62) u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1836 4),(R Z6536 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7220,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4392 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,Z5295,Z1127,Z1127⟩,⟨Z2033,(R Z6850 u95 95),Z2033,Z2033⟩,⟨(R u121 Z3037 121),(R Z7395 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4765 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1339 u122 122),Z5567,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2236,(R Z6983 u95 95),Z2236,Z2236⟩,⟨Z3412,(R Z7574 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4887 u62 62) u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5844,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R u128 Z2497 128),Z7123,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3691,(R Z7833 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5047 u79 79) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1881 53),Z6719,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2763 53),(R Z7253 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4068 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z5111 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,Z6764,Z1961,Z1961⟩,⟨(R u117 Z2845 117),Z7297,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4624 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1180 u95 95),Z5360,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2081 u120 120),Z6895,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7439,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z440,(R Z4798 u78 78),Z440,Z440⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5678 u62 62),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2276,Z7038,Z2276,Z2276⟩,⟨Z3491,(R Z7674 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z710,(R (R Z4929 u79 79) u109 109),Z710,Z710⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨Z2647,(R Z7164 u47 47),Z2647,Z2647⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4116 u62 62) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z5188 u62 62) u120 120),Z1087,Z1087⟩,⟨Z1977,Z6785,Z1977,Z1977⟩,⟨(R u57 Z2918 57),(R Z7340 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,(R (R Z4714 u62 62) u120 120),Z281,Z281⟩,⟨Z1235,(R (R Z5413 u62 62) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2175 106),Z6922,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3263 u95 95),(R Z7471 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4845 u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,(R (R Z5730 u62 62) u109 109),Z1473,Z1473⟩,⟨Z2432,(R Z7064 u46 46),Z2432,Z2432⟩,⟨Z3582,(R Z7724 u47 47),Z3582,Z3582⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4975 u79 79) u120 120),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1813,(R Z6336 u46 46),Z1813,Z1813⟩,⟨Z2700,Z7192,Z2700,Z2700⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4247 u62 62),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1115,Z5234,Z1115,Z1115⟩,⟨Z2020,(R Z6826 u47 47),Z2020,Z2020⟩,⟨(R (R (R Z2972 u42 42) u50 50) u62 62),(R Z7373 u46 46),(R (R (R Z2972 u42 42) u50 50) u62 62),(R (R (R Z2972 u42 42) u50 50) u62 62)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4748 u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,(R Z5540 u62 62),Z1305,Z1305⟩,⟨Z2220,Z6947,Z2220,Z2220⟩,⟨Z3353,(R Z7519 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z587 68),(R Z4873 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),(R Z5816 u62 62),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u128 Z2483 128),Z7087,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3637,(R (R Z7788 u47 47) u95 95),Z3637,Z3637⟩⟩,⟨⟨Z911,(R Z5026 u79 79),Z911,Z911⟩,⟨(R u68 Z1851 68),(R Z6560 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R Z7229 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4408 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R Z5305 u62 62),Z1134,Z1134⟩,⟨Z2044,(R Z6865 u46 46),Z2044,Z2044⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7405,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4770 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1375 91),Z5571,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2240,(R Z6992 u95 95),Z2240,Z2240⟩,⟨Z3420,(R (R Z7602 u47 47) u95 95),Z3420,Z3420⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4896 u62 62) u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5850 u62 62),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2502,Z7129,Z2502,Z2502⟩,⟨Z3721,(R (R Z7843 u46 46) u47 47),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5053 u79 79) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z6734,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R (R Z7261 u46 46) u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4091 u79 79) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),Z5129,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,Z6769,Z1965,Z1965⟩,⟨Z2866,(R Z7303 u46 46),Z2866,Z2866⟩⟩,⟨⟨Z249,Z4656,Z249,Z249⟩,⟨Z1186,(R Z5371 u62 62),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6902,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z3198 128),(R Z7444 u95 95),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4818 u78 78) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5685 u62 62) u109 109),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2284 106),Z7047,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3527,(R (R Z7682 u46 46) u47 47),Z3527,Z3527⟩⟩,⟨⟨Z717,(R (R Z4935 u62 62) u79 79),Z717,Z717⟩,⟨(R u114 Z1744 114),Z6112,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2660 u113 113),Z7173,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4143,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5192 u62 62),Z1098,Z1098⟩,⟨(R Z2001 u47 47),(R Z6790 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2926 57),(R Z7350 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z304,(R Z4730 u62 62),Z304,Z304⟩,⟨(R u121 Z1268 121),(R Z5417 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6928 u46 46),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7480 u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4850 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1496 u95 95),(R (R Z5748 u62 62) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2448 u109 109),Z7069,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3589,(R (R Z7738 u47 47) u95 95),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R Z4991 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z6412,Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z7197,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3843⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4306 u62 62),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,Z5257,Z1119,Z1119⟩,⟨Z2024,(R Z6836 u47 47),Z2024,Z2024⟩,⟨(R u57 Z3002 57),Z7381,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4752 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,(R Z5557 u62 62),Z1322,Z1322⟩,⟨Z2224,Z6957,Z2224,Z2224⟩,⟨Z3373,(R Z7533 u95 95),Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z4878 u78 78) u109 109),Z599,Z599⟩,⟨(R u96 Z1539 96),(R (R Z5830 u62 62) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2489,Z7107,Z2489,Z2489⟩,⟨Z3671,Z7806,Z3671,Z3671⟩⟩,⟨⟨(R u91 Z948 91),(R (R (R Z5032 u79 79) u109 109) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),(R Z6644 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z7238,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4419,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R Z5310 u62 62),Z1146,Z1146⟩,⟨Z2052,(R Z6871 u47 47),Z2052,Z2052⟩,⟨(R Z3074 u64 64),(R Z7419 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4779 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5580,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2248,(R Z7003 u95 95),Z2248,Z2248⟩,⟨Z3427,(R Z7624 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z657,(R (R Z4900 u78 78) u120 120),Z657,Z657⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5864 u62 62) u120 120),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u114 Z2602 114),(R Z7134 u47 47),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3729⟩,⟨⟨(R u4 Z989 4),Z5057,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z6738,Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R Z7269 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4041 u62 62) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4104 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z5161 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z6775 u46 46),Z1969,Z1969⟩,⟨(R Z2880 u64 64),(R Z7316 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z258,(R Z4666 u62 62),Z258,Z258⟩,⟨(R Z1207 u32 32),(R Z5394 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z6911,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,(R Z7450 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z515,(R Z4823 u78 78),Z515,Z515⟩,⟨Z1447,(R Z5698 u120 120),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u47 47),Z7056,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3536,(R Z7699 u95 95),Z3536,Z3536⟩⟩,⟨⟨Z758,(R (R Z4948 u79 79) u120 120),Z758,Z758⟩,⟨Z1765,Z6176,Z1765,Z1765⟩,⟨Z2666,(R Z7179 u95 95),Z2666,Z2666⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4179,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,Z5224,Z1103,Z1103⟩,⟨Z2008,(R Z6803 u47 47),Z2008,Z2008⟩,⟨(R u121 Z2935 121),(R Z7358 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4735 u78 78) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5525,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,Z6935,Z2189,Z2189⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7501,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4855 u78 78) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R Z5795 u109 109),Z1500,Z1500⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z7073 u95 95),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3595,(R Z7760 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R Z859 u113 113),(R Z4999 u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1827 4),(R Z6480 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z7204,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4380,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,Z5284,Z1123,Z1123⟩,⟨Z2028,Z6843,Z2028,Z2028⟩,⟨(R u121 Z3027 121),(R Z7388 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4759 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R (R Z5562 u109 109) u120 120),Z1331,Z1331⟩,⟨Z2232,(R Z6973 u95 95),Z2232,Z2232⟩,⟨Z3384,(R Z7553 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z615,(R (R Z4882 u78 78) u109 109),Z615,Z615⟩,⟨Z1567,(R (R Z5834 u109 109) u120 120),Z1567,Z1567⟩,⟨Z2493,(R Z7114 u46 46),Z2493,Z2493⟩,⟨Z3680,(R Z7823 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5038 u79 79) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),(R (R Z6692 u46 46) u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7245 u47 47),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3911⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4499 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R Z5332 u109 109),Z1158,Z1158⟩,⟨Z2061,(R (R Z6878 u46 46) u47 47),Z2061,Z2061⟩,⟨(R u128 Z3085 128),Z7424,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4783 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5584 u62 62),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2264 u42 42),(R Z7007 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3458,(R Z7634 u95 95),Z3458,Z3458⟩⟩,⟨⟨Z664,(R Z4912 u79 79),Z664,Z664⟩,⟨(R u1 Z1663 1),(R (R Z5869 u62 62) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7142 u47 47) u95 95),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3737⟩,⟨⟨(R u68 Z1004 68),Z5072,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1946 u46 46),Z6743,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7280 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4045 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26199 ok26199)
